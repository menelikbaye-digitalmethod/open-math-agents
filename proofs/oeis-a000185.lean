import OMAStatements.S_oeis_a000185

namespace OMA.P000185

open OMA.S_oeis_a000185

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

lemma LF (A B A' B' : ℕ) (hA : A' = A + 1) (hB : B' = B) :
    (Nat.factorial A' : ℚ) = (A' : ℚ) * (Nat.factorial A : ℚ) := by
  rw [hA, Nat.factorial_succ]
  push_cast
  ring

namespace R1



/-- The summand, as a rational number. -/
def T (N k : ℕ) : ℚ :=
  (((1 : ℚ) / 60) * ((5 : ℚ) + (N : ℚ)) * ((-1 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (N : ℚ))) * ((-4 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (N : ℚ))) * ((-3 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (N : ℚ))) * ((-2 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (N : ℚ)))) * (Nat.choose (N + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (N + k)

def tDen : PE := PE.mul (PE.c 15) (PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 9) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 10) (PE.x)) (PE.y)))))))

def tNum : PE := PE.mul (PE.c 2) (PE.mul (PE.add (PE.c (-1)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c (-10)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-9)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-2845256888250000)) (PE.mul PE.x (PE.add (PE.c (-3176499845073720)) (PE.mul PE.x (PE.add (PE.c (-1521437424069304)) (PE.mul PE.x (PE.add (PE.c (-405237341333807)) (PE.mul PE.x (PE.add (PE.c (-64807807524739)) (PE.mul PE.x (PE.add (PE.c (-6219686887157)) (PE.mul PE.x (PE.add (PE.c (-331327061407)) (PE.mul PE.x (PE.c (-7543924646)))))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c (-693469656090540)) (PE.mul PE.x (PE.add (PE.c (-590762863503828)) (PE.mul PE.x (PE.add (PE.c (-206779237526061)) (PE.mul PE.x (PE.add (PE.c (-37787965443272)) (PE.mul PE.x (PE.add (PE.c (-3761915314546)) (PE.mul PE.x (PE.add (PE.c (-190376028265)) (PE.mul PE.x (PE.c (-3732193478)))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c 4776883669530) (PE.mul PE.x (PE.add (PE.c 12922617777066) (PE.mul PE.x (PE.add (PE.c 5928489377969) (PE.mul PE.x (PE.add (PE.c 1075174334222) (PE.mul PE.x (PE.add (PE.c 85278330871) (PE.mul PE.x (PE.c 2438511442))))))))))) (PE.mul PE.y (PE.add (PE.c 8879910881310) (PE.mul PE.x (PE.add (PE.c 6008725755372) (PE.mul PE.x (PE.add (PE.c 1443500851721) (PE.mul PE.x (PE.add (PE.c 147613398633) (PE.mul PE.x (PE.c 5462112154))))))))))))))))))))

def tKn : PE := PE.mul PE.y tNum

def tOne : PE := PE.c 1

def tDen1 : PE := PE.mul (PE.c 15) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 9) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 10) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 11) (PE.x)) (PE.y)))))))

def tK1 : PE := PE.add (PE.add (PE.c 10) (PE.x)) (PE.y)

def tK2 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-10)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK3 : PE := PE.mul tK1 tOne

def tK4 : PE := PE.mul tK2 tOne

def tK5 : PE := PE.add (PE.add (PE.c 9) (PE.x)) (PE.y)

def tK6 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-9)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK7 : PE := PE.mul tK5 tK3

def tK8 : PE := PE.mul tK6 tK4

def tK9 : PE := PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)

def tK10 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK11 : PE := PE.mul tK9 tK7

def tK12 : PE := PE.mul tK10 tK8

def tK13 : PE := PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)

def tK14 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK15 : PE := PE.mul tK13 tK11

def tK16 : PE := PE.mul tK14 tK12

def tK17 : PE := PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)

def tK18 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK19 : PE := PE.mul tK17 tK15

def tK20 : PE := PE.mul tK18 tK16

def tK21 : PE := PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)

def tK22 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK23 : PE := PE.mul tK21 tK19

def tK24 : PE := PE.mul tK22 tK20

def tK25 : PE := PE.add (PE.c 1) (PE.mul PE.y (PE.c 2))

def tK26 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-10)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK27 : PE := PE.mul tK25 tOne

def tK28 : PE := PE.mul tK26 tOne

def tK29 : PE := PE.mul (PE.c 2) (PE.add (PE.c 1) (PE.y))

def tK30 : PE := PE.add (PE.add (PE.c 11) (PE.x)) (PE.y)

def tK31 : PE := PE.mul tK29 tK27

def tK32 : PE := PE.mul tK30 tK28

def tK33 : PE := PE.c 1

def tK34 : PE := PE.add (PE.c 1) (PE.y)

def tK35 : PE := PE.mul tK33 tOne

def tK36 : PE := PE.mul tK34 tOne

def tK37 : PE := PE.c 60

def tK38 : PE := PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-1)) (PE.mul PE.x (PE.c (-1)))) (PE.y)))))

def tK39 : PE := PE.c 60

def tK40 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.y))))))

def tK41 : PE := PE.c 60

def tK42 : PE := PE.mul (PE.add (PE.c 7) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y)))))

def tK43 : PE := PE.c 60

def tK44 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 8) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y))))))

def tK45 : PE := PE.c 60

def tK46 : PE := PE.mul (PE.add (PE.c 9) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)))))

def tK47 : PE := PE.c 60

def tK48 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 10) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-9)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y))))))

def tK49 : PE := PE.c 60

def tK50 : PE := PE.mul (PE.add (PE.c 11) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-10)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-9)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y)))))

def tK51 : PE := PE.mul (tK37) (PE.mul (tK23) (tOne))

def tK52 : PE := PE.mul (tK38) (PE.mul (tK24) (tOne))

def tK53 : PE := PE.mul (tK39) (PE.mul (tK19) (tOne))

def tK54 : PE := PE.mul (tK40) (PE.mul (tK20) (tOne))

def tK55 : PE := PE.mul (tK41) (PE.mul (tK15) (tOne))

def tK56 : PE := PE.mul (tK42) (PE.mul (tK16) (tOne))

def tK57 : PE := PE.mul (tK43) (PE.mul (tK11) (tOne))

def tK58 : PE := PE.mul (tK44) (PE.mul (tK12) (tOne))

def tK59 : PE := PE.mul (tK45) (PE.mul (tK7) (tOne))

def tK60 : PE := PE.mul (tK46) (PE.mul (tK8) (tOne))

def tK61 : PE := PE.mul (tK47) (PE.mul (tK3) (tOne))

def tK62 : PE := PE.mul (tK48) (PE.mul (tK4) (tOne))

def tK63 : PE := PE.mul (tK49) (PE.mul (tOne) (tOne))

def tK64 : PE := PE.mul (tK50) (PE.mul (tOne) (tOne))

def tK65 : PE := PE.mul (tDen) (PE.mul (tOne) (tOne))

def tK66 : PE := PE.mul (tKn) (PE.mul (tOne) (tOne))

def tK67 : PE := PE.mul ((PE.shift tDen)) (PE.mul (tK31) (tK35))

def tK68 : PE := PE.mul (PE.c (-1)) (PE.mul ((PE.shift tKn)) (PE.mul (tK32) (tK36)))

def tK69 : PE := PE.mul (PE.c 2) (PE.mul (PE.add (PE.c 1) (PE.y)) (PE.mul (PE.add (PE.c 1) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 11) (PE.x)) (PE.y))))

def tK70 : PE := PE.mul (PE.c 15) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 9) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 10) (PE.x)) (PE.y))))))

def tK71 : PE := PE.mul (PE.add (PE.c 1) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-10)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-9)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-3525069749789700)) (PE.mul PE.x (PE.add (PE.c (-3748331365045110)) (PE.mul PE.x (PE.add (PE.c (-1720844671365675)) (PE.mul PE.x (PE.add (PE.c (-441802519044224)) (PE.mul PE.x (PE.add (PE.c (-68478982396260)) (PE.mul PE.x (PE.add (PE.c (-6407624403980)) (PE.mul PE.x (PE.add (PE.c (-335059254885)) (PE.mul PE.x (PE.c (-7543924646)))))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c (-657276156107550)) (PE.mul PE.x (PE.add (PE.c (-546891450683580)) (PE.mul PE.x (PE.add (PE.c (-190591756214960)) (PE.mul PE.x (PE.add (PE.c (-35194776578929)) (PE.mul PE.x (PE.add (PE.c (-3574972316342)) (PE.mul PE.x (PE.add (PE.c (-185499005381)) (PE.mul PE.x (PE.c (-3732193478)))))))))))))) (PE.mul PE.y (PE.add (PE.add (PE.c 31416616313460) (PE.mul PE.x (PE.add (PE.c 30948795043182) (PE.mul PE.x (PE.add (PE.c 10258991933132) (PE.mul PE.x (PE.add (PE.c 1518014530121) (PE.mul PE.x (PE.add (PE.c 101664667333) (PE.mul PE.x (PE.c 2438511442))))))))))) (PE.mul PE.y (PE.add (PE.c 8879910881310) (PE.mul PE.x (PE.add (PE.c 6008725755372) (PE.mul PE.x (PE.add (PE.c 1443500851721) (PE.mul PE.x (PE.add (PE.c 147613398633) (PE.mul PE.x (PE.c 5462112154))))))))))))))))))))

def tK72 : PE := PE.mul (PE.c 60) (PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 9) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 10) (PE.x)) (PE.y)))))))

def tK73 : PE := PE.c 1

def tK74 : PE := PE.mul (PE.c 3) (PE.add (PE.c 32493419420) (PE.mul PE.x (PE.add (PE.c 8788755317) (PE.mul PE.x (PE.c 569610990)))))

def tK75 : PE := PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)

def tK76 : PE := PE.add (PE.c 57568144214) (PE.mul PE.x (PE.add (PE.c 107564485689) (PE.mul PE.x (PE.add (PE.c 26837160061) (PE.mul PE.x (PE.c 1708832970))))))

def tK77 : PE := PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y))

def tK78 : PE := PE.add (PE.c 974215639386) (PE.mul PE.x (PE.add (PE.c 165195044421) (PE.mul PE.x (PE.add (PE.c 10361388689) (PE.mul PE.x (PE.c 470894110))))))

def tK79 : PE := PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)))

def tK80 : PE := PE.add (PE.c 3165807122061) (PE.mul PE.x (PE.add (PE.c 1646739829518) (PE.mul PE.x (PE.add (PE.c 233076191347) (PE.mul PE.x (PE.c 10059264970))))))

def tK81 : PE := PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y))))

def tK82 : PE := PE.add (PE.c 874019778684) (PE.mul PE.x (PE.add (PE.c 741038100872) (PE.mul PE.x (PE.add (PE.c 169848622131) (PE.mul PE.x (PE.c 10453330198))))))

def tK83 : PE := PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 9) (PE.x)) (PE.y)))))

def tK84 : PE := PE.mul (PE.c (-1)) (PE.add (PE.c 577549847835) (PE.mul PE.x (PE.add (PE.c 250807190373) (PE.mul PE.x (PE.add (PE.c 31887086110) (PE.mul PE.x (PE.c 843873632)))))))

def tK85 : PE := PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 9) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 10) (PE.x)) (PE.y))))))

def tK86 : PE := PE.mul (PE.c 4) (PE.add (PE.c 10231531515) (PE.mul PE.x (PE.add (PE.c 3037786490) (PE.mul PE.x (PE.c 210968408)))))

def tK87 : PE := PE.c 4

def tK88 : PE := PE.mul (PE.c 4) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y))

/-- The telescoping certificate. -/
def G (m k : ℕ) : ℚ :=
  PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen
    * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))

/-- The shifted telescoping certificate. -/
def G1 (m k : ℕ) : ℚ :=
  PE.ev (m : ℚ) ((k : ℚ) + 1) tKn / PE.ev (m : ℚ) ((k : ℚ) + 1) tDen
    * ((Nat.choose (m + k + 11) (2 * k + 2) : ℚ) * (Nat.factorial (k + 1) : ℚ) * (-1 : ℚ) ^ (m + k + 1))

lemma ne1 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := by
  simp only [tDen, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))))
  all_goals push_cast
  all_goals positivity

lemma ne2 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := by
  rw [PE.eq_of (PE.shift tDen) tDen1 (by decide +kernel)]
  simp only [tDen1, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))))
  all_goals push_cast
  all_goals positivity

lemma ne3 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK69 ≠ 0 := by
  simp only [tK69, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_)))
  all_goals push_cast
  all_goals positivity

lemma ne4 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK72 ≠ 0 := by
  simp only [tK72, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))))
  all_goals push_cast
  all_goals positivity

set_option maxHeartbeats 4000000 in
lemma pt (m k : ℕ) :
    ((3 : ℚ) * ((32493419420 : ℚ) + ((569610990 : ℚ) * (m : ℚ) ^ 2) + ((8788755317 : ℚ) * (m : ℚ)))) * T (m) k + ((57568144214 : ℚ) + ((1708832970 : ℚ) * (m : ℚ) ^ 3) + ((26837160061 : ℚ) * (m : ℚ) ^ 2) + ((107564485689 : ℚ) * (m : ℚ))) * T (m + 1) k + ((974215639386 : ℚ) + ((470894110 : ℚ) * (m : ℚ) ^ 3) + ((10361388689 : ℚ) * (m : ℚ) ^ 2) + ((165195044421 : ℚ) * (m : ℚ))) * T (m + 2) k + ((3165807122061 : ℚ) + ((10059264970 : ℚ) * (m : ℚ) ^ 3) + ((233076191347 : ℚ) * (m : ℚ) ^ 2) + ((1646739829518 : ℚ) * (m : ℚ))) * T (m + 3) k + ((874019778684 : ℚ) + ((10453330198 : ℚ) * (m : ℚ) ^ 3) + ((169848622131 : ℚ) * (m : ℚ) ^ 2) + ((741038100872 : ℚ) * (m : ℚ))) * T (m + 4) k + ((-577549847835 : ℚ) + ((-250807190373 : ℚ) * (m : ℚ)) + ((-31887086110 : ℚ) * (m : ℚ) ^ 2) + ((-843873632 : ℚ) * (m : ℚ) ^ 3)) * T (m + 5) k + ((4 : ℚ) * ((10231531515 : ℚ) + ((210968408 : ℚ) * (m : ℚ) ^ 2) + ((3037786490 : ℚ) * (m : ℚ)))) * T (m + 6) k
      = G1 m k - G m k := by
  have fb0 : (Nat.choose (m + k + 10) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 10) (2 * k) : ℚ) := mul_comm _ _
  have f1 : (Nat.choose ((m + 6) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    rw [show (m + 6) + k + 4 = m + k + 10 from by ring]
    exact fb0
  have hf2 := L1 ((m + 5) + k + 4) (2 * k) (m + k + 10) (2 * k) (by ring) (by ring)
  push_cast at hf2
  have qf2 : (Nat.choose ((m + 5) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK1 = PE.ev (m : ℚ) (k : ℚ) tK2 * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    simp only [tK1, tK2, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf2
  have f2 : (Nat.choose ((m + 5) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 = PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    simp only [tK3, tK4, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf2 + (PE.ev (m : ℚ) (k : ℚ) tK2) * fb0
  have hf3 := L1 ((m + 4) + k + 4) (2 * k) ((m + 5) + k + 4) (2 * k) (by ring) (by ring)
  push_cast at hf3
  have qf3 : (Nat.choose ((m + 4) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK5 = PE.ev (m : ℚ) (k : ℚ) tK6 * (Nat.choose ((m + 5) + k + 4) (2 * k) : ℚ) := by
    simp only [tK5, tK6, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf3
  have f3 : (Nat.choose ((m + 4) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 = PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    simp only [tK7, tK8, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK3) * qf3 + (PE.ev (m : ℚ) (k : ℚ) tK6) * f2
  have hf4 := L1 ((m + 3) + k + 4) (2 * k) ((m + 4) + k + 4) (2 * k) (by ring) (by ring)
  push_cast at hf4
  have qf4 : (Nat.choose ((m + 3) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK9 = PE.ev (m : ℚ) (k : ℚ) tK10 * (Nat.choose ((m + 4) + k + 4) (2 * k) : ℚ) := by
    simp only [tK9, tK10, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf4
  have f4 : (Nat.choose ((m + 3) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 = PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    simp only [tK11, tK12, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK7) * qf4 + (PE.ev (m : ℚ) (k : ℚ) tK10) * f3
  have hf5 := L1 ((m + 2) + k + 4) (2 * k) ((m + 3) + k + 4) (2 * k) (by ring) (by ring)
  push_cast at hf5
  have qf5 : (Nat.choose ((m + 2) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK13 = PE.ev (m : ℚ) (k : ℚ) tK14 * (Nat.choose ((m + 3) + k + 4) (2 * k) : ℚ) := by
    simp only [tK13, tK14, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf5
  have f5 : (Nat.choose ((m + 2) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 = PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    simp only [tK15, tK16, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK11) * qf5 + (PE.ev (m : ℚ) (k : ℚ) tK14) * f4
  have hf6 := L1 ((m + 1) + k + 4) (2 * k) ((m + 2) + k + 4) (2 * k) (by ring) (by ring)
  push_cast at hf6
  have qf6 : (Nat.choose ((m + 1) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK17 = PE.ev (m : ℚ) (k : ℚ) tK18 * (Nat.choose ((m + 2) + k + 4) (2 * k) : ℚ) := by
    simp only [tK17, tK18, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf6
  have f6 : (Nat.choose ((m + 1) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 = PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    simp only [tK19, tK20, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK15) * qf6 + (PE.ev (m : ℚ) (k : ℚ) tK18) * f5
  have hf7 := L1 (m + k + 4) (2 * k) ((m + 1) + k + 4) (2 * k) (by ring) (by ring)
  push_cast at hf7
  have qf7 : (Nat.choose (m + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK21 = PE.ev (m : ℚ) (k : ℚ) tK22 * (Nat.choose ((m + 1) + k + 4) (2 * k) : ℚ) := by
    simp only [tK21, tK22, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf7
  have f7 : (Nat.choose (m + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 = PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    simp only [tK23, tK24, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK19) * qf7 + (PE.ev (m : ℚ) (k : ℚ) tK22) * f6
  have hf8 := L2 (m + k + 10) (2 * k) (m + k + 10) (2 * k + 1) (by ring) (by ring)
  push_cast at hf8
  have qf8 : (Nat.choose (m + k + 10) (2 * k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK25 = PE.ev (m : ℚ) (k : ℚ) tK26 * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    simp only [tK25, tK26, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf8
  have f8 : (Nat.choose (m + k + 10) (2 * k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK27 = PE.ev (m : ℚ) (k : ℚ) tK28 * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    simp only [tK27, tK28, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf8 + (PE.ev (m : ℚ) (k : ℚ) tK26) * fb0
  have hf9 := L3 (m + k + 10) (2 * k + 1) (m + k + 11) (2 * k + 2) (by ring) (by ring)
  push_cast at hf9
  have qf9 : (Nat.choose (m + k + 11) (2 * k + 2) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK29 = PE.ev (m : ℚ) (k : ℚ) tK30 * (Nat.choose (m + k + 10) (2 * k + 1) : ℚ) := by
    simp only [tK29, tK30, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf9
  have f9 : (Nat.choose (m + k + 11) (2 * k + 2) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK31 = PE.ev (m : ℚ) (k : ℚ) tK32 * (Nat.choose (m + k + 10) (2 * k) : ℚ) := by
    simp only [tK31, tK32, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK27) * qf9 + (PE.ev (m : ℚ) (k : ℚ) tK30) * f8
  have fb1 : (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.factorial (k) : ℚ) := mul_comm _ _
  have hf10 := LF (k) (0) (k + 1) (0) (by ring) (by ring)
  push_cast at hf10
  have qf10 : (Nat.factorial (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK33 = PE.ev (m : ℚ) (k : ℚ) tK34 * (Nat.factorial (k) : ℚ) := by
    simp only [tK33, tK34, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf10
  have f10 : (Nat.factorial (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK35 = PE.ev (m : ℚ) (k : ℚ) tK36 * (Nat.factorial (k) : ℚ) := by
    simp only [tK35, tK36, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf10 + (PE.ev (m : ℚ) (k : ℚ) tK34) * fb1
  have hphF0 : (1 : ℚ) * (((1 : ℚ) / 60) * ((5 : ℚ) + (m : ℚ)) * ((-1 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-4 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-3 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-2 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK37 = PE.ev (m : ℚ) (k : ℚ) tK38 := by
    simp only [tK37, tK38, PE.ev]
    push_cast
    ring
  have hphF1 : (-1 : ℚ) * (((1 : ℚ) / 60) * ((6 : ℚ) + (m : ℚ)) * ((-5 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-4 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-3 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-2 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK39 = PE.ev (m : ℚ) (k : ℚ) tK40 := by
    simp only [tK39, tK40, PE.ev]
    push_cast
    ring
  have hphF2 : (1 : ℚ) * (((1 : ℚ) / 60) * ((7 : ℚ) + (m : ℚ)) * ((-6 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-5 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-4 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-3 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK41 = PE.ev (m : ℚ) (k : ℚ) tK42 := by
    simp only [tK41, tK42, PE.ev]
    push_cast
    ring
  have hphF3 : (-1 : ℚ) * (((1 : ℚ) / 60) * ((8 : ℚ) + (m : ℚ)) * ((-7 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-6 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-5 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-4 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK43 = PE.ev (m : ℚ) (k : ℚ) tK44 := by
    simp only [tK43, tK44, PE.ev]
    push_cast
    ring
  have hphF4 : (1 : ℚ) * (((1 : ℚ) / 60) * ((9 : ℚ) + (m : ℚ)) * ((-8 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-7 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-6 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-5 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK45 = PE.ev (m : ℚ) (k : ℚ) tK46 := by
    simp only [tK45, tK46, PE.ev]
    push_cast
    ring
  have hphF5 : (-1 : ℚ) * (((1 : ℚ) / 60) * ((10 : ℚ) + (m : ℚ)) * ((-9 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-8 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-7 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-6 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK47 = PE.ev (m : ℚ) (k : ℚ) tK48 := by
    simp only [tK47, tK48, PE.ev]
    push_cast
    ring
  have hphF6 : (1 : ℚ) * (((1 : ℚ) / 60) * ((11 : ℚ) + (m : ℚ)) * ((-10 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-9 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-8 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-7 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK49 = PE.ev (m : ℚ) (k : ℚ) tK50 := by
    simp only [tK49, tK50, PE.ev]
    push_cast
    ring
  have hdhG0 : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := ne1 m k
  have hphG0 : PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen * PE.ev (m : ℚ) (k : ℚ) tDen = PE.ev (m : ℚ) (k : ℚ) tKn := (eq_div_iff hdhG0).mp rfl
  have hdhG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := ne2 m k
  have hphG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) / PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) * PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) = PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) := (eq_div_iff hdhG1).mp rfl
  have hF0u : T (m) k * PE.ev (m : ℚ) (k : ℚ) tK51 = PE.ev (m : ℚ) (k : ℚ) tK52 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK51, tK52, PE.ev]
    linear_combination ((Nat.choose (m + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF0 + (PE.ev (m : ℚ) (k : ℚ) tK38 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f7 + (PE.ev (m : ℚ) (k : ℚ) tK38 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (m + k + 10) (2 * k) : ℚ)) * fb1
  have hF0 := hF0u
  have hF1u : T (m + 1) k * PE.ev (m : ℚ) (k : ℚ) tK53 = PE.ev (m : ℚ) (k : ℚ) tK54 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK53, tK54, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 1) + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF1 + (PE.ev (m : ℚ) (k : ℚ) tK40 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f6 + (PE.ev (m : ℚ) (k : ℚ) tK40 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (m + k + 10) (2 * k) : ℚ)) * fb1
  have hF1 := hF1u
  have hF2u : T (m + 2) k * PE.ev (m : ℚ) (k : ℚ) tK55 = PE.ev (m : ℚ) (k : ℚ) tK56 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK55, tK56, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 2) + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF2 + (PE.ev (m : ℚ) (k : ℚ) tK42 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f5 + (PE.ev (m : ℚ) (k : ℚ) tK42 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + k + 10) (2 * k) : ℚ)) * fb1
  have hF2 := hF2u
  have hF3u : T (m + 3) k * PE.ev (m : ℚ) (k : ℚ) tK57 = PE.ev (m : ℚ) (k : ℚ) tK58 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK57, tK58, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 3) + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF3 + (PE.ev (m : ℚ) (k : ℚ) tK44 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f4 + (PE.ev (m : ℚ) (k : ℚ) tK44 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + k + 10) (2 * k) : ℚ)) * fb1
  have hF3 := hF3u
  have hF4u : T (m + 4) k * PE.ev (m : ℚ) (k : ℚ) tK59 = PE.ev (m : ℚ) (k : ℚ) tK60 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK59, tK60, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 4) + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF4 + (PE.ev (m : ℚ) (k : ℚ) tK46 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f3 + (PE.ev (m : ℚ) (k : ℚ) tK46 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + k + 10) (2 * k) : ℚ)) * fb1
  have hF4 := hF4u
  have hF5u : T (m + 5) k * PE.ev (m : ℚ) (k : ℚ) tK61 = PE.ev (m : ℚ) (k : ℚ) tK62 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK61, tK62, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 5) + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF5 + (PE.ev (m : ℚ) (k : ℚ) tK48 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f2 + (PE.ev (m : ℚ) (k : ℚ) tK48 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + k + 10) (2 * k) : ℚ)) * fb1
  have hF5 := hF5u
  have hF6u : T (m + 6) k * PE.ev (m : ℚ) (k : ℚ) tK63 = PE.ev (m : ℚ) (k : ℚ) tK64 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK63, tK64, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 6) + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF6 + (PE.ev (m : ℚ) (k : ℚ) tK50 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f1 + (PE.ev (m : ℚ) (k : ℚ) tK50 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 10) (2 * k) : ℚ)) * fb1
  have hF6 := hF6u
  have hG0u : G m k * PE.ev (m : ℚ) (k : ℚ) tK65 = PE.ev (m : ℚ) (k : ℚ) tK66 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [G, tK65, tK66, PE.ev]
    linear_combination ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphG0 + (PE.ev (m : ℚ) (k : ℚ) tKn * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tKn * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 10) (2 * k) : ℚ)) * fb1
  have hG0 := hG0u
  have hG1u : G1 m k * PE.ev (m : ℚ) (k : ℚ) tK67 = PE.ev (m : ℚ) (k : ℚ) tK68 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [G1, tK67, tK68, PE.ev]
    push_cast
    simp only [PE.ev_shift]
    linear_combination (-1 : ℚ) * (((Nat.choose (m + k + 11) (2 * k + 2) : ℚ) * (Nat.factorial (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK31 * PE.ev (m : ℚ) (k : ℚ) tK35 * (-1 : ℚ) ^ (m + k)) * hphG1) + (-1 : ℚ) * ((PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK35) * f9) + (-1 : ℚ) * ((PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK32 * (Nat.choose (m + k + 10) (2 * k) : ℚ)) * f10)
  have e1hG1 := PE.eq_of tK67 (PE.mul tK70 tK69) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hG1
  have e2hG1 := PE.eq_of tK68 (PE.mul tK71 tK69) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hG1
  have hghG1 : PE.ev (m : ℚ) (k : ℚ) tK69 ≠ 0 := ne3 m k
  have hG1 : G1 m k * PE.ev (m : ℚ) (k : ℚ) tK70 = PE.ev (m : ℚ) (k : ℚ) tK71 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    apply mul_right_cancel₀ hghG1
    linear_combination hG1u - (G1 m k) * e1hG1 + ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) * e2hG1
  have hD : PE.ev (m : ℚ) (k : ℚ) tK72 ≠ 0 := ne4 m k
  have EhF0 := PE.eq_of (PE.mul tK51 tK73) tK72 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF0
  have hchF0 : PE.ev (m : ℚ) (k : ℚ) tK74 = ((3 : ℚ) * ((32493419420 : ℚ) + ((569610990 : ℚ) * (m : ℚ) ^ 2) + ((8788755317 : ℚ) * (m : ℚ)))) := by
    simp only [tK74, PE.ev]
    push_cast
    ring
  have EhF1 := PE.eq_of (PE.mul tK53 tK75) tK72 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF1
  have hchF1 : PE.ev (m : ℚ) (k : ℚ) tK76 = ((57568144214 : ℚ) + ((1708832970 : ℚ) * (m : ℚ) ^ 3) + ((26837160061 : ℚ) * (m : ℚ) ^ 2) + ((107564485689 : ℚ) * (m : ℚ))) := by
    simp only [tK76, PE.ev]
    push_cast
    ring
  have EhF2 := PE.eq_of (PE.mul tK55 tK77) tK72 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF2
  have hchF2 : PE.ev (m : ℚ) (k : ℚ) tK78 = ((974215639386 : ℚ) + ((470894110 : ℚ) * (m : ℚ) ^ 3) + ((10361388689 : ℚ) * (m : ℚ) ^ 2) + ((165195044421 : ℚ) * (m : ℚ))) := by
    simp only [tK78, PE.ev]
    push_cast
    ring
  have EhF3 := PE.eq_of (PE.mul tK57 tK79) tK72 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF3
  have hchF3 : PE.ev (m : ℚ) (k : ℚ) tK80 = ((3165807122061 : ℚ) + ((10059264970 : ℚ) * (m : ℚ) ^ 3) + ((233076191347 : ℚ) * (m : ℚ) ^ 2) + ((1646739829518 : ℚ) * (m : ℚ))) := by
    simp only [tK80, PE.ev]
    push_cast
    ring
  have EhF4 := PE.eq_of (PE.mul tK59 tK81) tK72 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF4
  have hchF4 : PE.ev (m : ℚ) (k : ℚ) tK82 = ((874019778684 : ℚ) + ((10453330198 : ℚ) * (m : ℚ) ^ 3) + ((169848622131 : ℚ) * (m : ℚ) ^ 2) + ((741038100872 : ℚ) * (m : ℚ))) := by
    simp only [tK82, PE.ev]
    push_cast
    ring
  have EhF5 := PE.eq_of (PE.mul tK61 tK83) tK72 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF5
  have hchF5 : PE.ev (m : ℚ) (k : ℚ) tK84 = ((-577549847835 : ℚ) + ((-250807190373 : ℚ) * (m : ℚ)) + ((-31887086110 : ℚ) * (m : ℚ) ^ 2) + ((-843873632 : ℚ) * (m : ℚ) ^ 3)) := by
    simp only [tK84, PE.ev]
    push_cast
    ring
  have EhF6 := PE.eq_of (PE.mul tK63 tK85) tK72 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF6
  have hchF6 : PE.ev (m : ℚ) (k : ℚ) tK86 = ((4 : ℚ) * ((10231531515 : ℚ) + ((210968408 : ℚ) * (m : ℚ) ^ 2) + ((3037786490 : ℚ) * (m : ℚ)))) := by
    simp only [tK86, PE.ev]
    push_cast
    ring
  have EhG0 := PE.eq_of (PE.mul tK65 tK87) tK72 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG0
  have EhG1 := PE.eq_of (PE.mul tK70 tK88) tK72 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG1
  have hI := PE.zero_of (PE.add (PE.mul tK74 (PE.mul tK73 tK52)) (PE.add (PE.mul tK76 (PE.mul tK75 tK54)) (PE.add (PE.mul tK78 (PE.mul tK77 tK56)) (PE.add (PE.mul tK80 (PE.mul tK79 tK58)) (PE.add (PE.mul tK82 (PE.mul tK81 tK60)) (PE.add (PE.mul tK84 (PE.mul tK83 tK62)) (PE.add (PE.mul tK86 (PE.mul tK85 tK64)) (PE.add (PE.mul tK87 tK66) (PE.mul (PE.c (-1)) (PE.mul tK88 tK71)))))))))) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at hI
  push_cast at hI
  apply mul_right_cancel₀ hD
  linear_combination (((3 : ℚ) * ((32493419420 : ℚ) + ((569610990 : ℚ) * (m : ℚ) ^ 2) + ((8788755317 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK73) * hF0 - (((3 : ℚ) * ((32493419420 : ℚ) + ((569610990 : ℚ) * (m : ℚ) ^ 2) + ((8788755317 : ℚ) * (m : ℚ)))) * T (m) k) * EhF0 - (PE.ev (m : ℚ) (k : ℚ) tK73 * PE.ev (m : ℚ) (k : ℚ) tK52 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF0 + (((57568144214 : ℚ) + ((1708832970 : ℚ) * (m : ℚ) ^ 3) + ((26837160061 : ℚ) * (m : ℚ) ^ 2) + ((107564485689 : ℚ) * (m : ℚ))) * PE.ev (m : ℚ) (k : ℚ) tK75) * hF1 - (((57568144214 : ℚ) + ((1708832970 : ℚ) * (m : ℚ) ^ 3) + ((26837160061 : ℚ) * (m : ℚ) ^ 2) + ((107564485689 : ℚ) * (m : ℚ))) * T (m + 1) k) * EhF1 - (PE.ev (m : ℚ) (k : ℚ) tK75 * PE.ev (m : ℚ) (k : ℚ) tK54 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF1 + (((974215639386 : ℚ) + ((470894110 : ℚ) * (m : ℚ) ^ 3) + ((10361388689 : ℚ) * (m : ℚ) ^ 2) + ((165195044421 : ℚ) * (m : ℚ))) * PE.ev (m : ℚ) (k : ℚ) tK77) * hF2 - (((974215639386 : ℚ) + ((470894110 : ℚ) * (m : ℚ) ^ 3) + ((10361388689 : ℚ) * (m : ℚ) ^ 2) + ((165195044421 : ℚ) * (m : ℚ))) * T (m + 2) k) * EhF2 - (PE.ev (m : ℚ) (k : ℚ) tK77 * PE.ev (m : ℚ) (k : ℚ) tK56 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF2 + (((3165807122061 : ℚ) + ((10059264970 : ℚ) * (m : ℚ) ^ 3) + ((233076191347 : ℚ) * (m : ℚ) ^ 2) + ((1646739829518 : ℚ) * (m : ℚ))) * PE.ev (m : ℚ) (k : ℚ) tK79) * hF3 - (((3165807122061 : ℚ) + ((10059264970 : ℚ) * (m : ℚ) ^ 3) + ((233076191347 : ℚ) * (m : ℚ) ^ 2) + ((1646739829518 : ℚ) * (m : ℚ))) * T (m + 3) k) * EhF3 - (PE.ev (m : ℚ) (k : ℚ) tK79 * PE.ev (m : ℚ) (k : ℚ) tK58 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF3 + (((874019778684 : ℚ) + ((10453330198 : ℚ) * (m : ℚ) ^ 3) + ((169848622131 : ℚ) * (m : ℚ) ^ 2) + ((741038100872 : ℚ) * (m : ℚ))) * PE.ev (m : ℚ) (k : ℚ) tK81) * hF4 - (((874019778684 : ℚ) + ((10453330198 : ℚ) * (m : ℚ) ^ 3) + ((169848622131 : ℚ) * (m : ℚ) ^ 2) + ((741038100872 : ℚ) * (m : ℚ))) * T (m + 4) k) * EhF4 - (PE.ev (m : ℚ) (k : ℚ) tK81 * PE.ev (m : ℚ) (k : ℚ) tK60 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF4 + (((-577549847835 : ℚ) + ((-250807190373 : ℚ) * (m : ℚ)) + ((-31887086110 : ℚ) * (m : ℚ) ^ 2) + ((-843873632 : ℚ) * (m : ℚ) ^ 3)) * PE.ev (m : ℚ) (k : ℚ) tK83) * hF5 - (((-577549847835 : ℚ) + ((-250807190373 : ℚ) * (m : ℚ)) + ((-31887086110 : ℚ) * (m : ℚ) ^ 2) + ((-843873632 : ℚ) * (m : ℚ) ^ 3)) * T (m + 5) k) * EhF5 - (PE.ev (m : ℚ) (k : ℚ) tK83 * PE.ev (m : ℚ) (k : ℚ) tK62 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF5 + (((4 : ℚ) * ((10231531515 : ℚ) + ((210968408 : ℚ) * (m : ℚ) ^ 2) + ((3037786490 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK85) * hF6 - (((4 : ℚ) * ((10231531515 : ℚ) + ((210968408 : ℚ) * (m : ℚ) ^ 2) + ((3037786490 : ℚ) * (m : ℚ)))) * T (m + 6) k) * EhF6 - (PE.ev (m : ℚ) (k : ℚ) tK85 * PE.ev (m : ℚ) (k : ℚ) tK64 * ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF6 + (PE.ev (m : ℚ) (k : ℚ) tK87) * hG0 - (G m k) * EhG0 - (PE.ev (m : ℚ) (k : ℚ) tK88) * hG1 + (G1 m k) * EhG1 + ((Nat.choose (m + k + 10) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) * hI

lemma chs (j : ℕ) : ((j + 5).choose 5 : ℚ) = ((j : ℚ) + 5) * ((j : ℚ) + 4) * ((j : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1) / 120 := by
  have h5 := L3 (j + 4) 4 (j + 5) 5 rfl rfl
  have h4 := L3 (j + 3) 3 (j + 4) 4 rfl rfl
  have h3 := L3 (j + 2) 2 (j + 3) 3 rfl rfl
  have h2 := L3 (j + 1) 1 (j + 2) 2 rfl rfl
  have h1 : ((j + 1).choose 1 : ℚ) = (j : ℚ) + 1 := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  push_cast at h5 h4 h3 h2
  rw [eq_div_iff (by norm_num)]
  linear_combination 24 * h5 + 6 * ((j : ℚ) + 5) * h4 + 2 * ((j : ℚ) + 5) * ((j : ℚ) + 4) * h3 + 1 * ((j : ℚ) + 5) * ((j : ℚ) + 4) * ((j : ℚ) + 3) * h2 + 1 * ((j : ℚ) + 5) * ((j : ℚ) + 4) * ((j : ℚ) + 3) * ((j : ℚ) + 2) * h1

lemma Tp (N k : ℕ) (h1 : N < k) (h2 : k ≤ N + 4) : T N k = 0 := by
  have hk : k = N + 1 ∨ k = N + 2 ∨ k = N + 3 ∨ k = N + 4 := by omega
  unfold T
  rcases hk with rfl | rfl | rfl | rfl <;>
  · push_cast
    ring

lemma aq0 (N : ℕ) : ∑ k ∈ Finset.range (N + 1 + 4), T N k = ∑ k ∈ Finset.range (N + 1), T N k := by
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x hx1 hx2
    rw [Finset.mem_range] at hx1 hx2
    exact Tp N x (by omega) (by omega)

lemma Tz (N k : ℕ) (h : N + 4 < k) : T N k = 0 := by
  have z : Nat.choose (N + k + 4) (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold T
  rw [z]
  simp

lemma aq (N : ℕ) : a (N + 5) = ∑ k ∈ Finset.range (N + 1 + 4), T N k := by
  rw [aq0, ← Finset.sum_range_reflect (T N) (N + 1)]
  unfold a tri
  rw [if_neg (by omega), show N + 5 - 5 = N from by omega]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  obtain ⟨d, rfl⟩ : ∃ d, N = j + d := ⟨N - j, by omega⟩
  have c4 := chs j
  have s1 : (j + d + d + 5).choose (j + 5) = (j + d + d + 5).choose (2 * d) := by
    have h := Nat.choose_symm (by omega : 2 * d ≤ j + d + d + 5)
    rw [show j + d + d + 5 - 2 * d = j + 5 from by omega] at h
    exact h
  have l1 := L1 (j + d + d + 4) (2 * d) (j + d + d + 5) (2 * d) (by ring) rfl
  push_cast at l1
  have l2 : ((j + d + d + 5).choose (2 * d) : ℚ)
      = ((j : ℚ) + 2 * (d : ℚ) + 5) * ((j + d + d + 4).choose (2 * d) : ℚ) / ((j : ℚ) + 5) := by
    rw [eq_div_iff (by positivity)]
    linear_combination l1
  have hp : (-1 : ℚ) ^ (j + d + d) = (-1) ^ j := by
    rw [add_assoc, pow_add, ← two_mul, pow_mul]
    norm_num
  have hden : ((j + d + 5 : ℕ) : ℚ) + ((j + d : ℕ) : ℚ) - (j : ℚ) = (j : ℚ) + 2 * (d : ℚ) + 5 := by
    push_cast
    ring
  have hden0 : (j : ℚ) + 2 * (d : ℚ) + 5 ≠ 0 := by positivity
  have hj4 : (j : ℚ) + 5 ≠ 0 := by positivity
  rw [show j + d - j = d from by omega, show j + d + 5 - (j + d) + j = j + 5 from by omega,
    show j + d + 5 - (j + d) = 5 from by omega,
    show j + d + 5 + (j + d) - j = j + d + d + 5 from by omega, show j + d + 1 - 1 - j = d from by omega,
    hden, c4, s1, l2, T, hp]
  push_cast
  field_simp
  ring

lemma aqe (N M : ℕ) (h : N + 1 + 4 ≤ M) : a (N + 5) = ∑ k ∈ Finset.range M, T N k := by
  rw [aq]
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    exact Tz N x (by omega)

lemma G0 (m : ℕ) : G m 0 = 0 := by
  simp only [G, tKn, Nat.cast_zero, PE.ev_y_mul, zero_div, zero_mul]

lemma G1G (m k : ℕ) : G1 m k = G m (k + 1) := by
  have e2 : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by
    push_cast
    ring
  unfold G1 G
  rw [e2, show m + k + 11 = m + (k + 1) + 10 from by ring, show 2 * k + 2 = 2 * (k + 1) from by ring, show m + k + 1 = m + (k + 1) from by ring]

lemma Gtop (m : ℕ) : G m (m + 6 + 1 + 4) = 0 := by
  have z : Nat.choose (m + (m + 6 + 1 + 4) + 10) (2 * (m + 6 + 1 + 4)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold G
  rw [z]
  simp only [Nat.cast_zero, zero_mul, mul_zero]

lemma recQ (m : ℕ) :
    ((3 : ℚ) * ((32493419420 : ℚ) + ((569610990 : ℚ) * (m : ℚ) ^ 2) + ((8788755317 : ℚ) * (m : ℚ)))) * a (m + 5) + ((57568144214 : ℚ) + ((1708832970 : ℚ) * (m : ℚ) ^ 3) + ((26837160061 : ℚ) * (m : ℚ) ^ 2) + ((107564485689 : ℚ) * (m : ℚ))) * a (m + 1 + 5) + ((974215639386 : ℚ) + ((470894110 : ℚ) * (m : ℚ) ^ 3) + ((10361388689 : ℚ) * (m : ℚ) ^ 2) + ((165195044421 : ℚ) * (m : ℚ))) * a (m + 2 + 5) + ((3165807122061 : ℚ) + ((10059264970 : ℚ) * (m : ℚ) ^ 3) + ((233076191347 : ℚ) * (m : ℚ) ^ 2) + ((1646739829518 : ℚ) * (m : ℚ))) * a (m + 3 + 5) + ((874019778684 : ℚ) + ((10453330198 : ℚ) * (m : ℚ) ^ 3) + ((169848622131 : ℚ) * (m : ℚ) ^ 2) + ((741038100872 : ℚ) * (m : ℚ))) * a (m + 4 + 5) + ((-577549847835 : ℚ) + ((-250807190373 : ℚ) * (m : ℚ)) + ((-31887086110 : ℚ) * (m : ℚ) ^ 2) + ((-843873632 : ℚ) * (m : ℚ) ^ 3)) * a (m + 5 + 5) + ((4 : ℚ) * ((10231531515 : ℚ) + ((210968408 : ℚ) * (m : ℚ) ^ 2) + ((3037786490 : ℚ) * (m : ℚ)))) * a (m + 6 + 5) = 0 := by
  have h := Finset.sum_congr (rfl : Finset.range (m + 6 + 1 + 4) = Finset.range (m + 6 + 1 + 4))
    (fun k _ => pt m k)
  simp only [G1G] at h
  rw [Finset.sum_range_sub, G0, Gtop] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [aqe (m) (m + 6 + 1 + 4) (by omega), aqe (m + 1) (m + 6 + 1 + 4) (by omega), aqe (m + 2) (m + 6 + 1 + 4) (by omega), aqe (m + 3) (m + 6 + 1 + 4) (by omega), aqe (m + 4) (m + 6 + 1 + 4) (by omega), aqe (m + 5) (m + 6 + 1 + 4) (by omega), aqe (m + 6) (m + 6 + 1 + 4) (by omega)]
  linear_combination h

end R1

namespace R2



/-- The summand, as a rational number. -/
def T (N k : ℕ) : ℚ :=
  (((1 : ℚ) / 60) * ((5 : ℚ) + (N : ℚ)) * ((-1 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (N : ℚ))) * ((-4 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (N : ℚ))) * ((-3 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (N : ℚ))) * ((-2 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (N : ℚ)))) * (Nat.choose (N + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (N + k)

def tDen : PE := PE.mul (PE.c 15) (PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)))))

def tNum : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.c (-1)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.c 9) (PE.mul PE.x (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c 60889) (PE.mul PE.x (PE.add (PE.c 29757) (PE.mul PE.x (PE.add (PE.c 4700) (PE.mul PE.x (PE.c 234))))))) (PE.mul PE.y (PE.add (PE.c 12077) (PE.mul PE.x (PE.add (PE.c 3503) (PE.mul PE.x (PE.c 248))))))))))))))))

def tKn : PE := PE.mul PE.y tNum

def tOne : PE := PE.c 1

def tDen1 : PE := PE.mul (PE.c 15) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 9) (PE.x)) (PE.y)))))

def tK1 : PE := PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)

def tK2 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK3 : PE := PE.mul tK1 tOne

def tK4 : PE := PE.mul tK2 tOne

def tK5 : PE := PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)

def tK6 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK7 : PE := PE.mul tK5 tK3

def tK8 : PE := PE.mul tK6 tK4

def tK9 : PE := PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)

def tK10 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK11 : PE := PE.mul tK9 tK7

def tK12 : PE := PE.mul tK10 tK8

def tK13 : PE := PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)

def tK14 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK15 : PE := PE.mul tK13 tK11

def tK16 : PE := PE.mul tK14 tK12

def tK17 : PE := PE.add (PE.c 1) (PE.mul PE.y (PE.c 2))

def tK18 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y))

def tK19 : PE := PE.mul tK17 tOne

def tK20 : PE := PE.mul tK18 tOne

def tK21 : PE := PE.mul (PE.c 2) (PE.add (PE.c 1) (PE.y))

def tK22 : PE := PE.add (PE.add (PE.c 9) (PE.x)) (PE.y)

def tK23 : PE := PE.mul tK21 tK19

def tK24 : PE := PE.mul tK22 tK20

def tK25 : PE := PE.c 1

def tK26 : PE := PE.add (PE.c 1) (PE.y)

def tK27 : PE := PE.mul tK25 tOne

def tK28 : PE := PE.mul tK26 tOne

def tK29 : PE := PE.c 60

def tK30 : PE := PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-1)) (PE.mul PE.x (PE.c (-1)))) (PE.y)))))

def tK31 : PE := PE.c 60

def tK32 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.y))))))

def tK33 : PE := PE.c 60

def tK34 : PE := PE.mul (PE.add (PE.c 7) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.y)))))

def tK35 : PE := PE.c 60

def tK36 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 8) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y))))))

def tK37 : PE := PE.c 60

def tK38 : PE := PE.mul (PE.add (PE.c 9) (PE.x)) (PE.mul (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)))))

def tK39 : PE := PE.mul (tK29) (PE.mul (tK15) (tOne))

def tK40 : PE := PE.mul (tK30) (PE.mul (tK16) (tOne))

def tK41 : PE := PE.mul (tK31) (PE.mul (tK11) (tOne))

def tK42 : PE := PE.mul (tK32) (PE.mul (tK12) (tOne))

def tK43 : PE := PE.mul (tK33) (PE.mul (tK7) (tOne))

def tK44 : PE := PE.mul (tK34) (PE.mul (tK8) (tOne))

def tK45 : PE := PE.mul (tK35) (PE.mul (tK3) (tOne))

def tK46 : PE := PE.mul (tK36) (PE.mul (tK4) (tOne))

def tK47 : PE := PE.mul (tK37) (PE.mul (tOne) (tOne))

def tK48 : PE := PE.mul (tK38) (PE.mul (tOne) (tOne))

def tK49 : PE := PE.mul (tDen) (PE.mul (tOne) (tOne))

def tK50 : PE := PE.mul (tKn) (PE.mul (tOne) (tOne))

def tK51 : PE := PE.mul ((PE.shift tDen)) (PE.mul (tK23) (tK27))

def tK52 : PE := PE.mul (PE.c (-1)) (PE.mul ((PE.shift tKn)) (PE.mul (tK24) (tK28)))

def tK53 : PE := PE.mul (PE.add (PE.c 1) (PE.y)) (PE.mul (PE.add (PE.c 1) (PE.mul PE.y (PE.c 2))) (PE.add (PE.add (PE.c 9) (PE.x)) (PE.y)))

def tK54 : PE := PE.mul (PE.c 30) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y))))

def tK55 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 1) (PE.y)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.c 9) (PE.mul PE.x (PE.c 2))) (PE.mul (PE.add (PE.add (PE.c (-8)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.mul (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.y)) (PE.add (PE.add (PE.c 72966) (PE.mul PE.x (PE.add (PE.c 33260) (PE.mul PE.x (PE.add (PE.c 4948) (PE.mul PE.x (PE.c 234))))))) (PE.mul PE.y (PE.add (PE.c 12077) (PE.mul PE.x (PE.add (PE.c 3503) (PE.mul PE.x (PE.c 248)))))))))))))))))

def tK56 : PE := PE.mul (PE.c 60) (PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y)))))

def tK57 : PE := PE.c 1

def tK58 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.c 11) (PE.mul PE.x (PE.c 2))) (PE.add (PE.c (-24)) (PE.mul PE.x (PE.c 7))))))

def tK59 : PE := PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)

def tK60 : PE := PE.mul (PE.c (-1)) (PE.add (PE.c 936294) (PE.mul PE.x (PE.add (PE.c 567129) (PE.mul PE.x (PE.add (PE.c 129413) (PE.mul PE.x (PE.add (PE.c 13723) (PE.mul PE.x (PE.add (PE.c 679) (PE.mul PE.x (PE.c 14)))))))))))

def tK61 : PE := PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y))

def tK62 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.c 9) (PE.mul PE.x (PE.c 2))) (PE.add (PE.c 38694) (PE.mul PE.x (PE.add (PE.c 25207) (PE.mul PE.x (PE.add (PE.c 4467) (PE.mul PE.x (PE.c 248)))))))))

def tK63 : PE := PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)))

def tK64 : PE := PE.mul (PE.c (-1)) (PE.add (PE.c 874206) (PE.mul PE.x (PE.add (PE.c 1023640) (PE.mul PE.x (PE.add (PE.c 473117) (PE.mul PE.x (PE.add (PE.c 106612) (PE.mul PE.x (PE.add (PE.c 11591) (PE.mul PE.x (PE.c 482)))))))))))

def tK65 : PE := PE.mul (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 6) (PE.x)) (PE.y)) (PE.mul (PE.add (PE.add (PE.c 7) (PE.x)) (PE.y)) (PE.add (PE.add (PE.c 8) (PE.x)) (PE.y))))

def tK66 : PE := PE.mul (PE.add (PE.c 7) (PE.mul PE.x (PE.c 2))) (PE.mul (PE.add (PE.c 1103) (PE.mul PE.x (PE.c 241))) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.add (PE.c 4) (PE.x))))

def tK67 : PE := PE.c 4

def tK68 : PE := PE.mul (PE.c 2) (PE.add (PE.add (PE.c 5) (PE.x)) (PE.y))

/-- The telescoping certificate. -/
def G (m k : ℕ) : ℚ :=
  PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen
    * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))

/-- The shifted telescoping certificate. -/
def G1 (m k : ℕ) : ℚ :=
  PE.ev (m : ℚ) ((k : ℚ) + 1) tKn / PE.ev (m : ℚ) ((k : ℚ) + 1) tDen
    * ((Nat.choose (m + k + 9) (2 * k + 2) : ℚ) * (Nat.factorial (k + 1) : ℚ) * (-1 : ℚ) ^ (m + k + 1))

lemma ne1 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := by
  simp only [tDen, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))
  all_goals push_cast
  all_goals positivity

lemma ne2 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := by
  rw [PE.eq_of (PE.shift tDen) tDen1 (by decide +kernel)]
  simp only [tDen1, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))
  all_goals push_cast
  all_goals positivity

lemma ne3 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK53 ≠ 0 := by
  simp only [tK53, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (?_))
  all_goals push_cast
  all_goals positivity

lemma ne4 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK56 ≠ 0 := by
  simp only [tK56, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))
  all_goals push_cast
  all_goals positivity

set_option maxHeartbeats 4000000 in
lemma pt (m k : ℕ) :
    ((-1 : ℚ) * ((-24 : ℚ) + ((7 : ℚ) * (m : ℚ))) * ((5 : ℚ) + (m : ℚ)) * ((6 : ℚ) + (m : ℚ)) * ((11 : ℚ) + ((2 : ℚ) * (m : ℚ)))) * T (m) k + ((-936294 : ℚ) + ((-567129 : ℚ) * (m : ℚ)) + ((-129413 : ℚ) * (m : ℚ) ^ 2) + ((-13723 : ℚ) * (m : ℚ) ^ 3) + ((-679 : ℚ) * (m : ℚ) ^ 4) + ((-14 : ℚ) * (m : ℚ) ^ 5)) * T (m + 1) k + ((-1 : ℚ) * ((6 : ℚ) + (m : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((38694 : ℚ) + ((248 : ℚ) * (m : ℚ) ^ 3) + ((4467 : ℚ) * (m : ℚ) ^ 2) + ((25207 : ℚ) * (m : ℚ)))) * T (m + 2) k + ((-874206 : ℚ) + ((-1023640 : ℚ) * (m : ℚ)) + ((-473117 : ℚ) * (m : ℚ) ^ 2) + ((-106612 : ℚ) * (m : ℚ) ^ 3) + ((-11591 : ℚ) * (m : ℚ) ^ 4) + ((-482 : ℚ) * (m : ℚ) ^ 5)) * T (m + 3) k + (((4 : ℚ) + (m : ℚ)) ^ 2 * ((7 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((1103 : ℚ) + ((241 : ℚ) * (m : ℚ)))) * T (m + 4) k
      = G1 m k - G m k := by
  have fb0 : (Nat.choose (m + k + 8) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 8) (2 * k) : ℚ) := mul_comm _ _
  have f1 : (Nat.choose ((m + 4) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 8) (2 * k) : ℚ) := by
    rw [show (m + 4) + k + 4 = m + k + 8 from by ring]
    exact fb0
  have hf2 := L1 ((m + 3) + k + 4) (2 * k) (m + k + 8) (2 * k) (by ring) (by ring)
  push_cast at hf2
  have qf2 : (Nat.choose ((m + 3) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK1 = PE.ev (m : ℚ) (k : ℚ) tK2 * (Nat.choose (m + k + 8) (2 * k) : ℚ) := by
    simp only [tK1, tK2, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf2
  have f2 : (Nat.choose ((m + 3) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 = PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + k + 8) (2 * k) : ℚ) := by
    simp only [tK3, tK4, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf2 + (PE.ev (m : ℚ) (k : ℚ) tK2) * fb0
  have hf3 := L1 ((m + 2) + k + 4) (2 * k) ((m + 3) + k + 4) (2 * k) (by ring) (by ring)
  push_cast at hf3
  have qf3 : (Nat.choose ((m + 2) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK5 = PE.ev (m : ℚ) (k : ℚ) tK6 * (Nat.choose ((m + 3) + k + 4) (2 * k) : ℚ) := by
    simp only [tK5, tK6, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf3
  have f3 : (Nat.choose ((m + 2) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 = PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + k + 8) (2 * k) : ℚ) := by
    simp only [tK7, tK8, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK3) * qf3 + (PE.ev (m : ℚ) (k : ℚ) tK6) * f2
  have hf4 := L1 ((m + 1) + k + 4) (2 * k) ((m + 2) + k + 4) (2 * k) (by ring) (by ring)
  push_cast at hf4
  have qf4 : (Nat.choose ((m + 1) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK9 = PE.ev (m : ℚ) (k : ℚ) tK10 * (Nat.choose ((m + 2) + k + 4) (2 * k) : ℚ) := by
    simp only [tK9, tK10, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf4
  have f4 : (Nat.choose ((m + 1) + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 = PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + k + 8) (2 * k) : ℚ) := by
    simp only [tK11, tK12, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK7) * qf4 + (PE.ev (m : ℚ) (k : ℚ) tK10) * f3
  have hf5 := L1 (m + k + 4) (2 * k) ((m + 1) + k + 4) (2 * k) (by ring) (by ring)
  push_cast at hf5
  have qf5 : (Nat.choose (m + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK13 = PE.ev (m : ℚ) (k : ℚ) tK14 * (Nat.choose ((m + 1) + k + 4) (2 * k) : ℚ) := by
    simp only [tK13, tK14, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf5
  have f5 : (Nat.choose (m + k + 4) (2 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 = PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + k + 8) (2 * k) : ℚ) := by
    simp only [tK15, tK16, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK11) * qf5 + (PE.ev (m : ℚ) (k : ℚ) tK14) * f4
  have hf6 := L2 (m + k + 8) (2 * k) (m + k + 8) (2 * k + 1) (by ring) (by ring)
  push_cast at hf6
  have qf6 : (Nat.choose (m + k + 8) (2 * k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK17 = PE.ev (m : ℚ) (k : ℚ) tK18 * (Nat.choose (m + k + 8) (2 * k) : ℚ) := by
    simp only [tK17, tK18, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf6
  have f6 : (Nat.choose (m + k + 8) (2 * k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 = PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (m + k + 8) (2 * k) : ℚ) := by
    simp only [tK19, tK20, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf6 + (PE.ev (m : ℚ) (k : ℚ) tK18) * fb0
  have hf7 := L3 (m + k + 8) (2 * k + 1) (m + k + 9) (2 * k + 2) (by ring) (by ring)
  push_cast at hf7
  have qf7 : (Nat.choose (m + k + 9) (2 * k + 2) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK21 = PE.ev (m : ℚ) (k : ℚ) tK22 * (Nat.choose (m + k + 8) (2 * k + 1) : ℚ) := by
    simp only [tK21, tK22, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf7
  have f7 : (Nat.choose (m + k + 9) (2 * k + 2) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 = PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (m + k + 8) (2 * k) : ℚ) := by
    simp only [tK23, tK24, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK19) * qf7 + (PE.ev (m : ℚ) (k : ℚ) tK22) * f6
  have fb1 : (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.factorial (k) : ℚ) := mul_comm _ _
  have hf8 := LF (k) (0) (k + 1) (0) (by ring) (by ring)
  push_cast at hf8
  have qf8 : (Nat.factorial (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK25 = PE.ev (m : ℚ) (k : ℚ) tK26 * (Nat.factorial (k) : ℚ) := by
    simp only [tK25, tK26, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf8
  have f8 : (Nat.factorial (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK27 = PE.ev (m : ℚ) (k : ℚ) tK28 * (Nat.factorial (k) : ℚ) := by
    simp only [tK27, tK28, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf8 + (PE.ev (m : ℚ) (k : ℚ) tK26) * fb1
  have hphF0 : (1 : ℚ) * (((1 : ℚ) / 60) * ((5 : ℚ) + (m : ℚ)) * ((-1 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-4 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-3 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-2 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK29 = PE.ev (m : ℚ) (k : ℚ) tK30 := by
    simp only [tK29, tK30, PE.ev]
    push_cast
    ring
  have hphF1 : (-1 : ℚ) * (((1 : ℚ) / 60) * ((6 : ℚ) + (m : ℚ)) * ((-5 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-4 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-3 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-2 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK31 = PE.ev (m : ℚ) (k : ℚ) tK32 := by
    simp only [tK31, tK32, PE.ev]
    push_cast
    ring
  have hphF2 : (1 : ℚ) * (((1 : ℚ) / 60) * ((7 : ℚ) + (m : ℚ)) * ((-6 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-5 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-4 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-3 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK33 = PE.ev (m : ℚ) (k : ℚ) tK34 := by
    simp only [tK33, tK34, PE.ev]
    push_cast
    ring
  have hphF3 : (-1 : ℚ) * (((1 : ℚ) / 60) * ((8 : ℚ) + (m : ℚ)) * ((-7 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-6 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-5 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-4 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK35 = PE.ev (m : ℚ) (k : ℚ) tK36 := by
    simp only [tK35, tK36, PE.ev]
    push_cast
    ring
  have hphF4 : (1 : ℚ) * (((1 : ℚ) / 60) * ((9 : ℚ) + (m : ℚ)) * ((-8 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-7 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-6 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ))) * ((-5 : ℚ) + (k : ℚ) + ((-1 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK37 = PE.ev (m : ℚ) (k : ℚ) tK38 := by
    simp only [tK37, tK38, PE.ev]
    push_cast
    ring
  have hdhG0 : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := ne1 m k
  have hphG0 : PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen * PE.ev (m : ℚ) (k : ℚ) tDen = PE.ev (m : ℚ) (k : ℚ) tKn := (eq_div_iff hdhG0).mp rfl
  have hdhG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := ne2 m k
  have hphG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) / PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) * PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) = PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) := (eq_div_iff hdhG1).mp rfl
  have hF0u : T (m) k * PE.ev (m : ℚ) (k : ℚ) tK39 = PE.ev (m : ℚ) (k : ℚ) tK40 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK39, tK40, PE.ev]
    linear_combination ((Nat.choose (m + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF0 + (PE.ev (m : ℚ) (k : ℚ) tK30 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f5 + (PE.ev (m : ℚ) (k : ℚ) tK30 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + k + 8) (2 * k) : ℚ)) * fb1
  have hF0 := hF0u
  have hF1u : T (m + 1) k * PE.ev (m : ℚ) (k : ℚ) tK41 = PE.ev (m : ℚ) (k : ℚ) tK42 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK41, tK42, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 1) + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF1 + (PE.ev (m : ℚ) (k : ℚ) tK32 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f4 + (PE.ev (m : ℚ) (k : ℚ) tK32 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + k + 8) (2 * k) : ℚ)) * fb1
  have hF1 := hF1u
  have hF2u : T (m + 2) k * PE.ev (m : ℚ) (k : ℚ) tK43 = PE.ev (m : ℚ) (k : ℚ) tK44 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK43, tK44, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 2) + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF2 + (PE.ev (m : ℚ) (k : ℚ) tK34 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f3 + (PE.ev (m : ℚ) (k : ℚ) tK34 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + k + 8) (2 * k) : ℚ)) * fb1
  have hF2 := hF2u
  have hF3u : T (m + 3) k * PE.ev (m : ℚ) (k : ℚ) tK45 = PE.ev (m : ℚ) (k : ℚ) tK46 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK45, tK46, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 3) + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF3 + (PE.ev (m : ℚ) (k : ℚ) tK36 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f2 + (PE.ev (m : ℚ) (k : ℚ) tK36 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + k + 8) (2 * k) : ℚ)) * fb1
  have hF3 := hF3u
  have hF4u : T (m + 4) k * PE.ev (m : ℚ) (k : ℚ) tK47 = PE.ev (m : ℚ) (k : ℚ) tK48 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [T, tK47, tK48, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 4) + k + 4) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphF4 + (PE.ev (m : ℚ) (k : ℚ) tK38 * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f1 + (PE.ev (m : ℚ) (k : ℚ) tK38 * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 8) (2 * k) : ℚ)) * fb1
  have hF4 := hF4u
  have hG0u : G m k * PE.ev (m : ℚ) (k : ℚ) tK49 = PE.ev (m : ℚ) (k : ℚ) tK50 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [G, tK49, tK50, PE.ev]
    linear_combination ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne * (-1 : ℚ) ^ (m + k)) * hphG0 + (PE.ev (m : ℚ) (k : ℚ) tKn * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tKn * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 8) (2 * k) : ℚ)) * fb1
  have hG0 := hG0u
  have hG1u : G1 m k * PE.ev (m : ℚ) (k : ℚ) tK51 = PE.ev (m : ℚ) (k : ℚ) tK52 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    simp only [G1, tK51, tK52, PE.ev]
    push_cast
    simp only [PE.ev_shift]
    linear_combination (-1 : ℚ) * (((Nat.choose (m + k + 9) (2 * k + 2) : ℚ) * (Nat.factorial (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 * PE.ev (m : ℚ) (k : ℚ) tK27 * (-1 : ℚ) ^ (m + k)) * hphG1) + (-1 : ℚ) * ((PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * (-1 : ℚ) ^ (m + k) * (Nat.factorial (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK27) * f7) + (-1 : ℚ) * ((PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * (-1 : ℚ) ^ (m + k) * PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (m + k + 8) (2 * k) : ℚ)) * f8)
  have e1hG1 := PE.eq_of tK51 (PE.mul tK54 tK53) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hG1
  have e2hG1 := PE.eq_of tK52 (PE.mul tK55 tK53) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hG1
  have hghG1 : PE.ev (m : ℚ) (k : ℚ) tK53 ≠ 0 := ne3 m k
  have hG1 : G1 m k * PE.ev (m : ℚ) (k : ℚ) tK54 = PE.ev (m : ℚ) (k : ℚ) tK55 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) := by
    apply mul_right_cancel₀ hghG1
    linear_combination hG1u - (G1 m k) * e1hG1 + ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) * e2hG1
  have hD : PE.ev (m : ℚ) (k : ℚ) tK56 ≠ 0 := ne4 m k
  have EhF0 := PE.eq_of (PE.mul tK39 tK57) tK56 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF0
  have hchF0 : PE.ev (m : ℚ) (k : ℚ) tK58 = ((-1 : ℚ) * ((-24 : ℚ) + ((7 : ℚ) * (m : ℚ))) * ((5 : ℚ) + (m : ℚ)) * ((6 : ℚ) + (m : ℚ)) * ((11 : ℚ) + ((2 : ℚ) * (m : ℚ)))) := by
    simp only [tK58, PE.ev]
    push_cast
    ring
  have EhF1 := PE.eq_of (PE.mul tK41 tK59) tK56 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF1
  have hchF1 : PE.ev (m : ℚ) (k : ℚ) tK60 = ((-936294 : ℚ) + ((-567129 : ℚ) * (m : ℚ)) + ((-129413 : ℚ) * (m : ℚ) ^ 2) + ((-13723 : ℚ) * (m : ℚ) ^ 3) + ((-679 : ℚ) * (m : ℚ) ^ 4) + ((-14 : ℚ) * (m : ℚ) ^ 5)) := by
    simp only [tK60, PE.ev]
    push_cast
    ring
  have EhF2 := PE.eq_of (PE.mul tK43 tK61) tK56 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF2
  have hchF2 : PE.ev (m : ℚ) (k : ℚ) tK62 = ((-1 : ℚ) * ((6 : ℚ) + (m : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((38694 : ℚ) + ((248 : ℚ) * (m : ℚ) ^ 3) + ((4467 : ℚ) * (m : ℚ) ^ 2) + ((25207 : ℚ) * (m : ℚ)))) := by
    simp only [tK62, PE.ev]
    push_cast
    ring
  have EhF3 := PE.eq_of (PE.mul tK45 tK63) tK56 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF3
  have hchF3 : PE.ev (m : ℚ) (k : ℚ) tK64 = ((-874206 : ℚ) + ((-1023640 : ℚ) * (m : ℚ)) + ((-473117 : ℚ) * (m : ℚ) ^ 2) + ((-106612 : ℚ) * (m : ℚ) ^ 3) + ((-11591 : ℚ) * (m : ℚ) ^ 4) + ((-482 : ℚ) * (m : ℚ) ^ 5)) := by
    simp only [tK64, PE.ev]
    push_cast
    ring
  have EhF4 := PE.eq_of (PE.mul tK47 tK65) tK56 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF4
  have hchF4 : PE.ev (m : ℚ) (k : ℚ) tK66 = (((4 : ℚ) + (m : ℚ)) ^ 2 * ((7 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((1103 : ℚ) + ((241 : ℚ) * (m : ℚ)))) := by
    simp only [tK66, PE.ev]
    push_cast
    ring
  have EhG0 := PE.eq_of (PE.mul tK49 tK67) tK56 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG0
  have EhG1 := PE.eq_of (PE.mul tK54 tK68) tK56 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG1
  have hI := PE.zero_of (PE.add (PE.mul tK58 (PE.mul tK57 tK40)) (PE.add (PE.mul tK60 (PE.mul tK59 tK42)) (PE.add (PE.mul tK62 (PE.mul tK61 tK44)) (PE.add (PE.mul tK64 (PE.mul tK63 tK46)) (PE.add (PE.mul tK66 (PE.mul tK65 tK48)) (PE.add (PE.mul tK67 tK50) (PE.mul (PE.c (-1)) (PE.mul tK68 tK55)))))))) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at hI
  push_cast at hI
  apply mul_right_cancel₀ hD
  linear_combination (((-1 : ℚ) * ((-24 : ℚ) + ((7 : ℚ) * (m : ℚ))) * ((5 : ℚ) + (m : ℚ)) * ((6 : ℚ) + (m : ℚ)) * ((11 : ℚ) + ((2 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK57) * hF0 - (((-1 : ℚ) * ((-24 : ℚ) + ((7 : ℚ) * (m : ℚ))) * ((5 : ℚ) + (m : ℚ)) * ((6 : ℚ) + (m : ℚ)) * ((11 : ℚ) + ((2 : ℚ) * (m : ℚ)))) * T (m) k) * EhF0 - (PE.ev (m : ℚ) (k : ℚ) tK57 * PE.ev (m : ℚ) (k : ℚ) tK40 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF0 + (((-936294 : ℚ) + ((-567129 : ℚ) * (m : ℚ)) + ((-129413 : ℚ) * (m : ℚ) ^ 2) + ((-13723 : ℚ) * (m : ℚ) ^ 3) + ((-679 : ℚ) * (m : ℚ) ^ 4) + ((-14 : ℚ) * (m : ℚ) ^ 5)) * PE.ev (m : ℚ) (k : ℚ) tK59) * hF1 - (((-936294 : ℚ) + ((-567129 : ℚ) * (m : ℚ)) + ((-129413 : ℚ) * (m : ℚ) ^ 2) + ((-13723 : ℚ) * (m : ℚ) ^ 3) + ((-679 : ℚ) * (m : ℚ) ^ 4) + ((-14 : ℚ) * (m : ℚ) ^ 5)) * T (m + 1) k) * EhF1 - (PE.ev (m : ℚ) (k : ℚ) tK59 * PE.ev (m : ℚ) (k : ℚ) tK42 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF1 + (((-1 : ℚ) * ((6 : ℚ) + (m : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((38694 : ℚ) + ((248 : ℚ) * (m : ℚ) ^ 3) + ((4467 : ℚ) * (m : ℚ) ^ 2) + ((25207 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK61) * hF2 - (((-1 : ℚ) * ((6 : ℚ) + (m : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((38694 : ℚ) + ((248 : ℚ) * (m : ℚ) ^ 3) + ((4467 : ℚ) * (m : ℚ) ^ 2) + ((25207 : ℚ) * (m : ℚ)))) * T (m + 2) k) * EhF2 - (PE.ev (m : ℚ) (k : ℚ) tK61 * PE.ev (m : ℚ) (k : ℚ) tK44 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF2 + (((-874206 : ℚ) + ((-1023640 : ℚ) * (m : ℚ)) + ((-473117 : ℚ) * (m : ℚ) ^ 2) + ((-106612 : ℚ) * (m : ℚ) ^ 3) + ((-11591 : ℚ) * (m : ℚ) ^ 4) + ((-482 : ℚ) * (m : ℚ) ^ 5)) * PE.ev (m : ℚ) (k : ℚ) tK63) * hF3 - (((-874206 : ℚ) + ((-1023640 : ℚ) * (m : ℚ)) + ((-473117 : ℚ) * (m : ℚ) ^ 2) + ((-106612 : ℚ) * (m : ℚ) ^ 3) + ((-11591 : ℚ) * (m : ℚ) ^ 4) + ((-482 : ℚ) * (m : ℚ) ^ 5)) * T (m + 3) k) * EhF3 - (PE.ev (m : ℚ) (k : ℚ) tK63 * PE.ev (m : ℚ) (k : ℚ) tK46 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF3 + ((((4 : ℚ) + (m : ℚ)) ^ 2 * ((7 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((1103 : ℚ) + ((241 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK65) * hF4 - ((((4 : ℚ) + (m : ℚ)) ^ 2 * ((7 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((1103 : ℚ) + ((241 : ℚ) * (m : ℚ)))) * T (m + 4) k) * EhF4 - (PE.ev (m : ℚ) (k : ℚ) tK65 * PE.ev (m : ℚ) (k : ℚ) tK48 * ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k))) * hchF4 + (PE.ev (m : ℚ) (k : ℚ) tK67) * hG0 - (G m k) * EhG0 - (PE.ev (m : ℚ) (k : ℚ) tK68) * hG1 + (G1 m k) * EhG1 + ((Nat.choose (m + k + 8) (2 * k) : ℚ) * (Nat.factorial (k) : ℚ) * (-1 : ℚ) ^ (m + k)) * hI

lemma chs (j : ℕ) : ((j + 5).choose 5 : ℚ) = ((j : ℚ) + 5) * ((j : ℚ) + 4) * ((j : ℚ) + 3) * ((j : ℚ) + 2) * ((j : ℚ) + 1) / 120 := by
  have h5 := L3 (j + 4) 4 (j + 5) 5 rfl rfl
  have h4 := L3 (j + 3) 3 (j + 4) 4 rfl rfl
  have h3 := L3 (j + 2) 2 (j + 3) 3 rfl rfl
  have h2 := L3 (j + 1) 1 (j + 2) 2 rfl rfl
  have h1 : ((j + 1).choose 1 : ℚ) = (j : ℚ) + 1 := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  push_cast at h5 h4 h3 h2
  rw [eq_div_iff (by norm_num)]
  linear_combination 24 * h5 + 6 * ((j : ℚ) + 5) * h4 + 2 * ((j : ℚ) + 5) * ((j : ℚ) + 4) * h3 + 1 * ((j : ℚ) + 5) * ((j : ℚ) + 4) * ((j : ℚ) + 3) * h2 + 1 * ((j : ℚ) + 5) * ((j : ℚ) + 4) * ((j : ℚ) + 3) * ((j : ℚ) + 2) * h1

lemma Tp (N k : ℕ) (h1 : N < k) (h2 : k ≤ N + 4) : T N k = 0 := by
  have hk : k = N + 1 ∨ k = N + 2 ∨ k = N + 3 ∨ k = N + 4 := by omega
  unfold T
  rcases hk with rfl | rfl | rfl | rfl <;>
  · push_cast
    ring

lemma aq0 (N : ℕ) : ∑ k ∈ Finset.range (N + 1 + 4), T N k = ∑ k ∈ Finset.range (N + 1), T N k := by
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x hx1 hx2
    rw [Finset.mem_range] at hx1 hx2
    exact Tp N x (by omega) (by omega)

lemma Tz (N k : ℕ) (h : N + 4 < k) : T N k = 0 := by
  have z : Nat.choose (N + k + 4) (2 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold T
  rw [z]
  simp

lemma aq (N : ℕ) : a (N + 5) = ∑ k ∈ Finset.range (N + 1 + 4), T N k := by
  rw [aq0, ← Finset.sum_range_reflect (T N) (N + 1)]
  unfold a tri
  rw [if_neg (by omega), show N + 5 - 5 = N from by omega]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  obtain ⟨d, rfl⟩ : ∃ d, N = j + d := ⟨N - j, by omega⟩
  have c4 := chs j
  have s1 : (j + d + d + 5).choose (j + 5) = (j + d + d + 5).choose (2 * d) := by
    have h := Nat.choose_symm (by omega : 2 * d ≤ j + d + d + 5)
    rw [show j + d + d + 5 - 2 * d = j + 5 from by omega] at h
    exact h
  have l1 := L1 (j + d + d + 4) (2 * d) (j + d + d + 5) (2 * d) (by ring) rfl
  push_cast at l1
  have l2 : ((j + d + d + 5).choose (2 * d) : ℚ)
      = ((j : ℚ) + 2 * (d : ℚ) + 5) * ((j + d + d + 4).choose (2 * d) : ℚ) / ((j : ℚ) + 5) := by
    rw [eq_div_iff (by positivity)]
    linear_combination l1
  have hp : (-1 : ℚ) ^ (j + d + d) = (-1) ^ j := by
    rw [add_assoc, pow_add, ← two_mul, pow_mul]
    norm_num
  have hden : ((j + d + 5 : ℕ) : ℚ) + ((j + d : ℕ) : ℚ) - (j : ℚ) = (j : ℚ) + 2 * (d : ℚ) + 5 := by
    push_cast
    ring
  have hden0 : (j : ℚ) + 2 * (d : ℚ) + 5 ≠ 0 := by positivity
  have hj4 : (j : ℚ) + 5 ≠ 0 := by positivity
  rw [show j + d - j = d from by omega, show j + d + 5 - (j + d) + j = j + 5 from by omega,
    show j + d + 5 - (j + d) = 5 from by omega,
    show j + d + 5 + (j + d) - j = j + d + d + 5 from by omega, show j + d + 1 - 1 - j = d from by omega,
    hden, c4, s1, l2, T, hp]
  push_cast
  field_simp
  ring

lemma aqe (N M : ℕ) (h : N + 1 + 4 ≤ M) : a (N + 5) = ∑ k ∈ Finset.range M, T N k := by
  rw [aq]
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    exact Tz N x (by omega)

lemma G0 (m : ℕ) : G m 0 = 0 := by
  simp only [G, tKn, Nat.cast_zero, PE.ev_y_mul, zero_div, zero_mul]

lemma G1G (m k : ℕ) : G1 m k = G m (k + 1) := by
  have e2 : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by
    push_cast
    ring
  unfold G1 G
  rw [e2, show m + k + 9 = m + (k + 1) + 8 from by ring, show 2 * k + 2 = 2 * (k + 1) from by ring, show m + k + 1 = m + (k + 1) from by ring]

lemma Gtop (m : ℕ) : G m (m + 4 + 1 + 4) = 0 := by
  have z : Nat.choose (m + (m + 4 + 1 + 4) + 8) (2 * (m + 4 + 1 + 4)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold G
  rw [z]
  simp only [Nat.cast_zero, zero_mul, mul_zero]

lemma recQ (m : ℕ) :
    ((-1 : ℚ) * ((-24 : ℚ) + ((7 : ℚ) * (m : ℚ))) * ((5 : ℚ) + (m : ℚ)) * ((6 : ℚ) + (m : ℚ)) * ((11 : ℚ) + ((2 : ℚ) * (m : ℚ)))) * a (m + 5) + ((-936294 : ℚ) + ((-567129 : ℚ) * (m : ℚ)) + ((-129413 : ℚ) * (m : ℚ) ^ 2) + ((-13723 : ℚ) * (m : ℚ) ^ 3) + ((-679 : ℚ) * (m : ℚ) ^ 4) + ((-14 : ℚ) * (m : ℚ) ^ 5)) * a (m + 1 + 5) + ((-1 : ℚ) * ((6 : ℚ) + (m : ℚ)) * ((9 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((38694 : ℚ) + ((248 : ℚ) * (m : ℚ) ^ 3) + ((4467 : ℚ) * (m : ℚ) ^ 2) + ((25207 : ℚ) * (m : ℚ)))) * a (m + 2 + 5) + ((-874206 : ℚ) + ((-1023640 : ℚ) * (m : ℚ)) + ((-473117 : ℚ) * (m : ℚ) ^ 2) + ((-106612 : ℚ) * (m : ℚ) ^ 3) + ((-11591 : ℚ) * (m : ℚ) ^ 4) + ((-482 : ℚ) * (m : ℚ) ^ 5)) * a (m + 3 + 5) + (((4 : ℚ) + (m : ℚ)) ^ 2 * ((7 : ℚ) + ((2 : ℚ) * (m : ℚ))) * ((1103 : ℚ) + ((241 : ℚ) * (m : ℚ)))) * a (m + 4 + 5) = 0 := by
  have h := Finset.sum_congr (rfl : Finset.range (m + 4 + 1 + 4) = Finset.range (m + 4 + 1 + 4))
    (fun k _ => pt m k)
  simp only [G1G] at h
  rw [Finset.sum_range_sub, G0, Gtop] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [aqe (m) (m + 4 + 1 + 4) (by omega), aqe (m + 1) (m + 4 + 1 + 4) (by omega), aqe (m + 2) (m + 4 + 1 + 4) (by omega), aqe (m + 3) (m + 4 + 1 + 4) (by omega), aqe (m + 4) (m + 4 + 1 + 4) (by omega)]
  linear_combination h

end R2

end OMA.P000185

open OMA.S_oeis_a000185 OMA.P000185 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000185.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have e1 : m + 11 - 1 = m + 5 + 5 := by omega
    have e2 : m + 11 - 2 = m + 4 + 5 := by omega
    have e3 : m + 11 - 3 = m + 3 + 5 := by omega
    have e4 : m + 11 - 4 = m + 2 + 5 := by omega
    have e5 : m + 11 - 5 = m + 1 + 5 := by omega
    have e6 : m + 11 - 6 = m + 5 := by omega
    rw [e1, e2, e3, e4, e5, e6]
    have r := R1.recQ m
    push_cast
    linear_combination r
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have e1 : m + 9 - 1 = m + 3 + 5 := by omega
    have e2 : m + 9 - 2 = m + 2 + 5 := by omega
    have e3 : m + 9 - 3 = m + 1 + 5 := by omega
    have e4 : m + 9 - 4 = m + 5 := by omega
    rw [e1, e2, e3, e4]
    have r := R2.recQ m
    push_cast
    linear_combination r
