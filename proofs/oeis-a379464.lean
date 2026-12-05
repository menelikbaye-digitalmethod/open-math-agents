import OMAStatements.S_oeis_a379464

namespace OMA.P379464

open OMA.S_oeis_a379464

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

namespace R1



/-- The summand, as a rational number. -/
def T (N k : ℕ) : ℚ :=
  ((3 : ℚ) * (1 / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))))) * (Nat.choose (N) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)

def tDen : PE := PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.c 7) (PE.x)) (PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))))))

def tNum : PE := PE.mul (PE.c (-4608)) (PE.mul (PE.add (PE.c 1) (PE.y)) (PE.mul (PE.add (PE.c (-1)) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.c 1) (PE.mul PE.y (PE.c 3))) (PE.mul (PE.add (PE.c 2) (PE.mul PE.y (PE.c 3))) (PE.mul (PE.add (PE.c (-3)) (PE.mul PE.y (PE.c 4))) (PE.add (PE.c (-1)) (PE.mul PE.y (PE.c 4))))))))

def tKn : PE := PE.mul PE.y tNum

def tOne : PE := PE.c 1

def tK1 : PE := PE.add (PE.c 7) (PE.x)

def tK2 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK3 : PE := PE.mul tK1 tOne

def tK4 : PE := PE.mul tK2 tOne

def tK5 : PE := PE.add (PE.c 6) (PE.x)

def tK6 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK7 : PE := PE.mul tK5 tK3

def tK8 : PE := PE.mul tK6 tK4

def tK9 : PE := PE.add (PE.c 5) (PE.x)

def tK10 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK11 : PE := PE.mul tK9 tK7

def tK12 : PE := PE.mul tK10 tK8

def tK13 : PE := PE.add (PE.c 4) (PE.x)

def tK14 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK15 : PE := PE.mul tK13 tK11

def tK16 : PE := PE.mul tK14 tK12

def tK17 : PE := PE.add (PE.c 3) (PE.x)

def tK18 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-3)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK19 : PE := PE.mul tK17 tK15

def tK20 : PE := PE.mul tK18 tK16

def tK21 : PE := PE.add (PE.c 2) (PE.x)

def tK22 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-2)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK23 : PE := PE.mul tK21 tK19

def tK24 : PE := PE.mul tK22 tK20

def tK25 : PE := PE.add (PE.c 1) (PE.x)

def tK26 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-1)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK27 : PE := PE.mul tK25 tK23

def tK28 : PE := PE.mul tK26 tK24

def tK29 : PE := PE.add (PE.c 1) (PE.mul PE.y (PE.c 4))

def tK30 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK31 : PE := PE.mul tK29 tOne

def tK32 : PE := PE.mul tK30 tOne

def tK33 : PE := PE.mul (PE.c 2) (PE.add (PE.c 1) (PE.mul PE.y (PE.c 2)))

def tK34 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK35 : PE := PE.mul tK33 tK31

def tK36 : PE := PE.mul tK34 tK32

def tK37 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK38 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK39 : PE := PE.mul tK37 tK35

def tK40 : PE := PE.mul tK38 tK36

def tK41 : PE := PE.mul (PE.c 4) (PE.add (PE.c 1) (PE.y))

def tK42 : PE := PE.mul (PE.c (-1)) (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4)))

def tK43 : PE := PE.mul tK41 tK39

def tK44 : PE := PE.mul tK42 tK40

def tK45 : PE := PE.add (PE.c 4) (PE.mul PE.y (PE.c 3))

def tK46 : PE := PE.mul (PE.c 4) (PE.add (PE.c 1) (PE.y))

def tK47 : PE := PE.mul tK45 tOne

def tK48 : PE := PE.mul tK46 tOne

def tK49 : PE := PE.add (PE.c 5) (PE.mul PE.y (PE.c 3))

def tK50 : PE := PE.add (PE.c 5) (PE.mul PE.y (PE.c 4))

def tK51 : PE := PE.mul tK49 tK47

def tK52 : PE := PE.mul tK50 tK48

def tK53 : PE := PE.mul (PE.c 3) (PE.add (PE.c 2) (PE.y))

def tK54 : PE := PE.mul (PE.c 2) (PE.add (PE.c 3) (PE.mul PE.y (PE.c 2)))

def tK55 : PE := PE.mul tK53 tK51

def tK56 : PE := PE.mul tK54 tK52

def tK57 : PE := PE.add (PE.c 1) (PE.y)

def tK58 : PE := PE.add (PE.c 7) (PE.mul PE.y (PE.c 4))

def tK59 : PE := PE.mul tK57 tK55

def tK60 : PE := PE.mul tK58 tK56

def tK61 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK62 : PE := PE.c 3

def tK63 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK64 : PE := PE.c 3

def tK65 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK66 : PE := PE.c 3

def tK67 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK68 : PE := PE.c 3

def tK69 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK70 : PE := PE.c 3

def tK71 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK72 : PE := PE.c 3

def tK73 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK74 : PE := PE.c 3

def tK75 : PE := PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))

def tK76 : PE := PE.c 3

def tK77 : PE := PE.mul (tK61) (PE.mul (tK27) (tOne))

def tK78 : PE := PE.mul (tK62) (PE.mul (tK28) (tOne))

def tK79 : PE := PE.mul (tK63) (PE.mul (tK23) (tOne))

def tK80 : PE := PE.mul (tK64) (PE.mul (tK24) (tOne))

def tK81 : PE := PE.mul (tK65) (PE.mul (tK19) (tOne))

def tK82 : PE := PE.mul (tK66) (PE.mul (tK20) (tOne))

def tK83 : PE := PE.mul (tK67) (PE.mul (tK15) (tOne))

def tK84 : PE := PE.mul (tK68) (PE.mul (tK16) (tOne))

def tK85 : PE := PE.mul (tK69) (PE.mul (tK11) (tOne))

def tK86 : PE := PE.mul (tK70) (PE.mul (tK12) (tOne))

def tK87 : PE := PE.mul (tK71) (PE.mul (tK7) (tOne))

def tK88 : PE := PE.mul (tK72) (PE.mul (tK8) (tOne))

def tK89 : PE := PE.mul (tK73) (PE.mul (tK3) (tOne))

def tK90 : PE := PE.mul (tK74) (PE.mul (tK4) (tOne))

def tK91 : PE := PE.mul (tK75) (PE.mul (tOne) (tOne))

def tK92 : PE := PE.mul (tK76) (PE.mul (tOne) (tOne))

def tK93 : PE := PE.mul (tDen) (PE.mul (tOne) (tOne))

def tK94 : PE := PE.mul (tKn) (PE.mul (tOne) (tOne))

def tK95 : PE := PE.mul ((PE.shift tDen)) (PE.mul (tK43) (tK59))

def tK96 : PE := PE.mul ((PE.shift tKn)) (PE.mul (tK44) (tK60))

def tK97 : PE := PE.mul (PE.c 24) (PE.mul (PE.add (PE.c 2) (PE.y)) (PE.mul (PE.add (PE.c 1) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.c 4) (PE.mul PE.y (PE.c 3))) (PE.mul (PE.add (PE.c 5) (PE.mul PE.y (PE.c 3))) (PE.mul (PE.add (PE.c 1) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.c 3) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.c 7) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.c 1) (PE.y)) (PE.add (PE.c 1) (PE.y))))))))))

def tK98 : PE := PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.add (PE.c 7) (PE.x))))

def tK99 : PE := PE.mul (PE.c (-1536)) (PE.mul (PE.add (PE.c 3) (PE.mul PE.y (PE.c 2))) (PE.mul (PE.add (PE.c 5) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.add (PE.c (-7)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.add (PE.c (-6)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4))) (PE.mul (PE.add (PE.add (PE.c (-5)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4))) (PE.add (PE.add (PE.c (-4)) (PE.mul PE.x (PE.c (-1)))) (PE.mul PE.y (PE.c 4))))))))

def tK100 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.mul (PE.add (PE.c 7) (PE.x)) (PE.add (PE.c 3) (PE.mul PE.y (PE.c 4)))))))))

def tK101 : PE := PE.c 1

def tK102 : PE := PE.mul (PE.c 229) (PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.add (PE.c 3) (PE.x))))

def tK103 : PE := PE.add (PE.c 1) (PE.x)

def tK104 : PE := PE.mul (PE.c (-1)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.add (PE.c 4310) (PE.mul PE.x (PE.c 579)))))

def tK105 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.add (PE.c 2) (PE.x))

def tK106 : PE := PE.mul (PE.add (PE.c 3) (PE.x)) (PE.add (PE.c 26207) (PE.mul PE.x (PE.add (PE.c 5581) (PE.mul PE.x (PE.c 201)))))

def tK107 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.add (PE.c 3) (PE.x)))

def tK108 : PE := PE.add (PE.c 20433) (PE.mul PE.x (PE.add (PE.c 33021) (PE.mul PE.x (PE.add (PE.c 9097) (PE.mul PE.x (PE.c 689))))))

def tK109 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.add (PE.c 4) (PE.x))))

def tK110 : PE := PE.mul (PE.c (-15)) (PE.add (PE.c 15632) (PE.mul PE.x (PE.add (PE.c 7579) (PE.mul PE.x (PE.add (PE.c 1206) (PE.mul PE.x (PE.c 63)))))))

def tK111 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.add (PE.c 5) (PE.x)))))

def tK112 : PE := PE.mul (PE.c 3) (PE.add (PE.c 76314) (PE.mul PE.x (PE.add (PE.c 31334) (PE.mul PE.x (PE.add (PE.c 4239) (PE.mul PE.x (PE.c 189)))))))

def tK113 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.add (PE.c 6) (PE.x))))))

def tK114 : PE := PE.mul (PE.c (-3)) (PE.add (PE.c 38665) (PE.mul PE.x (PE.add (PE.c 13768) (PE.mul PE.x (PE.add (PE.c 1620) (PE.mul PE.x (PE.c 63)))))))

def tK115 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.mul (PE.add (PE.c 4) (PE.x)) (PE.mul (PE.add (PE.c 5) (PE.x)) (PE.mul (PE.add (PE.c 6) (PE.x)) (PE.add (PE.c 7) (PE.x)))))))

def tK116 : PE := PE.mul (PE.c 3) (PE.mul (PE.add (PE.c 11) (PE.x)) (PE.mul (PE.add (PE.c 25) (PE.mul PE.x (PE.c 3))) (PE.add (PE.c 29) (PE.mul PE.x (PE.c 3)))))

def tK117 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.add (PE.c 3) (PE.x)))

def tK118 : PE := PE.mul (PE.add (PE.c 1) (PE.x)) (PE.mul (PE.add (PE.c 2) (PE.x)) (PE.mul (PE.add (PE.c 3) (PE.x)) (PE.add (PE.c 3) (PE.mul PE.y (PE.c 4)))))

/-- The telescoping certificate. -/
def G (m k : ℕ) : ℚ :=
  PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen
    * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ))

lemma ne1 (k : ℕ) : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne2 (k : ℕ) : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne3 (k : ℕ) : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne4 (k : ℕ) : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne5 (k : ℕ) : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne6 (k : ℕ) : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne7 (k : ℕ) : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne8 (k : ℕ) : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := by
  positivity

lemma ne9 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := by
  simp only [tDen, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))
  all_goals push_cast
  all_goals positivity

lemma ne10 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := by
  simp only [tDen, PE.shift, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))
  all_goals push_cast
  all_goals positivity

lemma ne11 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK97 ≠ 0 := by
  simp only [tK97, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_)))))))))
  all_goals push_cast
  all_goals positivity

lemma ne12 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK100 ≠ 0 := by
  simp only [tK100, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_)))))))
  all_goals push_cast
  all_goals positivity

set_option maxHeartbeats 4000000 in
lemma pt (m k : ℕ) :
    ((229 : ℚ) * ((1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ))) * T (m) k + ((-1 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4310 : ℚ) + ((579 : ℚ) * (m : ℚ)))) * T (m + 1) k + (((3 : ℚ) + (m : ℚ)) * ((26207 : ℚ) + ((201 : ℚ) * (m : ℚ) ^ 2) + ((5581 : ℚ) * (m : ℚ)))) * T (m + 2) k + ((20433 : ℚ) + ((689 : ℚ) * (m : ℚ) ^ 3) + ((9097 : ℚ) * (m : ℚ) ^ 2) + ((33021 : ℚ) * (m : ℚ))) * T (m + 3) k + ((-15 : ℚ) * ((15632 : ℚ) + ((63 : ℚ) * (m : ℚ) ^ 3) + ((1206 : ℚ) * (m : ℚ) ^ 2) + ((7579 : ℚ) * (m : ℚ)))) * T (m + 4) k + ((3 : ℚ) * ((76314 : ℚ) + ((189 : ℚ) * (m : ℚ) ^ 3) + ((4239 : ℚ) * (m : ℚ) ^ 2) + ((31334 : ℚ) * (m : ℚ)))) * T (m + 5) k + ((-3 : ℚ) * ((38665 : ℚ) + ((63 : ℚ) * (m : ℚ) ^ 3) + ((1620 : ℚ) * (m : ℚ) ^ 2) + ((13768 : ℚ) * (m : ℚ)))) * T (m + 6) k + ((3 : ℚ) * ((11 : ℚ) + (m : ℚ)) * ((25 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((29 : ℚ) + ((3 : ℚ) * (m : ℚ)))) * T (m + 7) k
      = G m (k + 1) - G m k := by
  have fb0 : (Nat.choose (m + 7) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 7) (4 * k) : ℚ) := mul_comm _ _
  have hf1 := L1 (m + 6) (4 * k) (m + 7) (4 * k) (by ring) (by ring)
  push_cast at hf1
  have qf1 : (Nat.choose (m + 6) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK1 = PE.ev (m : ℚ) (k : ℚ) tK2 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK1, tK2, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf1
  have f1 : (Nat.choose (m + 6) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 = PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK3, tK4, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf1 + (PE.ev (m : ℚ) (k : ℚ) tK2) * fb0
  have hf2 := L1 (m + 5) (4 * k) (m + 6) (4 * k) (by ring) (by ring)
  push_cast at hf2
  have qf2 : (Nat.choose (m + 5) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK5 = PE.ev (m : ℚ) (k : ℚ) tK6 * (Nat.choose (m + 6) (4 * k) : ℚ) := by
    simp only [tK5, tK6, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf2
  have f2 : (Nat.choose (m + 5) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 = PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK7, tK8, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK3) * qf2 + (PE.ev (m : ℚ) (k : ℚ) tK6) * f1
  have hf3 := L1 (m + 4) (4 * k) (m + 5) (4 * k) (by ring) (by ring)
  push_cast at hf3
  have qf3 : (Nat.choose (m + 4) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK9 = PE.ev (m : ℚ) (k : ℚ) tK10 * (Nat.choose (m + 5) (4 * k) : ℚ) := by
    simp only [tK9, tK10, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf3
  have f3 : (Nat.choose (m + 4) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 = PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK11, tK12, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK7) * qf3 + (PE.ev (m : ℚ) (k : ℚ) tK10) * f2
  have hf4 := L1 (m + 3) (4 * k) (m + 4) (4 * k) (by ring) (by ring)
  push_cast at hf4
  have qf4 : (Nat.choose (m + 3) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK13 = PE.ev (m : ℚ) (k : ℚ) tK14 * (Nat.choose (m + 4) (4 * k) : ℚ) := by
    simp only [tK13, tK14, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf4
  have f4 : (Nat.choose (m + 3) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 = PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK15, tK16, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK11) * qf4 + (PE.ev (m : ℚ) (k : ℚ) tK14) * f3
  have hf5 := L1 (m + 2) (4 * k) (m + 3) (4 * k) (by ring) (by ring)
  push_cast at hf5
  have qf5 : (Nat.choose (m + 2) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK17 = PE.ev (m : ℚ) (k : ℚ) tK18 * (Nat.choose (m + 3) (4 * k) : ℚ) := by
    simp only [tK17, tK18, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf5
  have f5 : (Nat.choose (m + 2) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 = PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK19, tK20, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK15) * qf5 + (PE.ev (m : ℚ) (k : ℚ) tK18) * f4
  have hf6 := L1 (m + 1) (4 * k) (m + 2) (4 * k) (by ring) (by ring)
  push_cast at hf6
  have qf6 : (Nat.choose (m + 1) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK21 = PE.ev (m : ℚ) (k : ℚ) tK22 * (Nat.choose (m + 2) (4 * k) : ℚ) := by
    simp only [tK21, tK22, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf6
  have f6 : (Nat.choose (m + 1) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 = PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK23, tK24, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK19) * qf6 + (PE.ev (m : ℚ) (k : ℚ) tK22) * f5
  have hf7 := L1 (m) (4 * k) (m + 1) (4 * k) (by ring) (by ring)
  push_cast at hf7
  have qf7 : (Nat.choose (m) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK25 = PE.ev (m : ℚ) (k : ℚ) tK26 * (Nat.choose (m + 1) (4 * k) : ℚ) := by
    simp only [tK25, tK26, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf7
  have f7 : (Nat.choose (m) (4 * k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK27 = PE.ev (m : ℚ) (k : ℚ) tK28 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK27, tK28, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK23) * qf7 + (PE.ev (m : ℚ) (k : ℚ) tK26) * f6
  have hf8 := L2 (m + 7) (4 * k) (m + 7) (4 * k + 1) (by ring) (by ring)
  push_cast at hf8
  have qf8 : (Nat.choose (m + 7) (4 * k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK29 = PE.ev (m : ℚ) (k : ℚ) tK30 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK29, tK30, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf8
  have f8 : (Nat.choose (m + 7) (4 * k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK31 = PE.ev (m : ℚ) (k : ℚ) tK32 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK31, tK32, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf8 + (PE.ev (m : ℚ) (k : ℚ) tK30) * fb0
  have hf9 := L2 (m + 7) (4 * k + 1) (m + 7) (4 * k + 2) (by ring) (by ring)
  push_cast at hf9
  have qf9 : (Nat.choose (m + 7) (4 * k + 2) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK33 = PE.ev (m : ℚ) (k : ℚ) tK34 * (Nat.choose (m + 7) (4 * k + 1) : ℚ) := by
    simp only [tK33, tK34, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf9
  have f9 : (Nat.choose (m + 7) (4 * k + 2) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK35 = PE.ev (m : ℚ) (k : ℚ) tK36 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK35, tK36, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK31) * qf9 + (PE.ev (m : ℚ) (k : ℚ) tK34) * f8
  have hf10 := L2 (m + 7) (4 * k + 2) (m + 7) (4 * k + 3) (by ring) (by ring)
  push_cast at hf10
  have qf10 : (Nat.choose (m + 7) (4 * k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK37 = PE.ev (m : ℚ) (k : ℚ) tK38 * (Nat.choose (m + 7) (4 * k + 2) : ℚ) := by
    simp only [tK37, tK38, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf10
  have f10 : (Nat.choose (m + 7) (4 * k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK39 = PE.ev (m : ℚ) (k : ℚ) tK40 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK39, tK40, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK35) * qf10 + (PE.ev (m : ℚ) (k : ℚ) tK38) * f9
  have hf11 := L2 (m + 7) (4 * k + 3) (m + 7) (4 * (k + 1)) (by ring) (by ring)
  push_cast at hf11
  have qf11 : (Nat.choose (m + 7) (4 * (k + 1)) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK41 = PE.ev (m : ℚ) (k : ℚ) tK42 * (Nat.choose (m + 7) (4 * k + 3) : ℚ) := by
    simp only [tK41, tK42, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf11
  have f11 : (Nat.choose (m + 7) (4 * (k + 1)) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK43 = PE.ev (m : ℚ) (k : ℚ) tK44 * (Nat.choose (m + 7) (4 * k) : ℚ) := by
    simp only [tK43, tK44, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK39) * qf11 + (PE.ev (m : ℚ) (k : ℚ) tK42) * f10
  have fb1 : (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (4 * k + 3) (k) : ℚ) := mul_comm _ _
  have hf12 := L1 (4 * k + 3) (k) (4 * k + 4) (k) (by ring) (by ring)
  push_cast at hf12
  have qf12 : (Nat.choose (4 * k + 4) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK45 = PE.ev (m : ℚ) (k : ℚ) tK46 * (Nat.choose (4 * k + 3) (k) : ℚ) := by
    simp only [tK45, tK46, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf12
  have f12 : (Nat.choose (4 * k + 4) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK47 = PE.ev (m : ℚ) (k : ℚ) tK48 * (Nat.choose (4 * k + 3) (k) : ℚ) := by
    simp only [tK47, tK48, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf12 + (PE.ev (m : ℚ) (k : ℚ) tK46) * fb1
  have hf13 := L1 (4 * k + 4) (k) (4 * k + 5) (k) (by ring) (by ring)
  push_cast at hf13
  have qf13 : (Nat.choose (4 * k + 5) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK49 = PE.ev (m : ℚ) (k : ℚ) tK50 * (Nat.choose (4 * k + 4) (k) : ℚ) := by
    simp only [tK49, tK50, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf13
  have f13 : (Nat.choose (4 * k + 5) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK51 = PE.ev (m : ℚ) (k : ℚ) tK52 * (Nat.choose (4 * k + 3) (k) : ℚ) := by
    simp only [tK51, tK52, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK47) * qf13 + (PE.ev (m : ℚ) (k : ℚ) tK50) * f12
  have hf14 := L1 (4 * k + 5) (k) (4 * k + 6) (k) (by ring) (by ring)
  push_cast at hf14
  have qf14 : (Nat.choose (4 * k + 6) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK53 = PE.ev (m : ℚ) (k : ℚ) tK54 * (Nat.choose (4 * k + 5) (k) : ℚ) := by
    simp only [tK53, tK54, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf14
  have f14 : (Nat.choose (4 * k + 6) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK55 = PE.ev (m : ℚ) (k : ℚ) tK56 * (Nat.choose (4 * k + 3) (k) : ℚ) := by
    simp only [tK55, tK56, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK51) * qf14 + (PE.ev (m : ℚ) (k : ℚ) tK54) * f13
  have hf15 := L3 (4 * k + 6) (k) (4 * (k + 1) + 3) (k + 1) (by ring) (by ring)
  push_cast at hf15
  have qf15 : (Nat.choose (4 * (k + 1) + 3) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK57 = PE.ev (m : ℚ) (k : ℚ) tK58 * (Nat.choose (4 * k + 6) (k) : ℚ) := by
    simp only [tK57, tK58, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf15
  have f15 : (Nat.choose (4 * (k + 1) + 3) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK59 = PE.ev (m : ℚ) (k : ℚ) tK60 * (Nat.choose (4 * k + 3) (k) : ℚ) := by
    simp only [tK59, tK60, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK55) * qf15 + (PE.ev (m : ℚ) (k : ℚ) tK58) * f14
  have hdhF0 : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := ne1 k
  have hrhF0 : (1 : ℚ) / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) * ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF0).mp rfl
  have hphF0 : (1 : ℚ) * ((3 : ℚ) * (1 / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK61 = PE.ev (m : ℚ) (k : ℚ) tK62 := by
    simp only [tK61, tK62, PE.ev]
    push_cast
    linear_combination ((3 : ℚ)) * hrhF0
  have hdhF1 : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := ne2 k
  have hrhF1 : (1 : ℚ) / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) * ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF1).mp rfl
  have hphF1 : (1 : ℚ) * ((3 : ℚ) * (1 / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK63 = PE.ev (m : ℚ) (k : ℚ) tK64 := by
    simp only [tK63, tK64, PE.ev]
    push_cast
    linear_combination ((3 : ℚ)) * hrhF1
  have hdhF2 : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := ne3 k
  have hrhF2 : (1 : ℚ) / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) * ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF2).mp rfl
  have hphF2 : (1 : ℚ) * ((3 : ℚ) * (1 / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK65 = PE.ev (m : ℚ) (k : ℚ) tK66 := by
    simp only [tK65, tK66, PE.ev]
    push_cast
    linear_combination ((3 : ℚ)) * hrhF2
  have hdhF3 : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := ne4 k
  have hrhF3 : (1 : ℚ) / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) * ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF3).mp rfl
  have hphF3 : (1 : ℚ) * ((3 : ℚ) * (1 / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK67 = PE.ev (m : ℚ) (k : ℚ) tK68 := by
    simp only [tK67, tK68, PE.ev]
    push_cast
    linear_combination ((3 : ℚ)) * hrhF3
  have hdhF4 : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := ne5 k
  have hrhF4 : (1 : ℚ) / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) * ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF4).mp rfl
  have hphF4 : (1 : ℚ) * ((3 : ℚ) * (1 / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK69 = PE.ev (m : ℚ) (k : ℚ) tK70 := by
    simp only [tK69, tK70, PE.ev]
    push_cast
    linear_combination ((3 : ℚ)) * hrhF4
  have hdhF5 : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := ne6 k
  have hrhF5 : (1 : ℚ) / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) * ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF5).mp rfl
  have hphF5 : (1 : ℚ) * ((3 : ℚ) * (1 / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK71 = PE.ev (m : ℚ) (k : ℚ) tK72 := by
    simp only [tK71, tK72, PE.ev]
    push_cast
    linear_combination ((3 : ℚ)) * hrhF5
  have hdhF6 : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := ne7 k
  have hrhF6 : (1 : ℚ) / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) * ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF6).mp rfl
  have hphF6 : (1 : ℚ) * ((3 : ℚ) * (1 / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK73 = PE.ev (m : ℚ) (k : ℚ) tK74 := by
    simp only [tK73, tK74, PE.ev]
    push_cast
    linear_combination ((3 : ℚ)) * hrhF6
  have hdhF7 : ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) ≠ 0 := ne8 k
  have hrhF7 : (1 : ℚ) / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) * ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))) = 1 := (eq_div_iff hdhF7).mp rfl
  have hphF7 : (1 : ℚ) * ((3 : ℚ) * (1 / ((3 : ℚ) + ((4 : ℚ) * (k : ℚ))))) * PE.ev (m : ℚ) (k : ℚ) tK75 = PE.ev (m : ℚ) (k : ℚ) tK76 := by
    simp only [tK75, tK76, PE.ev]
    push_cast
    linear_combination ((3 : ℚ)) * hrhF7
  have hdhG0 : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := ne9 m k
  have hphG0 : PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen * PE.ev (m : ℚ) (k : ℚ) tDen = PE.ev (m : ℚ) (k : ℚ) tKn := (eq_div_iff hdhG0).mp rfl
  have hdhG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := ne10 m k
  have hphG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) / PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) * PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) = PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) := (eq_div_iff hdhG1).mp rfl
  have hF0u : T (m) k * PE.ev (m : ℚ) (k : ℚ) tK77 = PE.ev (m : ℚ) (k : ℚ) tK78 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    simp only [T, tK77, tK78, PE.ev]
    linear_combination ((Nat.choose (m) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK27 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF0 + (PE.ev (m : ℚ) (k : ℚ) tK62 * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f7 + (PE.ev (m : ℚ) (k : ℚ) tK62 * PE.ev (m : ℚ) (k : ℚ) tK28 * (Nat.choose (m + 7) (4 * k) : ℚ)) * fb1
  have hF0 := hF0u
  have hF1u : T (m + 1) k * PE.ev (m : ℚ) (k : ℚ) tK79 = PE.ev (m : ℚ) (k : ℚ) tK80 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    simp only [T, tK79, tK80, PE.ev]
    linear_combination ((Nat.choose (m + 1) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF1 + (PE.ev (m : ℚ) (k : ℚ) tK64 * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f6 + (PE.ev (m : ℚ) (k : ℚ) tK64 * PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (m + 7) (4 * k) : ℚ)) * fb1
  have hF1 := hF1u
  have hF2u : T (m + 2) k * PE.ev (m : ℚ) (k : ℚ) tK81 = PE.ev (m : ℚ) (k : ℚ) tK82 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    simp only [T, tK81, tK82, PE.ev]
    linear_combination ((Nat.choose (m + 2) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF2 + (PE.ev (m : ℚ) (k : ℚ) tK66 * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f5 + (PE.ev (m : ℚ) (k : ℚ) tK66 * PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (m + 7) (4 * k) : ℚ)) * fb1
  have hF2 := hF2u
  have hF3u : T (m + 3) k * PE.ev (m : ℚ) (k : ℚ) tK83 = PE.ev (m : ℚ) (k : ℚ) tK84 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    simp only [T, tK83, tK84, PE.ev]
    linear_combination ((Nat.choose (m + 3) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF3 + (PE.ev (m : ℚ) (k : ℚ) tK68 * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f4 + (PE.ev (m : ℚ) (k : ℚ) tK68 * PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + 7) (4 * k) : ℚ)) * fb1
  have hF3 := hF3u
  have hF4u : T (m + 4) k * PE.ev (m : ℚ) (k : ℚ) tK85 = PE.ev (m : ℚ) (k : ℚ) tK86 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    simp only [T, tK85, tK86, PE.ev]
    linear_combination ((Nat.choose (m + 4) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF4 + (PE.ev (m : ℚ) (k : ℚ) tK70 * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f3 + (PE.ev (m : ℚ) (k : ℚ) tK70 * PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + 7) (4 * k) : ℚ)) * fb1
  have hF4 := hF4u
  have hF5u : T (m + 5) k * PE.ev (m : ℚ) (k : ℚ) tK87 = PE.ev (m : ℚ) (k : ℚ) tK88 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    simp only [T, tK87, tK88, PE.ev]
    linear_combination ((Nat.choose (m + 5) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF5 + (PE.ev (m : ℚ) (k : ℚ) tK72 * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f2 + (PE.ev (m : ℚ) (k : ℚ) tK72 * PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + 7) (4 * k) : ℚ)) * fb1
  have hF5 := hF5u
  have hF6u : T (m + 6) k * PE.ev (m : ℚ) (k : ℚ) tK89 = PE.ev (m : ℚ) (k : ℚ) tK90 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    simp only [T, tK89, tK90, PE.ev]
    linear_combination ((Nat.choose (m + 6) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF6 + (PE.ev (m : ℚ) (k : ℚ) tK74 * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f1 + (PE.ev (m : ℚ) (k : ℚ) tK74 * PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + 7) (4 * k) : ℚ)) * fb1
  have hF6 := hF6u
  have hF7u : T (m + 7) k * PE.ev (m : ℚ) (k : ℚ) tK91 = PE.ev (m : ℚ) (k : ℚ) tK92 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    simp only [T, tK91, tK92, PE.ev]
    linear_combination ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF7 + (PE.ev (m : ℚ) (k : ℚ) tK76 * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tK76 * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 7) (4 * k) : ℚ)) * fb1
  have hF7 := hF7u
  have hG0u : G m k * PE.ev (m : ℚ) (k : ℚ) tK93 = PE.ev (m : ℚ) (k : ℚ) tK94 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    simp only [G, tK93, tK94, PE.ev]
    linear_combination ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne) * hphG0 + (PE.ev (m : ℚ) (k : ℚ) tKn * (Nat.choose (4 * k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tKn * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + 7) (4 * k) : ℚ)) * fb1
  have hG0 := hG0u
  have hG1u : G m (k + 1) * PE.ev (m : ℚ) (k : ℚ) tK95 = PE.ev (m : ℚ) (k : ℚ) tK96 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    simp only [G, tK95, tK96, PE.ev]
    push_cast
    simp only [PE.ev_shift]
    linear_combination ((Nat.choose (m + 7) (4 * (k + 1)) : ℚ) * (Nat.choose (4 * (k + 1) + 3) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK43 * PE.ev (m : ℚ) (k : ℚ) tK59) * hphG1 + (PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * (Nat.choose (4 * (k + 1) + 3) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK59) * f11 + (PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * PE.ev (m : ℚ) (k : ℚ) tK44 * (Nat.choose (m + 7) (4 * k) : ℚ)) * f15
  have e1hG1 := PE.eq_of tK95 (PE.mul tK98 tK97) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e1hG1
  have e2hG1 := PE.eq_of tK96 (PE.mul tK99 tK97) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at e2hG1
  have hghG1 : PE.ev (m : ℚ) (k : ℚ) tK97 ≠ 0 := ne11 m k
  have hG1 : G m (k + 1) * PE.ev (m : ℚ) (k : ℚ) tK98 = PE.ev (m : ℚ) (k : ℚ) tK99 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) := by
    apply mul_right_cancel₀ hghG1
    linear_combination hG1u - (G m (k + 1)) * e1hG1 + ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) * e2hG1
  have hD : PE.ev (m : ℚ) (k : ℚ) tK100 ≠ 0 := ne12 m k
  have EhF0 := PE.eq_of (PE.mul tK77 tK101) tK100 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF0
  have hchF0 : PE.ev (m : ℚ) (k : ℚ) tK102 = ((229 : ℚ) * ((1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ))) := by
    simp only [tK102, PE.ev]
    push_cast
    ring
  have EhF1 := PE.eq_of (PE.mul tK79 tK103) tK100 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF1
  have hchF1 : PE.ev (m : ℚ) (k : ℚ) tK104 = ((-1 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4310 : ℚ) + ((579 : ℚ) * (m : ℚ)))) := by
    simp only [tK104, PE.ev]
    push_cast
    ring
  have EhF2 := PE.eq_of (PE.mul tK81 tK105) tK100 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF2
  have hchF2 : PE.ev (m : ℚ) (k : ℚ) tK106 = (((3 : ℚ) + (m : ℚ)) * ((26207 : ℚ) + ((201 : ℚ) * (m : ℚ) ^ 2) + ((5581 : ℚ) * (m : ℚ)))) := by
    simp only [tK106, PE.ev]
    push_cast
    ring
  have EhF3 := PE.eq_of (PE.mul tK83 tK107) tK100 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF3
  have hchF3 : PE.ev (m : ℚ) (k : ℚ) tK108 = ((20433 : ℚ) + ((689 : ℚ) * (m : ℚ) ^ 3) + ((9097 : ℚ) * (m : ℚ) ^ 2) + ((33021 : ℚ) * (m : ℚ))) := by
    simp only [tK108, PE.ev]
    push_cast
    ring
  have EhF4 := PE.eq_of (PE.mul tK85 tK109) tK100 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF4
  have hchF4 : PE.ev (m : ℚ) (k : ℚ) tK110 = ((-15 : ℚ) * ((15632 : ℚ) + ((63 : ℚ) * (m : ℚ) ^ 3) + ((1206 : ℚ) * (m : ℚ) ^ 2) + ((7579 : ℚ) * (m : ℚ)))) := by
    simp only [tK110, PE.ev]
    push_cast
    ring
  have EhF5 := PE.eq_of (PE.mul tK87 tK111) tK100 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF5
  have hchF5 : PE.ev (m : ℚ) (k : ℚ) tK112 = ((3 : ℚ) * ((76314 : ℚ) + ((189 : ℚ) * (m : ℚ) ^ 3) + ((4239 : ℚ) * (m : ℚ) ^ 2) + ((31334 : ℚ) * (m : ℚ)))) := by
    simp only [tK112, PE.ev]
    push_cast
    ring
  have EhF6 := PE.eq_of (PE.mul tK89 tK113) tK100 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF6
  have hchF6 : PE.ev (m : ℚ) (k : ℚ) tK114 = ((-3 : ℚ) * ((38665 : ℚ) + ((63 : ℚ) * (m : ℚ) ^ 3) + ((1620 : ℚ) * (m : ℚ) ^ 2) + ((13768 : ℚ) * (m : ℚ)))) := by
    simp only [tK114, PE.ev]
    push_cast
    ring
  have EhF7 := PE.eq_of (PE.mul tK91 tK115) tK100 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhF7
  have hchF7 : PE.ev (m : ℚ) (k : ℚ) tK116 = ((3 : ℚ) * ((11 : ℚ) + (m : ℚ)) * ((25 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((29 : ℚ) + ((3 : ℚ) * (m : ℚ)))) := by
    simp only [tK116, PE.ev]
    push_cast
    ring
  have EhG0 := PE.eq_of (PE.mul tK93 tK117) tK100 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG0
  have EhG1 := PE.eq_of (PE.mul tK98 tK118) tK100 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at EhG1
  have hI := PE.zero_of (PE.add (PE.mul tK102 (PE.mul tK101 tK78)) (PE.add (PE.mul tK104 (PE.mul tK103 tK80)) (PE.add (PE.mul tK106 (PE.mul tK105 tK82)) (PE.add (PE.mul tK108 (PE.mul tK107 tK84)) (PE.add (PE.mul tK110 (PE.mul tK109 tK86)) (PE.add (PE.mul tK112 (PE.mul tK111 tK88)) (PE.add (PE.mul tK114 (PE.mul tK113 tK90)) (PE.add (PE.mul tK116 (PE.mul tK115 tK92)) (PE.add (PE.mul tK117 tK94) (PE.mul (PE.c (-1)) (PE.mul tK118 tK99))))))))))) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [PE.ev] at hI
  push_cast at hI
  apply mul_right_cancel₀ hD
  linear_combination (((229 : ℚ) * ((1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ))) * PE.ev (m : ℚ) (k : ℚ) tK101) * hF0 - (((229 : ℚ) * ((1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ))) * T (m) k) * EhF0 - (PE.ev (m : ℚ) (k : ℚ) tK101 * PE.ev (m : ℚ) (k : ℚ) tK78 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ))) * hchF0 + (((-1 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4310 : ℚ) + ((579 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK103) * hF1 - (((-1 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4310 : ℚ) + ((579 : ℚ) * (m : ℚ)))) * T (m + 1) k) * EhF1 - (PE.ev (m : ℚ) (k : ℚ) tK103 * PE.ev (m : ℚ) (k : ℚ) tK80 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ))) * hchF1 + ((((3 : ℚ) + (m : ℚ)) * ((26207 : ℚ) + ((201 : ℚ) * (m : ℚ) ^ 2) + ((5581 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK105) * hF2 - ((((3 : ℚ) + (m : ℚ)) * ((26207 : ℚ) + ((201 : ℚ) * (m : ℚ) ^ 2) + ((5581 : ℚ) * (m : ℚ)))) * T (m + 2) k) * EhF2 - (PE.ev (m : ℚ) (k : ℚ) tK105 * PE.ev (m : ℚ) (k : ℚ) tK82 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ))) * hchF2 + (((20433 : ℚ) + ((689 : ℚ) * (m : ℚ) ^ 3) + ((9097 : ℚ) * (m : ℚ) ^ 2) + ((33021 : ℚ) * (m : ℚ))) * PE.ev (m : ℚ) (k : ℚ) tK107) * hF3 - (((20433 : ℚ) + ((689 : ℚ) * (m : ℚ) ^ 3) + ((9097 : ℚ) * (m : ℚ) ^ 2) + ((33021 : ℚ) * (m : ℚ))) * T (m + 3) k) * EhF3 - (PE.ev (m : ℚ) (k : ℚ) tK107 * PE.ev (m : ℚ) (k : ℚ) tK84 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ))) * hchF3 + (((-15 : ℚ) * ((15632 : ℚ) + ((63 : ℚ) * (m : ℚ) ^ 3) + ((1206 : ℚ) * (m : ℚ) ^ 2) + ((7579 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK109) * hF4 - (((-15 : ℚ) * ((15632 : ℚ) + ((63 : ℚ) * (m : ℚ) ^ 3) + ((1206 : ℚ) * (m : ℚ) ^ 2) + ((7579 : ℚ) * (m : ℚ)))) * T (m + 4) k) * EhF4 - (PE.ev (m : ℚ) (k : ℚ) tK109 * PE.ev (m : ℚ) (k : ℚ) tK86 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ))) * hchF4 + (((3 : ℚ) * ((76314 : ℚ) + ((189 : ℚ) * (m : ℚ) ^ 3) + ((4239 : ℚ) * (m : ℚ) ^ 2) + ((31334 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK111) * hF5 - (((3 : ℚ) * ((76314 : ℚ) + ((189 : ℚ) * (m : ℚ) ^ 3) + ((4239 : ℚ) * (m : ℚ) ^ 2) + ((31334 : ℚ) * (m : ℚ)))) * T (m + 5) k) * EhF5 - (PE.ev (m : ℚ) (k : ℚ) tK111 * PE.ev (m : ℚ) (k : ℚ) tK88 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ))) * hchF5 + (((-3 : ℚ) * ((38665 : ℚ) + ((63 : ℚ) * (m : ℚ) ^ 3) + ((1620 : ℚ) * (m : ℚ) ^ 2) + ((13768 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK113) * hF6 - (((-3 : ℚ) * ((38665 : ℚ) + ((63 : ℚ) * (m : ℚ) ^ 3) + ((1620 : ℚ) * (m : ℚ) ^ 2) + ((13768 : ℚ) * (m : ℚ)))) * T (m + 6) k) * EhF6 - (PE.ev (m : ℚ) (k : ℚ) tK113 * PE.ev (m : ℚ) (k : ℚ) tK90 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ))) * hchF6 + (((3 : ℚ) * ((11 : ℚ) + (m : ℚ)) * ((25 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((29 : ℚ) + ((3 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK115) * hF7 - (((3 : ℚ) * ((11 : ℚ) + (m : ℚ)) * ((25 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((29 : ℚ) + ((3 : ℚ) * (m : ℚ)))) * T (m + 7) k) * EhF7 - (PE.ev (m : ℚ) (k : ℚ) tK115 * PE.ev (m : ℚ) (k : ℚ) tK92 * ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ))) * hchF7 + (PE.ev (m : ℚ) (k : ℚ) tK117) * hG0 - (G m k) * EhG0 - (PE.ev (m : ℚ) (k : ℚ) tK118) * hG1 + (G m (k + 1)) * EhG1 + ((Nat.choose (m + 7) (4 * k) : ℚ) * (Nat.choose (4 * k + 3) (k) : ℚ)) * hI

lemma aq (N : ℕ) : a (N) = ∑ k ∈ Finset.range (N + 1), T N k := by
  have tz : ∀ x, N < 4 * x → T N x = 0 := by
    intro x hx
    have z : Nat.choose (N) (4 * x) = 0 := Nat.choose_eq_zero_of_lt hx
    unfold T
    rw [z]
    simp
  have hsub : Finset.range (N / 4 + 1) ⊆ Finset.range (N + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_subset hsub (fun x _ hx => tz x (by rw [Finset.mem_range] at hx; omega))]
  unfold a
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [T]
  ring

lemma Tz (N k : ℕ) (h : N < k) : T N k = 0 := by
  have z : Nat.choose (N) (4 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold T
  rw [z]
  simp

lemma aqe (N M : ℕ) (h : N + 1 ≤ M) : a (N) = ∑ k ∈ Finset.range M, T N k := by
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

lemma Gtop (m : ℕ) : G m (m + 7 + 1) = 0 := by
  have z : Nat.choose (m + 7) (4 * (m + 7 + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold G
  rw [z]
  simp only [Nat.cast_zero, zero_mul, mul_zero]

lemma recQ (m : ℕ) :
    ((229 : ℚ) * ((1 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ))) * a (m) + ((-1 : ℚ) * ((2 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) * ((4310 : ℚ) + ((579 : ℚ) * (m : ℚ)))) * a (m + 1) + (((3 : ℚ) + (m : ℚ)) * ((26207 : ℚ) + ((201 : ℚ) * (m : ℚ) ^ 2) + ((5581 : ℚ) * (m : ℚ)))) * a (m + 2) + ((20433 : ℚ) + ((689 : ℚ) * (m : ℚ) ^ 3) + ((9097 : ℚ) * (m : ℚ) ^ 2) + ((33021 : ℚ) * (m : ℚ))) * a (m + 3) + ((-15 : ℚ) * ((15632 : ℚ) + ((63 : ℚ) * (m : ℚ) ^ 3) + ((1206 : ℚ) * (m : ℚ) ^ 2) + ((7579 : ℚ) * (m : ℚ)))) * a (m + 4) + ((3 : ℚ) * ((76314 : ℚ) + ((189 : ℚ) * (m : ℚ) ^ 3) + ((4239 : ℚ) * (m : ℚ) ^ 2) + ((31334 : ℚ) * (m : ℚ)))) * a (m + 5) + ((-3 : ℚ) * ((38665 : ℚ) + ((63 : ℚ) * (m : ℚ) ^ 3) + ((1620 : ℚ) * (m : ℚ) ^ 2) + ((13768 : ℚ) * (m : ℚ)))) * a (m + 6) + ((3 : ℚ) * ((11 : ℚ) + (m : ℚ)) * ((25 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((29 : ℚ) + ((3 : ℚ) * (m : ℚ)))) * a (m + 7) = 0 := by
  have h := Finset.sum_congr (rfl : Finset.range (m + 7 + 1) = Finset.range (m + 7 + 1))
    (fun k _ => pt m k)
  rw [Finset.sum_range_sub, G0, Gtop] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [aqe (m) (m + 7 + 1) (by omega), aqe (m + 1) (m + 7 + 1) (by omega), aqe (m + 2) (m + 7 + 1) (by omega), aqe (m + 3) (m + 7 + 1) (by omega), aqe (m + 4) (m + 7 + 1) (by omega), aqe (m + 5) (m + 7 + 1) (by omega), aqe (m + 6) (m + 7 + 1) (by omega), aqe (m + 7) (m + 7 + 1) (by omega)]
  linear_combination h

end R1

end OMA.P379464

open OMA.S_oeis_a379464 OMA.P379464 in
theorem OMA.solution : type_of% @OMA.S_oeis_a379464.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have e1 : m + 7 - 1 = m + 6 := by omega
  have e2 : m + 7 - 2 = m + 5 := by omega
  have e3 : m + 7 - 3 = m + 4 := by omega
  have e4 : m + 7 - 4 = m + 3 := by omega
  have e5 : m + 7 - 5 = m + 2 := by omega
  have e6 : m + 7 - 6 = m + 1 := by omega
  have e7 : m + 7 - 7 = m := by omega
  rw [e1, e2, e3, e4, e5, e6, e7]
  have r := R1.recQ m
  push_cast
  linear_combination r
