import OMAStatements.S_oeis_a045742

namespace OMA.P045742

open OMA.S_oeis_a045742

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

abbrev qA (p q : PE) : PE := PE.add p q

abbrev qM (p q : PE) : PE := PE.mul p q

abbrev qC (n : ℤ) : PE := PE.c n



/-- The summand, as a rational number. -/
def T (N k : ℕ) : ℚ :=
  ((k : ℚ) * (1 / ((1 : ℚ) + (N : ℚ)))) * (Nat.choose (N + k) (k) : ℚ) * (Nat.choose (3 * N + 3) (2 * N + k + 3) : ℚ)

def tDen : PE := qM (qC 3) (qM (qA (qC 4) (PE.x)) (qM (qA (qC 7) (qM PE.x (qC 3))) (qM (qA (qC 8) (qM PE.x (qC 3))) (qM (qA (qC 10) (qM PE.x (qC 3))) (qM (qA (qC 11) (qM PE.x (qC 3))) (qM (qA (qA (qC 1) (PE.x)) (PE.y)) (qM (qA (qA (qC 2) (PE.x)) (PE.y)) (qA (qA (qC 3) (PE.x)) (PE.y)))))))))

def tNum : PE := qM (qA (qC (-1)) (PE.y)) (qM (qA (qA (qC 9) (qM PE.x (qC 2))) (PE.y)) (qA (qA (qC (-48211968)) (qM PE.x (qA (qC (-126044104)) (qM PE.x (qA (qC (-113057580)) (qM PE.x (qA (qC (-26968802)) (qM PE.x (qA (qC 21452689) (qM PE.x (qA (qC 18090356) (qM PE.x (qA (qC 5697554) (qM PE.x (qA (qC 853750) (qM PE.x (qC 50505))))))))))))))))) (qM PE.y (qA (qA (qC (-544247736)) (qM PE.x (qA (qC (-1301136012)) (qM PE.x (qA (qC (-1291967308)) (qM PE.x (qA (qC (-691800446)) (qM PE.x (qA (qC (-215608705)) (qM PE.x (qA (qC (-38982523)) (qM PE.x (qA (qC (-3758011)) (qM PE.x (qC (-146859)))))))))))))))) (qM PE.y (qA (qA (qC (-112814680)) (qM PE.x (qA (qC (-257642596)) (qM PE.x (qA (qC (-242727329)) (qM PE.x (qA (qC (-120261481)) (qM PE.x (qA (qC (-32942618)) (qM PE.x (qA (qC (-4716513)) (qM PE.x (qC (-274923)))))))))))))) (qM PE.y (qA (qA (qC 10320302) (qM PE.x (qA (qC 9577334) (qM PE.x (qA (qC (-1020466)) (qM PE.x (qA (qC (-3431110)) (qM PE.x (qA (qC (-1158797)) (qM PE.x (qC (-118533)))))))))))) (qM PE.y (qA (qA (qC 8743514) (qM PE.x (qA (qC 11424314) (qM PE.x (qA (qC 5173591) (qM PE.x (qA (qC 942665) (qM PE.x (qC 54966))))))))) (qM PE.y (qA (qA (qC 1748222) (qM PE.x (qA (qC 1877822) (qM PE.x (qA (qC 638640) (qM PE.x (qC 68616))))))) (qM PE.y (qA (qA (qC 166526) (qM PE.x (qA (qC 130726) (qM PE.x (qC 24288))))) (qM PE.y (qA (qC 6284) (qM PE.x (qC 3036))))))))))))))))))

def tKn : PE := qM PE.y tNum

def tOne : PE := qC 1

def tK1 : PE := qA (qA (qC 3) (PE.x)) (PE.y)

def tK2 : PE := qA (qC 3) (PE.x)

def tK3 : PE := qM tK1 tOne

def tK4 : PE := qM tK2 tOne

def tK5 : PE := qA (qA (qC 2) (PE.x)) (PE.y)

def tK6 : PE := qA (qC 2) (PE.x)

def tK7 : PE := qM tK5 tK3

def tK8 : PE := qM tK6 tK4

def tK9 : PE := qA (qA (qC 1) (PE.x)) (PE.y)

def tK10 : PE := qA (qC 1) (PE.x)

def tK11 : PE := qM tK9 tK7

def tK12 : PE := qM tK10 tK8

def tK13 : PE := qA (qC 1) (PE.y)

def tK14 : PE := qA (qA (qC 4) (PE.x)) (PE.y)

def tK15 : PE := qM tK13 tOne

def tK16 : PE := qM tK14 tOne

def tK17 : PE := qM (qC 3) (qA (qC 4) (PE.x))

def tK18 : PE := qM (qC (-1)) (qA (qA (qC (-3)) (qM PE.x (qC (-1)))) (PE.y))

def tK19 : PE := qM tK17 tOne

def tK20 : PE := qM tK18 tOne

def tK21 : PE := qA (qC 11) (qM PE.x (qC 3))

def tK22 : PE := qM (qC (-1)) (qA (qA (qC (-2)) (qM PE.x (qC (-1)))) (PE.y))

def tK23 : PE := qM tK21 tK19

def tK24 : PE := qM tK22 tK20

def tK25 : PE := qA (qC 10) (qM PE.x (qC 3))

def tK26 : PE := qM (qC (-1)) (qA (qA (qC (-1)) (qM PE.x (qC (-1)))) (PE.y))

def tK27 : PE := qM tK25 tK23

def tK28 : PE := qM tK26 tK24

def tK29 : PE := qM (qC 3) (qA (qC 3) (PE.x))

def tK30 : PE := qA (qA (qC 9) (qM PE.x (qC 2))) (PE.y)

def tK31 : PE := qM tK29 tK27

def tK32 : PE := qM tK30 tK28

def tK33 : PE := qA (qC 8) (qM PE.x (qC 3))

def tK34 : PE := qA (qA (qC 8) (qM PE.x (qC 2))) (PE.y)

def tK35 : PE := qM tK33 tK31

def tK36 : PE := qM tK34 tK32

def tK37 : PE := qA (qC 7) (qM PE.x (qC 3))

def tK38 : PE := qA (qA (qC 7) (qM PE.x (qC 2))) (PE.y)

def tK39 : PE := qM tK37 tK35

def tK40 : PE := qM tK38 tK36

def tK41 : PE := qM (qC 3) (qA (qC 2) (PE.x))

def tK42 : PE := qA (qA (qC 6) (qM PE.x (qC 2))) (PE.y)

def tK43 : PE := qM tK41 tK39

def tK44 : PE := qM tK42 tK40

def tK45 : PE := qA (qC 5) (qM PE.x (qC 3))

def tK46 : PE := qA (qA (qC 5) (qM PE.x (qC 2))) (PE.y)

def tK47 : PE := qM tK45 tK43

def tK48 : PE := qM tK46 tK44

def tK49 : PE := qA (qC 4) (qM PE.x (qC 3))

def tK50 : PE := qA (qA (qC 4) (qM PE.x (qC 2))) (PE.y)

def tK51 : PE := qM tK49 tK47

def tK52 : PE := qM tK50 tK48

def tK53 : PE := qA (qC 10) (qM PE.x (qC 3))

def tK54 : PE := qA (qA (qC 9) (qM PE.x (qC 2))) (PE.y)

def tK55 : PE := qM tK53 tK23

def tK56 : PE := qM tK54 tK24

def tK57 : PE := qM (qC 3) (qA (qC 3) (PE.x))

def tK58 : PE := qA (qA (qC 8) (qM PE.x (qC 2))) (PE.y)

def tK59 : PE := qM tK57 tK55

def tK60 : PE := qM tK58 tK56

def tK61 : PE := qA (qC 8) (qM PE.x (qC 3))

def tK62 : PE := qA (qA (qC 7) (qM PE.x (qC 2))) (PE.y)

def tK63 : PE := qM tK61 tK59

def tK64 : PE := qM tK62 tK60

def tK65 : PE := qA (qC 7) (qM PE.x (qC 3))

def tK66 : PE := qA (qA (qC 6) (qM PE.x (qC 2))) (PE.y)

def tK67 : PE := qM tK65 tK63

def tK68 : PE := qM tK66 tK64

def tK69 : PE := qA (qC 11) (qM PE.x (qC 3))

def tK70 : PE := qA (qA (qC 9) (qM PE.x (qC 2))) (PE.y)

def tK71 : PE := qM tK69 tK19

def tK72 : PE := qM tK70 tK20

def tK73 : PE := qA (qC 10) (qM PE.x (qC 3))

def tK74 : PE := qA (qA (qC 8) (qM PE.x (qC 2))) (PE.y)

def tK75 : PE := qM tK73 tK71

def tK76 : PE := qM tK74 tK72

def tK77 : PE := qA (qA (qC 10) (qM PE.x (qC 2))) (PE.y)

def tK78 : PE := qM (qC (-1)) (qA (qA (qC (-3)) (qM PE.x (qC (-1)))) (PE.y))

def tK79 : PE := qM tK77 tOne

def tK80 : PE := qM tK78 tOne

def tK81 : PE := qA (qC 1) (PE.x)

def tK82 : PE := PE.y

def tK83 : PE := qA (qC 2) (PE.x)

def tK84 : PE := PE.y

def tK85 : PE := qA (qC 3) (PE.x)

def tK86 : PE := PE.y

def tK87 : PE := qA (qC 4) (PE.x)

def tK88 : PE := PE.y

def tK89 : PE := qM (tK81) (qM (tK11) (tK51))

def tK90 : PE := qM (tK82) (qM (tK12) (tK52))

def tK91 : PE := qM (qA (qC 1) (PE.x)) (qM (qA (qC 2) (PE.x)) (qA (qC 3) (PE.x)))

def tK92 : PE := qM (qC 27) (qM (qA (qC 4) (PE.x)) (qM (qA (qC 4) (qM PE.x (qC 3))) (qM (qA (qC 5) (qM PE.x (qC 3))) (qM (qA (qC 7) (qM PE.x (qC 3))) (qM (qA (qC 8) (qM PE.x (qC 3))) (qM (qA (qC 10) (qM PE.x (qC 3))) (qM (qA (qC 11) (qM PE.x (qC 3))) (qM (qA (qA (qC 1) (PE.x)) (PE.y)) (qM (qA (qA (qC 2) (PE.x)) (PE.y)) (qA (qA (qC 3) (PE.x)) (PE.y)))))))))))

def tK93 : PE := qM (qC (-1)) (qM (PE.y) (qM (qA (qA (qC (-3)) (qM PE.x (qC (-1)))) (PE.y)) (qM (qA (qA (qC (-2)) (qM PE.x (qC (-1)))) (PE.y)) (qM (qA (qA (qC (-1)) (qM PE.x (qC (-1)))) (PE.y)) (qM (qA (qA (qC 4) (qM PE.x (qC 2))) (PE.y)) (qM (qA (qA (qC 5) (qM PE.x (qC 2))) (PE.y)) (qM (qA (qA (qC 6) (qM PE.x (qC 2))) (PE.y)) (qM (qA (qA (qC 7) (qM PE.x (qC 2))) (PE.y)) (qM (qA (qA (qC 8) (qM PE.x (qC 2))) (PE.y)) (qA (qA (qC 9) (qM PE.x (qC 2))) (PE.y)))))))))))

def tK94 : PE := qM (tK83) (qM (tK7) (tK67))

def tK95 : PE := qM (tK84) (qM (tK8) (tK68))

def tK96 : PE := qM (qA (qC 2) (PE.x)) (qA (qC 3) (PE.x))

def tK97 : PE := qM (qC 9) (qM (qA (qC 4) (PE.x)) (qM (qA (qC 7) (qM PE.x (qC 3))) (qM (qA (qC 8) (qM PE.x (qC 3))) (qM (qA (qC 10) (qM PE.x (qC 3))) (qM (qA (qC 11) (qM PE.x (qC 3))) (qM (qA (qA (qC 2) (PE.x)) (PE.y)) (qA (qA (qC 3) (PE.x)) (PE.y))))))))

def tK98 : PE := qM (PE.y) (qM (qA (qA (qC (-3)) (qM PE.x (qC (-1)))) (PE.y)) (qM (qA (qA (qC (-2)) (qM PE.x (qC (-1)))) (PE.y)) (qM (qA (qA (qC 6) (qM PE.x (qC 2))) (PE.y)) (qM (qA (qA (qC 7) (qM PE.x (qC 2))) (PE.y)) (qM (qA (qA (qC 8) (qM PE.x (qC 2))) (PE.y)) (qA (qA (qC 9) (qM PE.x (qC 2))) (PE.y)))))))

def tK99 : PE := qM (tK85) (qM (tK3) (tK75))

def tK100 : PE := qM (tK86) (qM (tK4) (tK76))

def tK101 : PE := qA (qC 3) (PE.x)

def tK102 : PE := qM (qC 3) (qM (qA (qC 4) (PE.x)) (qM (qA (qC 10) (qM PE.x (qC 3))) (qM (qA (qC 11) (qM PE.x (qC 3))) (qA (qA (qC 3) (PE.x)) (PE.y)))))

def tK103 : PE := qM (qC (-1)) (qM (PE.y) (qM (qA (qA (qC (-3)) (qM PE.x (qC (-1)))) (PE.y)) (qM (qA (qA (qC 8) (qM PE.x (qC 2))) (PE.y)) (qA (qA (qC 9) (qM PE.x (qC 2))) (PE.y)))))

def tK104 : PE := qM (tK87) (qM (tOne) (tOne))

def tK105 : PE := qM (tK88) (qM (tOne) (tOne))

def tK106 : PE := qM (tDen) (qM (tOne) (tOne))

def tK107 : PE := qM (tKn) (qM (tOne) (tOne))

def tK108 : PE := qM ((PE.shift tDen)) (qM (tK15) (tK79))

def tK109 : PE := qM ((PE.shift tKn)) (qM (tK16) (tK80))

def tK110 : PE := qM (qA (qC 1) (PE.y)) (qM (qA (qA (qC 4) (PE.x)) (PE.y)) (qA (qA (qC 10) (qM PE.x (qC 2))) (PE.y)))

def tK111 : PE := qM (qC 3) (qM (qA (qC 4) (PE.x)) (qM (qA (qC 7) (qM PE.x (qC 3))) (qM (qA (qC 8) (qM PE.x (qC 3))) (qM (qA (qC 10) (qM PE.x (qC 3))) (qM (qA (qC 11) (qM PE.x (qC 3))) (qM (qA (qA (qC 2) (PE.x)) (PE.y)) (qA (qA (qC 3) (PE.x)) (PE.y))))))))

def tK112 : PE := qM (qC (-1)) (qM (PE.y) (qM (qA (qA (qC (-3)) (qM PE.x (qC (-1)))) (PE.y)) (qA (qA (qC (-684289536)) (qM PE.x (qA (qC (-1661809480)) (qM PE.x (qA (qC (-1642936164)) (qM PE.x (qA (qC (-841450558)) (qM PE.x (qA (qC (-228202465)) (qM PE.x (qA (qC (-25727213)) (qM PE.x (qA (qC 1664620) (qM PE.x (qA (qC 706891) (qM PE.x (qC 50505))))))))))))))))) (qM PE.y (qA (qA (qC (-694157880)) (qM PE.x (qA (qC (-1731797228)) (qM PE.x (qA (qC (-1756450072)) (qM PE.x (qA (qC (-938502998)) (qM PE.x (qA (qC (-284750468)) (qM PE.x (qA (qC (-48771148)) (qM PE.x (qA (qC (-4307857)) (qM PE.x (qC (-146859)))))))))))))))) (qM PE.y (qA (qA (qC (-9280616)) (qM PE.x (qA (qC (-139561844)) (qM PE.x (qA (qC (-207996461)) (qM PE.x (qA (qC (-124212661)) (qM PE.x (qA (qC (-36089213)) (qM PE.x (qA (qC (-5072112)) (qM PE.x (qC (-274923)))))))))))))) (qM PE.y (qA (qA (qC 66327038) (qM PE.x (qA (qC 76773590) (qM PE.x (qA (qC 26546058) (qM PE.x (qA (qC 1025710) (qM PE.x (qA (qC (-938933)) (qM PE.x (qC (-118533)))))))))))) (qM PE.y (qA (qA (qC 20202454) (qM PE.x (qA (qC 22880574) (qM PE.x (qA (qC 8731111) (qM PE.x (qA (qC 1285745) (qM PE.x (qC 54966))))))))) (qM PE.y (qA (qA (qC 2879342) (qM PE.x (qA (qC 2725934) (qM PE.x (qA (qC 784368) (qM PE.x (qC 68616))))))) (qM PE.y (qA (qA (qC 210514) (qM PE.x (qA (qC 151978) (qM PE.x (qC 24288))))) (qM PE.y (qA (qC 6284) (qM PE.x (qC 3036)))))))))))))))))))

def tK113 : PE := qM (qC 27) (qM (qA (qC 4) (PE.x)) (qM (qA (qC 4) (qM PE.x (qC 3))) (qM (qA (qC 5) (qM PE.x (qC 3))) (qM (qA (qC 7) (qM PE.x (qC 3))) (qM (qA (qC 8) (qM PE.x (qC 3))) (qM (qA (qC 10) (qM PE.x (qC 3))) (qM (qA (qC 11) (qM PE.x (qC 3))) (qM (qA (qA (qC 1) (PE.x)) (PE.y)) (qM (qA (qA (qC 2) (PE.x)) (PE.y)) (qA (qA (qC 3) (PE.x)) (PE.y)))))))))))

def tK114 : PE := qC 1

def tK115 : PE := qM (qC 72) (qM (qA (qC 4) (qM PE.x (qC 3))) (qM (qA (qC 5) (qM PE.x (qC 3))) (qA (qC 1571) (qM PE.x (qC 759)))))

def tK116 : PE := qM (qC 3) (qM (qA (qC 4) (qM PE.x (qC 3))) (qM (qA (qC 5) (qM PE.x (qC 3))) (qA (qA (qC 1) (PE.x)) (PE.y))))

def tK117 : PE := qM (qC (-12)) (qM (qA (qC 3) (PE.x)) (qA (qC 34250) (qM PE.x (qA (qC 29133) (qM PE.x (qC 4707))))))

def tK118 : PE := qM (qC 9) (qM (qA (qC 4) (qM PE.x (qC 3))) (qM (qA (qC 5) (qM PE.x (qC 3))) (qM (qA (qC 7) (qM PE.x (qC 3))) (qM (qA (qC 8) (qM PE.x (qC 3))) (qM (qA (qA (qC 1) (PE.x)) (PE.y)) (qA (qA (qC 2) (PE.x)) (PE.y)))))))

def tK119 : PE := qM (qC (-6)) (qM (qA (qC 4) (PE.x)) (qA (qC 1670) (qM PE.x (qA (qC 1571) (qM PE.x (qC 759))))))

def tK120 : PE := qM (qC 27) (qM (qA (qC 4) (qM PE.x (qC 3))) (qM (qA (qC 5) (qM PE.x (qC 3))) (qM (qA (qC 7) (qM PE.x (qC 3))) (qM (qA (qC 8) (qM PE.x (qC 3))) (qM (qA (qC 10) (qM PE.x (qC 3))) (qM (qA (qC 11) (qM PE.x (qC 3))) (qM (qA (qA (qC 1) (PE.x)) (PE.y)) (qM (qA (qA (qC 2) (PE.x)) (PE.y)) (qA (qA (qC 3) (PE.x)) (PE.y))))))))))

def tK121 : PE := qM (qA (qC 4) (PE.x)) (qM (qA (qC 5) (PE.x)) (qA (qC 622) (qM PE.x (qC 523))))

def tK122 : PE := qM (qC 9) (qM (qA (qC 4) (qM PE.x (qC 3))) (qA (qC 5) (qM PE.x (qC 3))))

def tK123 : PE := qM (qC 9) (qM (qA (qC 4) (qM PE.x (qC 3))) (qM (qA (qC 5) (qM PE.x (qC 3))) (qA (qA (qC 1) (PE.x)) (PE.y))))

/-- The telescoping certificate. -/
def G (m k : ℕ) : ℚ :=
  PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen
    * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ))

lemma ne1 (m : ℕ) : ((1 : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne2 (m : ℕ) : ((2 : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne3 (m : ℕ) : ((3 : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne4 (m : ℕ) : ((4 : ℚ) + (m : ℚ)) ≠ 0 := by
  positivity

lemma ne5 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := by
  simp only [qA, qM, qC, tDen, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))))))
  all_goals push_cast
  all_goals positivity

lemma ne6 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := by
  simp only [qA, qM, qC, tDen, PE.shift, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))))))
  all_goals push_cast
  all_goals positivity

lemma ne7 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK91 ≠ 0 := by
  simp only [qA, qM, qC, tK91, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (?_))
  all_goals push_cast
  all_goals positivity

lemma ne8 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK96 ≠ 0 := by
  simp only [qA, qM, qC, tK96, PE.ev]
  refine mul_ne_zero ?_ (?_)
  all_goals push_cast
  all_goals positivity

lemma ne9 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK101 ≠ 0 := by
  simp only [qA, qM, qC, tK101, PE.ev]
  push_cast
  positivity

lemma ne10 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK110 ≠ 0 := by
  simp only [qA, qM, qC, tK110, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (?_))
  all_goals push_cast
  all_goals positivity

lemma ne11 (m k : ℕ) : PE.ev (m : ℚ) (k : ℚ) tK113 ≠ 0 := by
  simp only [qA, qM, qC, tK113, PE.ev]
  refine mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ (?_))))))))))
  all_goals push_cast
  all_goals positivity

set_option maxHeartbeats 4000000 in
lemma pt (m k : ℕ) :
    ((72 : ℚ) * ((4 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((5 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((1571 : ℚ) + ((759 : ℚ) * (m : ℚ)))) * T (m) k + ((-12 : ℚ) * ((3 : ℚ) + (m : ℚ)) * ((34250 : ℚ) + ((4707 : ℚ) * (m : ℚ) ^ 2) + ((29133 : ℚ) * (m : ℚ)))) * T (m + 1) k + ((-6 : ℚ) * ((4 : ℚ) + (m : ℚ)) * ((1670 : ℚ) + ((759 : ℚ) * (m : ℚ) ^ 2) + ((1571 : ℚ) * (m : ℚ)))) * T (m + 2) k + (((4 : ℚ) + (m : ℚ)) * ((5 : ℚ) + (m : ℚ)) * ((622 : ℚ) + ((523 : ℚ) * (m : ℚ)))) * T (m + 3) k
      = G m (k + 1) - G m k := by
  have fb0 : (Nat.choose (m + k + 3) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 3) (k) : ℚ) := mul_comm _ _
  have f1 : (Nat.choose ((m + 3) + k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 3) (k) : ℚ) := by
    rw [show (m + 3) + k = m + k + 3 from by ring]
    exact fb0
  have hf2 := L1 ((m + 2) + k) (k) (m + k + 3) (k) (by ring) (by ring)
  push_cast at hf2
  have qf2 : (Nat.choose ((m + 2) + k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK1 = PE.ev (m : ℚ) (k : ℚ) tK2 * (Nat.choose (m + k + 3) (k) : ℚ) := by
    simp only [qA, qM, qC, tK1, tK2, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf2
  have f2 : (Nat.choose ((m + 2) + k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 = PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + k + 3) (k) : ℚ) := by
    simp only [qA, qM, qC, tK3, tK4, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf2 + (PE.ev (m : ℚ) (k : ℚ) tK2) * fb0
  have hf3 := L1 ((m + 1) + k) (k) ((m + 2) + k) (k) (by ring) (by ring)
  push_cast at hf3
  have qf3 : (Nat.choose ((m + 1) + k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK5 = PE.ev (m : ℚ) (k : ℚ) tK6 * (Nat.choose ((m + 2) + k) (k) : ℚ) := by
    simp only [qA, qM, qC, tK5, tK6, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf3
  have f3 : (Nat.choose ((m + 1) + k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 = PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + k + 3) (k) : ℚ) := by
    simp only [qA, qM, qC, tK7, tK8, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK3) * qf3 + (PE.ev (m : ℚ) (k : ℚ) tK6) * f2
  have hf4 := L1 (m + k) (k) ((m + 1) + k) (k) (by ring) (by ring)
  push_cast at hf4
  have qf4 : (Nat.choose (m + k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK9 = PE.ev (m : ℚ) (k : ℚ) tK10 * (Nat.choose ((m + 1) + k) (k) : ℚ) := by
    simp only [qA, qM, qC, tK9, tK10, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf4
  have f4 : (Nat.choose (m + k) (k) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 = PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + k + 3) (k) : ℚ) := by
    simp only [qA, qM, qC, tK11, tK12, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK7) * qf4 + (PE.ev (m : ℚ) (k : ℚ) tK10) * f3
  have hf5 := L3 (m + k + 3) (k) (m + (k + 1) + 3) (k + 1) (by ring) (by ring)
  push_cast at hf5
  have qf5 : (Nat.choose (m + (k + 1) + 3) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK13 = PE.ev (m : ℚ) (k : ℚ) tK14 * (Nat.choose (m + k + 3) (k) : ℚ) := by
    simp only [qA, qM, qC, tK13, tK14, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf5
  have f5 : (Nat.choose (m + (k + 1) + 3) (k + 1) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 = PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + k + 3) (k) : ℚ) := by
    simp only [qA, qM, qC, tK15, tK16, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf5 + (PE.ev (m : ℚ) (k : ℚ) tK14) * fb0
  have fb1 : (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := mul_comm _ _
  have f6 : (Nat.choose (3 * (m + 3) + 3) (2 * (m + 3) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne = PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    rw [show 3 * (m + 3) + 3 = 3 * m + 12 from by ring]
    rw [show 2 * (m + 3) + k + 3 = 2 * m + k + 9 from by ring]
    exact fb1
  have hf7 := L1 (3 * m + 11) (2 * m + k + 9) (3 * m + 12) (2 * m + k + 9) (by ring) (by ring)
  push_cast at hf7
  have qf7 : (Nat.choose (3 * m + 11) (2 * m + k + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK17 = PE.ev (m : ℚ) (k : ℚ) tK18 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK17, tK18, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf7
  have f7 : (Nat.choose (3 * m + 11) (2 * m + k + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK19 = PE.ev (m : ℚ) (k : ℚ) tK20 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK19, tK20, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf7 + (PE.ev (m : ℚ) (k : ℚ) tK18) * fb1
  have hf8 := L1 (3 * m + 10) (2 * m + k + 9) (3 * m + 11) (2 * m + k + 9) (by ring) (by ring)
  push_cast at hf8
  have qf8 : (Nat.choose (3 * m + 10) (2 * m + k + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK21 = PE.ev (m : ℚ) (k : ℚ) tK22 * (Nat.choose (3 * m + 11) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK21, tK22, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf8
  have f8 : (Nat.choose (3 * m + 10) (2 * m + k + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK23 = PE.ev (m : ℚ) (k : ℚ) tK24 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK23, tK24, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK19) * qf8 + (PE.ev (m : ℚ) (k : ℚ) tK22) * f7
  have hf9 := L1 (3 * m + 9) (2 * m + k + 9) (3 * m + 10) (2 * m + k + 9) (by ring) (by ring)
  push_cast at hf9
  have qf9 : (Nat.choose (3 * m + 9) (2 * m + k + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK25 = PE.ev (m : ℚ) (k : ℚ) tK26 * (Nat.choose (3 * m + 10) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK25, tK26, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf9
  have f9 : (Nat.choose (3 * m + 9) (2 * m + k + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK27 = PE.ev (m : ℚ) (k : ℚ) tK28 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK27, tK28, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK23) * qf9 + (PE.ev (m : ℚ) (k : ℚ) tK26) * f8
  have hf10 := L3 (3 * m + 8) (2 * m + k + 8) (3 * m + 9) (2 * m + k + 9) (by ring) (by ring)
  push_cast at hf10
  have qf10 : (Nat.choose (3 * m + 8) (2 * m + k + 8) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK29 = PE.ev (m : ℚ) (k : ℚ) tK30 * (Nat.choose (3 * m + 9) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK29, tK30, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf10
  have f10 : (Nat.choose (3 * m + 8) (2 * m + k + 8) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK31 = PE.ev (m : ℚ) (k : ℚ) tK32 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK31, tK32, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK27) * qf10 + (PE.ev (m : ℚ) (k : ℚ) tK30) * f9
  have hf11 := L3 (3 * m + 7) (2 * m + k + 7) (3 * m + 8) (2 * m + k + 8) (by ring) (by ring)
  push_cast at hf11
  have qf11 : (Nat.choose (3 * m + 7) (2 * m + k + 7) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK33 = PE.ev (m : ℚ) (k : ℚ) tK34 * (Nat.choose (3 * m + 8) (2 * m + k + 8) : ℚ) := by
    simp only [qA, qM, qC, tK33, tK34, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf11
  have f11 : (Nat.choose (3 * m + 7) (2 * m + k + 7) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK35 = PE.ev (m : ℚ) (k : ℚ) tK36 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK35, tK36, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK31) * qf11 + (PE.ev (m : ℚ) (k : ℚ) tK34) * f10
  have hf12 := L3 (3 * m + 6) (2 * m + k + 6) (3 * m + 7) (2 * m + k + 7) (by ring) (by ring)
  push_cast at hf12
  have qf12 : (Nat.choose (3 * m + 6) (2 * m + k + 6) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK37 = PE.ev (m : ℚ) (k : ℚ) tK38 * (Nat.choose (3 * m + 7) (2 * m + k + 7) : ℚ) := by
    simp only [qA, qM, qC, tK37, tK38, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf12
  have f12 : (Nat.choose (3 * m + 6) (2 * m + k + 6) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK39 = PE.ev (m : ℚ) (k : ℚ) tK40 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK39, tK40, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK35) * qf12 + (PE.ev (m : ℚ) (k : ℚ) tK38) * f11
  have hf13 := L3 (3 * m + 5) (2 * m + k + 5) (3 * m + 6) (2 * m + k + 6) (by ring) (by ring)
  push_cast at hf13
  have qf13 : (Nat.choose (3 * m + 5) (2 * m + k + 5) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK41 = PE.ev (m : ℚ) (k : ℚ) tK42 * (Nat.choose (3 * m + 6) (2 * m + k + 6) : ℚ) := by
    simp only [qA, qM, qC, tK41, tK42, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf13
  have f13 : (Nat.choose (3 * m + 5) (2 * m + k + 5) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK43 = PE.ev (m : ℚ) (k : ℚ) tK44 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK43, tK44, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK39) * qf13 + (PE.ev (m : ℚ) (k : ℚ) tK42) * f12
  have hf14 := L3 (3 * m + 4) (2 * m + k + 4) (3 * m + 5) (2 * m + k + 5) (by ring) (by ring)
  push_cast at hf14
  have qf14 : (Nat.choose (3 * m + 4) (2 * m + k + 4) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK45 = PE.ev (m : ℚ) (k : ℚ) tK46 * (Nat.choose (3 * m + 5) (2 * m + k + 5) : ℚ) := by
    simp only [qA, qM, qC, tK45, tK46, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf14
  have f14 : (Nat.choose (3 * m + 4) (2 * m + k + 4) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK47 = PE.ev (m : ℚ) (k : ℚ) tK48 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK47, tK48, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK43) * qf14 + (PE.ev (m : ℚ) (k : ℚ) tK46) * f13
  have hf15 := L3 (3 * m + 3) (2 * m + k + 3) (3 * m + 4) (2 * m + k + 4) (by ring) (by ring)
  push_cast at hf15
  have qf15 : (Nat.choose (3 * m + 3) (2 * m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK49 = PE.ev (m : ℚ) (k : ℚ) tK50 * (Nat.choose (3 * m + 4) (2 * m + k + 4) : ℚ) := by
    simp only [qA, qM, qC, tK49, tK50, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf15
  have f15 : (Nat.choose (3 * m + 3) (2 * m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK51 = PE.ev (m : ℚ) (k : ℚ) tK52 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK51, tK52, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK47) * qf15 + (PE.ev (m : ℚ) (k : ℚ) tK50) * f14
  have hf16 := L3 (3 * m + 9) (2 * m + k + 8) (3 * m + 10) (2 * m + k + 9) (by ring) (by ring)
  push_cast at hf16
  have qf16 : (Nat.choose (3 * m + 9) (2 * m + k + 8) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK53 = PE.ev (m : ℚ) (k : ℚ) tK54 * (Nat.choose (3 * m + 10) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK53, tK54, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf16
  have f16 : (Nat.choose (3 * m + 9) (2 * m + k + 8) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK55 = PE.ev (m : ℚ) (k : ℚ) tK56 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK55, tK56, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK23) * qf16 + (PE.ev (m : ℚ) (k : ℚ) tK54) * f8
  have hf17 := L3 (3 * m + 8) (2 * m + k + 7) (3 * m + 9) (2 * m + k + 8) (by ring) (by ring)
  push_cast at hf17
  have qf17 : (Nat.choose (3 * m + 8) (2 * m + k + 7) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK57 = PE.ev (m : ℚ) (k : ℚ) tK58 * (Nat.choose (3 * m + 9) (2 * m + k + 8) : ℚ) := by
    simp only [qA, qM, qC, tK57, tK58, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf17
  have f17 : (Nat.choose (3 * m + 8) (2 * m + k + 7) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK59 = PE.ev (m : ℚ) (k : ℚ) tK60 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK59, tK60, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK55) * qf17 + (PE.ev (m : ℚ) (k : ℚ) tK58) * f16
  have hf18 := L3 (3 * m + 7) (2 * m + k + 6) (3 * m + 8) (2 * m + k + 7) (by ring) (by ring)
  push_cast at hf18
  have qf18 : (Nat.choose (3 * m + 7) (2 * m + k + 6) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK61 = PE.ev (m : ℚ) (k : ℚ) tK62 * (Nat.choose (3 * m + 8) (2 * m + k + 7) : ℚ) := by
    simp only [qA, qM, qC, tK61, tK62, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf18
  have f18 : (Nat.choose (3 * m + 7) (2 * m + k + 6) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK63 = PE.ev (m : ℚ) (k : ℚ) tK64 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK63, tK64, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK59) * qf18 + (PE.ev (m : ℚ) (k : ℚ) tK62) * f17
  have hf19 := L3 (3 * (m + 1) + 3) (2 * (m + 1) + k + 3) (3 * m + 7) (2 * m + k + 6) (by ring) (by ring)
  push_cast at hf19
  have qf19 : (Nat.choose (3 * (m + 1) + 3) (2 * (m + 1) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK65 = PE.ev (m : ℚ) (k : ℚ) tK66 * (Nat.choose (3 * m + 7) (2 * m + k + 6) : ℚ) := by
    simp only [qA, qM, qC, tK65, tK66, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf19
  have f19 : (Nat.choose (3 * (m + 1) + 3) (2 * (m + 1) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK67 = PE.ev (m : ℚ) (k : ℚ) tK68 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK67, tK68, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK63) * qf19 + (PE.ev (m : ℚ) (k : ℚ) tK66) * f18
  have hf20 := L3 (3 * m + 10) (2 * m + k + 8) (3 * m + 11) (2 * m + k + 9) (by ring) (by ring)
  push_cast at hf20
  have qf20 : (Nat.choose (3 * m + 10) (2 * m + k + 8) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK69 = PE.ev (m : ℚ) (k : ℚ) tK70 * (Nat.choose (3 * m + 11) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK69, tK70, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf20
  have f20 : (Nat.choose (3 * m + 10) (2 * m + k + 8) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK71 = PE.ev (m : ℚ) (k : ℚ) tK72 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK71, tK72, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK19) * qf20 + (PE.ev (m : ℚ) (k : ℚ) tK70) * f7
  have hf21 := L3 (3 * (m + 2) + 3) (2 * (m + 2) + k + 3) (3 * m + 10) (2 * m + k + 8) (by ring) (by ring)
  push_cast at hf21
  have qf21 : (Nat.choose (3 * (m + 2) + 3) (2 * (m + 2) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK73 = PE.ev (m : ℚ) (k : ℚ) tK74 * (Nat.choose (3 * m + 10) (2 * m + k + 8) : ℚ) := by
    simp only [qA, qM, qC, tK73, tK74, PE.ev]
    push_cast
    linear_combination ((-1 : ℚ)) * hf21
  have f21 : (Nat.choose (3 * (m + 2) + 3) (2 * (m + 2) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK75 = PE.ev (m : ℚ) (k : ℚ) tK76 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK75, tK76, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tK71) * qf21 + (PE.ev (m : ℚ) (k : ℚ) tK74) * f20
  have hf22 := L2 (3 * m + 12) (2 * m + k + 9) (3 * m + 12) (2 * m + (k + 1) + 9) (by ring) (by ring)
  push_cast at hf22
  have qf22 : (Nat.choose (3 * m + 12) (2 * m + (k + 1) + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK77 = PE.ev (m : ℚ) (k : ℚ) tK78 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK77, tK78, PE.ev]
    push_cast
    linear_combination ((1 : ℚ)) * hf22
  have f22 : (Nat.choose (3 * m + 12) (2 * m + (k + 1) + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK79 = PE.ev (m : ℚ) (k : ℚ) tK80 * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) := by
    simp only [qA, qM, qC, tK79, tK80, PE.ev]
    linear_combination (PE.ev (m : ℚ) (k : ℚ) tOne) * qf22 + (PE.ev (m : ℚ) (k : ℚ) tK78) * fb1
  have hdhF0 : ((1 : ℚ) + (m : ℚ)) ≠ 0 := ne1 m
  have hrhF0 : (1 : ℚ) / ((1 : ℚ) + (m : ℚ)) * ((1 : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF0).mp rfl
  have hphF0 : (1 : ℚ) * ((k : ℚ) * (1 / ((1 : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK81 = PE.ev (m : ℚ) (k : ℚ) tK82 := by
    simp only [qA, qM, qC, tK81, tK82, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF0
  have hdhF1 : ((2 : ℚ) + (m : ℚ)) ≠ 0 := ne2 m
  have hrhF1 : (1 : ℚ) / ((2 : ℚ) + (m : ℚ)) * ((2 : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF1).mp rfl
  have hphF1 : (1 : ℚ) * ((k : ℚ) * (1 / ((2 : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK83 = PE.ev (m : ℚ) (k : ℚ) tK84 := by
    simp only [qA, qM, qC, tK83, tK84, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF1
  have hdhF2 : ((3 : ℚ) + (m : ℚ)) ≠ 0 := ne3 m
  have hrhF2 : (1 : ℚ) / ((3 : ℚ) + (m : ℚ)) * ((3 : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF2).mp rfl
  have hphF2 : (1 : ℚ) * ((k : ℚ) * (1 / ((3 : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK85 = PE.ev (m : ℚ) (k : ℚ) tK86 := by
    simp only [qA, qM, qC, tK85, tK86, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF2
  have hdhF3 : ((4 : ℚ) + (m : ℚ)) ≠ 0 := ne4 m
  have hrhF3 : (1 : ℚ) / ((4 : ℚ) + (m : ℚ)) * ((4 : ℚ) + (m : ℚ)) = 1 := (eq_div_iff hdhF3).mp rfl
  have hphF3 : (1 : ℚ) * ((k : ℚ) * (1 / ((4 : ℚ) + (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK87 = PE.ev (m : ℚ) (k : ℚ) tK88 := by
    simp only [qA, qM, qC, tK87, tK88, PE.ev]
    push_cast
    linear_combination ((k : ℚ)) * hrhF3
  have hdhG0 : PE.ev (m : ℚ) (k : ℚ) tDen ≠ 0 := ne5 m k
  have hphG0 : PE.ev (m : ℚ) (k : ℚ) tKn / PE.ev (m : ℚ) (k : ℚ) tDen * PE.ev (m : ℚ) (k : ℚ) tDen = PE.ev (m : ℚ) (k : ℚ) tKn := (eq_div_iff hdhG0).mp rfl
  have hdhG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) ≠ 0 := ne6 m k
  have hphG1 : PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) / PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) * PE.ev (m : ℚ) (k : ℚ) (PE.shift tDen) = PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) := (eq_div_iff hdhG1).mp rfl
  have hF0u : T (m) k * PE.ev (m : ℚ) (k : ℚ) tK89 = PE.ev (m : ℚ) (k : ℚ) tK90 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) := by
    simp only [qA, qM, qC, T, tK89, tK90, PE.ev]
    push_cast
    linear_combination ((Nat.choose (m + k) (k) : ℚ) * (Nat.choose (3 * m + 3) (2 * m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK11 * PE.ev (m : ℚ) (k : ℚ) tK51) * hphF0 + (PE.ev (m : ℚ) (k : ℚ) tK82 * (Nat.choose (3 * m + 3) (2 * m + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK51) * f4 + (PE.ev (m : ℚ) (k : ℚ) tK82 * PE.ev (m : ℚ) (k : ℚ) tK12 * (Nat.choose (m + k + 3) (k) : ℚ)) * f15
  have e1hF0 := PE.eq_of tK89 (PE.mul tK92 tK91) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at e1hF0
  have e2hF0 := PE.eq_of tK90 (PE.mul tK93 tK91) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at e2hF0
  have hghF0 : PE.ev (m : ℚ) (k : ℚ) tK91 ≠ 0 := ne7 m k
  have hF0 : T (m) k * PE.ev (m : ℚ) (k : ℚ) tK92 = PE.ev (m : ℚ) (k : ℚ) tK93 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) := by
    apply mul_right_cancel₀ hghF0
    linear_combination hF0u - (T (m) k) * e1hF0 + ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) * e2hF0
  have hF1u : T (m + 1) k * PE.ev (m : ℚ) (k : ℚ) tK94 = PE.ev (m : ℚ) (k : ℚ) tK95 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) := by
    simp only [qA, qM, qC, T, tK94, tK95, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 1) + k) (k) : ℚ) * (Nat.choose (3 * (m + 1) + 3) (2 * (m + 1) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK7 * PE.ev (m : ℚ) (k : ℚ) tK67) * hphF1 + (PE.ev (m : ℚ) (k : ℚ) tK84 * (Nat.choose (3 * (m + 1) + 3) (2 * (m + 1) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK67) * f3 + (PE.ev (m : ℚ) (k : ℚ) tK84 * PE.ev (m : ℚ) (k : ℚ) tK8 * (Nat.choose (m + k + 3) (k) : ℚ)) * f19
  have e1hF1 := PE.eq_of tK94 (PE.mul tK97 tK96) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at e1hF1
  have e2hF1 := PE.eq_of tK95 (PE.mul tK98 tK96) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at e2hF1
  have hghF1 : PE.ev (m : ℚ) (k : ℚ) tK96 ≠ 0 := ne8 m k
  have hF1 : T (m + 1) k * PE.ev (m : ℚ) (k : ℚ) tK97 = PE.ev (m : ℚ) (k : ℚ) tK98 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) := by
    apply mul_right_cancel₀ hghF1
    linear_combination hF1u - (T (m + 1) k) * e1hF1 + ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) * e2hF1
  have hF2u : T (m + 2) k * PE.ev (m : ℚ) (k : ℚ) tK99 = PE.ev (m : ℚ) (k : ℚ) tK100 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) := by
    simp only [qA, qM, qC, T, tK99, tK100, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 2) + k) (k) : ℚ) * (Nat.choose (3 * (m + 2) + 3) (2 * (m + 2) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK3 * PE.ev (m : ℚ) (k : ℚ) tK75) * hphF2 + (PE.ev (m : ℚ) (k : ℚ) tK86 * (Nat.choose (3 * (m + 2) + 3) (2 * (m + 2) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK75) * f2 + (PE.ev (m : ℚ) (k : ℚ) tK86 * PE.ev (m : ℚ) (k : ℚ) tK4 * (Nat.choose (m + k + 3) (k) : ℚ)) * f21
  have e1hF2 := PE.eq_of tK99 (PE.mul tK102 tK101) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at e1hF2
  have e2hF2 := PE.eq_of tK100 (PE.mul tK103 tK101) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at e2hF2
  have hghF2 : PE.ev (m : ℚ) (k : ℚ) tK101 ≠ 0 := ne9 m k
  have hF2 : T (m + 2) k * PE.ev (m : ℚ) (k : ℚ) tK102 = PE.ev (m : ℚ) (k : ℚ) tK103 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) := by
    apply mul_right_cancel₀ hghF2
    linear_combination hF2u - (T (m + 2) k) * e1hF2 + ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) * e2hF2
  have hF3u : T (m + 3) k * PE.ev (m : ℚ) (k : ℚ) tK104 = PE.ev (m : ℚ) (k : ℚ) tK105 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) := by
    simp only [qA, qM, qC, T, tK104, tK105, PE.ev]
    push_cast
    linear_combination ((Nat.choose ((m + 3) + k) (k) : ℚ) * (Nat.choose (3 * (m + 3) + 3) (2 * (m + 3) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne) * hphF3 + (PE.ev (m : ℚ) (k : ℚ) tK88 * (Nat.choose (3 * (m + 3) + 3) (2 * (m + 3) + k + 3) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * f1 + (PE.ev (m : ℚ) (k : ℚ) tK88 * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 3) (k) : ℚ)) * f6
  have hF3 := hF3u
  have hG0u : G m k * PE.ev (m : ℚ) (k : ℚ) tK106 = PE.ev (m : ℚ) (k : ℚ) tK107 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) := by
    simp only [qA, qM, qC, G, tK106, tK107, PE.ev]
    linear_combination ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne * PE.ev (m : ℚ) (k : ℚ) tOne) * hphG0 + (PE.ev (m : ℚ) (k : ℚ) tKn * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tOne) * fb0 + (PE.ev (m : ℚ) (k : ℚ) tKn * PE.ev (m : ℚ) (k : ℚ) tOne * (Nat.choose (m + k + 3) (k) : ℚ)) * fb1
  have hG0 := hG0u
  have hG1u : G m (k + 1) * PE.ev (m : ℚ) (k : ℚ) tK108 = PE.ev (m : ℚ) (k : ℚ) tK109 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) := by
    simp only [qA, qM, qC, G, tK108, tK109, PE.ev]
    push_cast
    simp only [PE.ev_shift]
    linear_combination ((Nat.choose (m + (k + 1) + 3) (k + 1) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + (k + 1) + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK15 * PE.ev (m : ℚ) (k : ℚ) tK79) * hphG1 + (PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * (Nat.choose (3 * m + 12) (2 * m + (k + 1) + 9) : ℚ) * PE.ev (m : ℚ) (k : ℚ) tK79) * f5 + (PE.ev (m : ℚ) (k : ℚ) (PE.shift tKn) * PE.ev (m : ℚ) (k : ℚ) tK16 * (Nat.choose (m + k + 3) (k) : ℚ)) * f22
  have e1hG1 := PE.eq_of tK108 (PE.mul tK111 tK110) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at e1hG1
  have e2hG1 := PE.eq_of tK109 (PE.mul tK112 tK110) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at e2hG1
  have hghG1 : PE.ev (m : ℚ) (k : ℚ) tK110 ≠ 0 := ne10 m k
  have hG1 : G m (k + 1) * PE.ev (m : ℚ) (k : ℚ) tK111 = PE.ev (m : ℚ) (k : ℚ) tK112 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) := by
    apply mul_right_cancel₀ hghG1
    linear_combination hG1u - (G m (k + 1)) * e1hG1 + ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) * e2hG1
  have hD : PE.ev (m : ℚ) (k : ℚ) tK113 ≠ 0 := ne11 m k
  have EhF0 := PE.eq_of (PE.mul tK92 tK114) tK113 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at EhF0
  have hchF0 : PE.ev (m : ℚ) (k : ℚ) tK115 = ((72 : ℚ) * ((4 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((5 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((1571 : ℚ) + ((759 : ℚ) * (m : ℚ)))) := by
    simp only [qA, qM, qC, tK115, PE.ev]
    push_cast
    ring
  have EhF1 := PE.eq_of (PE.mul tK97 tK116) tK113 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at EhF1
  have hchF1 : PE.ev (m : ℚ) (k : ℚ) tK117 = ((-12 : ℚ) * ((3 : ℚ) + (m : ℚ)) * ((34250 : ℚ) + ((4707 : ℚ) * (m : ℚ) ^ 2) + ((29133 : ℚ) * (m : ℚ)))) := by
    simp only [qA, qM, qC, tK117, PE.ev]
    push_cast
    ring
  have EhF2 := PE.eq_of (PE.mul tK102 tK118) tK113 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at EhF2
  have hchF2 : PE.ev (m : ℚ) (k : ℚ) tK119 = ((-6 : ℚ) * ((4 : ℚ) + (m : ℚ)) * ((1670 : ℚ) + ((759 : ℚ) * (m : ℚ) ^ 2) + ((1571 : ℚ) * (m : ℚ)))) := by
    simp only [qA, qM, qC, tK119, PE.ev]
    push_cast
    ring
  have EhF3 := PE.eq_of (PE.mul tK104 tK120) tK113 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at EhF3
  have hchF3 : PE.ev (m : ℚ) (k : ℚ) tK121 = (((4 : ℚ) + (m : ℚ)) * ((5 : ℚ) + (m : ℚ)) * ((622 : ℚ) + ((523 : ℚ) * (m : ℚ)))) := by
    simp only [qA, qM, qC, tK121, PE.ev]
    push_cast
    ring
  have EhG0 := PE.eq_of (PE.mul tK106 tK122) tK113 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at EhG0
  have EhG1 := PE.eq_of (PE.mul tK111 tK123) tK113 (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at EhG1
  have hI := PE.zero_of (PE.add (PE.mul tK115 (PE.mul tK114 tK93)) (PE.add (PE.mul tK117 (PE.mul tK116 tK98)) (PE.add (PE.mul tK119 (PE.mul tK118 tK103)) (PE.add (PE.mul tK121 (PE.mul tK120 tK105)) (PE.add (PE.mul tK122 tK107) (PE.mul (PE.c (-1)) (PE.mul tK123 tK112))))))) (by decide +kernel) (m : ℚ) (k : ℚ)
  simp only [qA, qM, qC, PE.ev] at hI
  push_cast at hI
  apply mul_right_cancel₀ hD
  linear_combination (((72 : ℚ) * ((4 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((5 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((1571 : ℚ) + ((759 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK114) * hF0 - (((72 : ℚ) * ((4 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((5 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((1571 : ℚ) + ((759 : ℚ) * (m : ℚ)))) * T (m) k) * EhF0 - (PE.ev (m : ℚ) (k : ℚ) tK114 * PE.ev (m : ℚ) (k : ℚ) tK93 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ))) * hchF0 + (((-12 : ℚ) * ((3 : ℚ) + (m : ℚ)) * ((34250 : ℚ) + ((4707 : ℚ) * (m : ℚ) ^ 2) + ((29133 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK116) * hF1 - (((-12 : ℚ) * ((3 : ℚ) + (m : ℚ)) * ((34250 : ℚ) + ((4707 : ℚ) * (m : ℚ) ^ 2) + ((29133 : ℚ) * (m : ℚ)))) * T (m + 1) k) * EhF1 - (PE.ev (m : ℚ) (k : ℚ) tK116 * PE.ev (m : ℚ) (k : ℚ) tK98 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ))) * hchF1 + (((-6 : ℚ) * ((4 : ℚ) + (m : ℚ)) * ((1670 : ℚ) + ((759 : ℚ) * (m : ℚ) ^ 2) + ((1571 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK118) * hF2 - (((-6 : ℚ) * ((4 : ℚ) + (m : ℚ)) * ((1670 : ℚ) + ((759 : ℚ) * (m : ℚ) ^ 2) + ((1571 : ℚ) * (m : ℚ)))) * T (m + 2) k) * EhF2 - (PE.ev (m : ℚ) (k : ℚ) tK118 * PE.ev (m : ℚ) (k : ℚ) tK103 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ))) * hchF2 + ((((4 : ℚ) + (m : ℚ)) * ((5 : ℚ) + (m : ℚ)) * ((622 : ℚ) + ((523 : ℚ) * (m : ℚ)))) * PE.ev (m : ℚ) (k : ℚ) tK120) * hF3 - ((((4 : ℚ) + (m : ℚ)) * ((5 : ℚ) + (m : ℚ)) * ((622 : ℚ) + ((523 : ℚ) * (m : ℚ)))) * T (m + 3) k) * EhF3 - (PE.ev (m : ℚ) (k : ℚ) tK120 * PE.ev (m : ℚ) (k : ℚ) tK105 * ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ))) * hchF3 + (PE.ev (m : ℚ) (k : ℚ) tK122) * hG0 - (G m k) * EhG0 - (PE.ev (m : ℚ) (k : ℚ) tK123) * hG1 + (G m (k + 1)) * EhG1 + ((Nat.choose (m + k + 3) (k) : ℚ) * (Nat.choose (3 * m + 12) (2 * m + k + 9) : ℚ)) * hI

lemma aq (N : ℕ) : a (N + 2) = ∑ k ∈ Finset.range (N + 1), T N k := by
  unfold a
  rw [Finset.sum_div, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)]
  have t0 : T N 0 = 0 := by
    unfold T
    simp
  rw [t0]
  simp only [zero_add, show N + 2 - 1 = N + 1 from by omega]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_Ico] at hk
  have s : (3 * (N + 2) - 3).choose (N + 2 - 2 - k) = (3 * N + 3).choose (2 * N + k + 3) := by
    rw [show 3 * (N + 2) - 3 = 3 * N + 3 from by omega,
      show N + 2 - 2 - k = 3 * N + 3 - (2 * N + k + 3) from by omega]
    exact Nat.choose_symm (by omega)
  rw [T, s, show N + 2 + k - 2 = N + k from by omega]
  push_cast
  ring

lemma Tz (N k : ℕ) (h : N < k) : T N k = 0 := by
  have z : Nat.choose (3 * N + 3) (2 * N + k + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold T
  rw [z]
  simp

lemma aqe (N M : ℕ) (h : N + 1 ≤ M) : a (N + 2) = ∑ k ∈ Finset.range M, T N k := by
  rw [aq]
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    exact Tz N x (by omega)

lemma G0 (m : ℕ) : G m 0 = 0 := by
  simp [qA, qM, qC, G, tKn, PE.ev]

lemma Gtop (m : ℕ) : G m (m + 3 + 1) = 0 := by
  have z : Nat.choose (3 * m + 12) (2 * m + (m + 3 + 1) + 9) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  unfold G
  rw [z]
  simp

lemma recQ (m : ℕ) :
    ((72 : ℚ) * ((4 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((5 : ℚ) + ((3 : ℚ) * (m : ℚ))) * ((1571 : ℚ) + ((759 : ℚ) * (m : ℚ)))) * a (m + 2) + ((-12 : ℚ) * ((3 : ℚ) + (m : ℚ)) * ((34250 : ℚ) + ((4707 : ℚ) * (m : ℚ) ^ 2) + ((29133 : ℚ) * (m : ℚ)))) * a (m + 1 + 2) + ((-6 : ℚ) * ((4 : ℚ) + (m : ℚ)) * ((1670 : ℚ) + ((759 : ℚ) * (m : ℚ) ^ 2) + ((1571 : ℚ) * (m : ℚ)))) * a (m + 2 + 2) + (((4 : ℚ) + (m : ℚ)) * ((5 : ℚ) + (m : ℚ)) * ((622 : ℚ) + ((523 : ℚ) * (m : ℚ)))) * a (m + 3 + 2) = 0 := by
  have h := Finset.sum_congr (rfl : Finset.range (m + 3 + 1) = Finset.range (m + 3 + 1))
    (fun k _ => pt m k)
  rw [Finset.sum_range_sub, G0, Gtop] at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [aqe (m) (m + 3 + 1) (by omega), aqe (m + 1) (m + 3 + 1) (by omega), aqe (m + 2) (m + 3 + 1) (by omega), aqe (m + 3) (m + 3 + 1) (by omega)]
  linear_combination h

end R1

end OMA.P045742

open OMA.S_oeis_a045742 OMA.P045742 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045742.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have e1 : m + 5 - 1 = m + 2 + 2 := by omega
  have e2 : m + 5 - 2 = m + 1 + 2 := by omega
  have e3 : m + 5 - 3 = m + 2 := by omega
  rw [e1, e2, e3]
  have r := R1.recQ m
  push_cast
  linear_combination r
