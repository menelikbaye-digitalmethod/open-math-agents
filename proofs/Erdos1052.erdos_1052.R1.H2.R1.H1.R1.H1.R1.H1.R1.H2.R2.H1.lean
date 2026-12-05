import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2

/-! Reconstruct the six excluded simple primes of the normalized seed-five
balance. The window-search soundness and its finite certificate are adapted
from aroth01, lefttosolve2/open-math-agents PR 46524. The reconstruction
from the arbitrary normalized support Q is specific to the present step. -/

namespace OMA.P_Erdos1052_z3_e7_even

theorem dvd17 {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

end OMA.P_Erdos1052_z3_e7_even

namespace OMA.P_Erdos1052_z3_e7_even_c1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.P_Erdos1052_z3_e7_even (dvd17 dvd257)

-- Section 1. The checks, as functions that the kernel evaluates. They are written with the kernel's own
-- arithmetic on numerals (`Nat.mul`, `Nat.beq`, ...) and avoid `Nat.log2`.

/-- The product of the odd primes up to 47. -/
def PRIM : ℕ := 307444891294245705

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

/-- A certificate that `v` is not prime: a prime factor up to 47 (for `v > 47`), or the failure of Fermat's test
to the base 3. -/
def comp (fu v : ℕ) : Bool :=
  or (and (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v PRIM) 1)))
    (and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1)))

/-- Membership in a list of numbers. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

/-- From the power of two `pw` that brings `w` into `(N, 2 * N]`, the one for `cw = c * w`, where `pc` is the power
of two with `pc ≤ c < 2 * pc`. -/
def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

/-- The candidates `2 ^ i * (w * d) - 1` of the window `(N, 2 * N)`, for the products `d` of the first components
of a sublist; `pw` is the power of two for `w`. -/
def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc =>
    cond (and (Nat.blt N (Nat.mul pw w)) (Nat.blt (Nat.mul pw w) (Nat.mul 2 N))) (Nat.sub (Nat.mul pw w) 1 :: acc) acc
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc)

/-- The same for `w`, `3 * w`, `3 ^ 2 * w`, ... as long as the ledger allows the power of `3`. -/
def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 8)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := Nat.beq v 3

/-- A candidate that needs no attention: certainly not prime, known not to be a simple prime, or one of the listed
members. -/
def dead (fu : ℕ) (F : List ℕ) (v : ℕ) : Bool := or (comp fu v) (or (isBad v) (memB v F))

/-- The first member of the list that is not dead, with the members after it. -/
def firstLive (fu : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (dead fu F v) (firstLive fu F r) (some (v, r))

/-- The open members that do not divide `y1`. -/
def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

/-- The primes known to divide no `p + 1`. -/
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 5)

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 8)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 2187) Pi) (Nat.mul 2188 S)

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (8)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 8)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 7 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 64) 1) 2188) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 64)) 2187) Pi)
        (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S)))) (Nat.sub N 3)))

/-- The next window starts at `2 * N - 1`. -/
def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
/-- The power of two of the next window. -/
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
/-- The number of steps of the Fermat test in the next window. -/
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

/-- Equality of lists of numbers. -/
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

/-- Equality of lists of pairs of numbers. -/
def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

/-- Is the state at the start of a window one of the listed states (proved by another evaluation)? -/
def isHole : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqL h.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2 OQ)))))))
      (isHole t Pi N S PN fu F OQ)

/-- The search with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S) (or (lowOkA OQ S Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (search holes f (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (search holes f N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (search holes f N PN fu F OQ S Pi r)))

-- Section 2. The same functions in the usual notation (all by unfolding).

theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl
theorem powMod_succ (v f b e : ℕ) :
    powMod v (f + 1) b e = (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl
theorem comp_eq (fu v : ℕ) : comp fu v =
    ((Nat.blt 47 v && !(Nat.beq (Nat.gcd v PRIM) 1)) || (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1))) := rfl
theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
theorem gen_nil (N w pw : ℕ) (acc : List ℕ) : gen N [] w pw acc =
    cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N)) ((pw * w - 1) :: acc) acc := rfl
theorem gen_cons (N : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) : gen N (e :: t) w pw acc =
    cond (Nat.ble (e.1 * w) N) (gen N t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc) := rfl
theorem genZ_zero (N : ℕ) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) : genZ N OQ S 0 w pw acc = acc := rfl
theorem genZ_succ (N : ℕ) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) : genZ N OQ S (k + 1) w pw acc =
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 8) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 2187 * Pi) (2188 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 8) 0) r (ledgerGo S k (r + 1)) := rfl
theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl
theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

-- Section 3. The setting.

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc5 : ∀ p ∈ P, ¬ 5 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- What the numbers of a state say about the list `X` of known simple primes. -/
structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

/-- The state at the start of a window: every simple prime below `N` is in `X`, and the members of `X` that are
at least `N` are listed in `F`. -/
structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

/-- The state inside a window: every simple prime below `2 * N - 1` is in `X` or among the candidates `l` still
to be decided. -/
structure Win (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N

-- Section 4. Elementary lemmas.

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero, powMod_zero]
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powMod_succ, powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prim_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p PRIM = 1 := by
  have hP : PRIM = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  refine ⟨?_, ?_⟩
  · by_cases h47 : 47 < p
    · right
      rw [prim_coprime hp h47]
      rfl
    · left
      rw [blt_false]
      omega
  · by_cases h3 : 3 < p
    · right
      have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      have h1 : 3 ^ (p - 1) % p = 1 := by
        have h2 : 3 ^ (p - 1) % p = 1 % p := h
        rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
        exact h2
      rw [powMod_eq p fu 3 (p - 1) hfu, h1]
      rfl
    · left
      rw [blt_false]
      omega

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem firstLive_none (fu : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu F l = none → ∀ v ∈ l, dead fu F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false] at h
      exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu F r h v hv

theorem firstLive_some (fu : ℕ) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, dead fu F v = true) ∧ dead fu F y = false
  | [], y, r, h => by
    have h0 : firstLive fu F [] = none := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 8) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 8) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd
        exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]
    simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 5 := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd
  rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) :
    3 ^ 8 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 8 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 8) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 8 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 7 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. The candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt
      omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5
      exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N t w pw acc
  | [], w, pw, acc, v, h => by
    rw [gen_nil]
    cases (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact List.mem_cons_of_mem _ h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]
      exact acc_sub_gen N t w pw acc v h
    · rw [cond_true]
      exact acc_sub_gen N t _ _ _ v (acc_sub_gen N t w pw acc v h)

theorem gen_bounds (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ gen N t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by
    rw [gen_nil] at h
    cases hb : (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
      rcases List.mem_cons.mp h with rfl | h
      · right
        omega
      · exact Or.inl h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h
      exact gen_bounds N t w pw acc v h
    · rw [hb, cond_true] at h
      rcases gen_bounds N t _ _ _ v h with h | h
      · exact gen_bounds N t w pw acc v h
      · exact Or.inr h

theorem mem_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → T - 1 ∈ gen N t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2 => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]
      rw [ha] at h1 h2
      rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]
      exact ⟨hNT, hT2⟩
    rw [gen_nil, hEq, hg, cond_true]
    exact List.mem_cons_self
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2 => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT
          omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]
        exact hle
      · rw [hT]
        ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2
      cases hg : Nat.ble (e.1 * w) N
      · rw [cond_false]
        exact ih
      · rw [cond_true]
        exact acc_sub_gen N t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 8 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → T - 1 ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2 => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT
        omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT
        omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2
      · rw [mul_comm]
        exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2
      · rw [e]
        exact hle
      · rw [e]
        exact hled
      · rw [e]
        exact hT

/-- A simple prime of the window `[N, 2 * N - 1)` outside `X` is one of the candidates. -/
theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ genZ N OQ S 8 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc5 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 8 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN'
  rwa [Nat.add_sub_cancel] at hmem

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false := by
  unfold isBad
  simp only [Bool.or_eq_false_iff, beq_false_iff]
  exact fun e => C.hz (e ▸ hp)

/-- A simple prime of the window that the scan skips is one of the listed members. -/
theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {N fu : ℕ} {F : List ℕ} (hfu : 2 * N ≤ 256 ^ fu)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu F p = true) : p ∈ F := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hd | hd | hd
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd
    exact absurd hd (by simp)
  · rw [bad_false C hp] at hd
    exact absurd hd (by simp)
  · exact (memB_iff p F).mp hd

-- Section 6. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 2188 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 2187 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkA OQ S Pi N = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [lowOkA_eq, b.hS, b.hPi, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc5 q hqP (e ▸ (hg q).1)⟩,
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    refine (Finset.card_le_card_of_injOn g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 8 ∣
      3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      ledgerLeftA (succProd X) := ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 7. The search is sound.

theorem win_cl {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1
    omega

/-- The start of a window: the candidates are those of `genZ`. -/
theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu F OQ S Pi) :
    Win P X N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 8 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N OQ S _ _ _ _ v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1, hbnd⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i.base i.cl hp hpN hp2 hpX)
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right
      omega

/-- When no candidate of the window is left, the next window starts. -/
theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (hall : ∀ v ∈ l, dead fu F v = true) :
    Inv P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, ?_, ?_, ?_, ?_⟩,
    fun p hp hpN => ?_, fun x hx hxN => ?_⟩
  · rw [advP_eq]
    cases Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ⟨kp, hkp⟩
    · rw [cond_true]
      exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ble_false.mp hb
    · rw [cond_true]
      omega
  · rw [advFu_eq]
    cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact b.fX p (live_of_mem C hf hp (by omega) (hall p h))
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

/-- The candidate `y` is a simple prime: it joins the members. -/
theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hy : dead fu F y = false) (hyP : y ∈ P) :
    Win P (y :: X) N PN fu F (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  have hyp := (C.hP y hyP).1
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]
          exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]
          have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]
      exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]
        exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]
        exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h))))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]
                  exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by
                    rw [Finset.mem_singleton.mp hq]
                    exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

/-- The candidate `y` is not a simple prime: it is dropped. -/
theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hyP : y ∉ P) : Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h)))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp hyP
      · exact Or.inr h

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 1 ≤ N →
      Win P X N PN fu F OQ S Pi l → search holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact up_kill C w.base h
    · exact low_kill C w.base (win_cl hN w) h
    · split at h
      · rename_i hnone
        have hi := adv_inv C hN w (firstLive_none fu F l hnone)
        have hN' : 1 ≤ advN N := by
          rw [advN_eq]
          omega
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact hh _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ h) X hi
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C hN' hi) h
      · rename_i y r hsome
        obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F l y r hsome
        subst hl
        rw [Bool.and_eq_true] at h
        by_cases hyP : y ∈ P
        · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN (incl_win C w hpre hy hyP) h.1
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN (excl_win C w hpre hyP) h.2

/-- One evaluation of the search, started at the beginning of a window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 1 ≤ N)
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) = true) :
    ∀ X, Inv P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C hN i) h

/-- The open members of a list with their powers of two, for the root of the search. -/
def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

/-- The root: the state made from a list of simple primes that contains all those below `N`. -/
theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, fun c hc => ⟨(c, 2 ^ Nat.log2 c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, Nat.log2_self_le hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, Nat.log2 c, rfl, Nat.log2_self_le hc0, ?_⟩
    have h1 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega

-- Section 8. The pieces of the search (written by a script; each `c` step is one kernel evaluation).

def x0 : List ℕ := [5, 23, 137, 547]
def x9 : List ℕ := [31, 17, 13, 11, 7] ++ x0
def q9 : List (ℕ × ℕ) := [(31, 16), (17, 16), (13, 8), (11, 8)]
def x138 : List ℕ := [67, 43, 61, 47] ++ x9
def q138 : List (ℕ × ℕ) := [(67, 64), (43, 32), (61, 32), (47, 32), (13, 8)]
def x4144 : List ℕ := [103, 43, 61, 47] ++ x9
def q4144 : List (ℕ × ℕ) := [(103, 64), (43, 32), (61, 32), (47, 32), (17, 16)]
def x7029 : List ℕ := [131071, 31231, 8191, 751, 271] ++ x4144
def q7029 : List (ℕ × ℕ) := [(131071, 65536), (31231, 16384), (8191, 4096), (751, 512), (271, 256), (103,
    64), (43, 32)]
def x11970 : List ℕ := [8191, 751, 271] ++ x4144
def q11970 : List (ℕ × ℕ) := [(8191, 4096), (751, 512), (271, 256), (103, 64), (43, 32), (61, 32)]
def x13686 : List ℕ := [210943, 262111, 131071, 34687] ++ x11970
def q13686 : List (ℕ × ℕ) := [(210943, 131072), (262111, 131072), (131071, 65536), (34687, 32768), (751,
    512), (43, 32), (61, 32)]
def x26281 : List ℕ := [56263, 8191, 751, 541, 271, 127, 43, 61, 47] ++ x9
def q26281 : List (ℕ × ℕ) := [(56263, 32768), (8191, 4096), (751, 512), (127, 64), (43, 32), (61, 32)]
def x32189 : List ℕ := [8191, 751, 541, 271, 127, 43, 61, 47] ++ x9
def q32189 : List (ℕ × ℕ) := [(8191, 4096), (751, 512), (541, 512), (127, 64), (43, 32), (61, 32), (13, 8)]
def x32449 : List ℕ := [524287, 131071, 91621] ++ x32189
def q32449 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (91621, 65536), (8191, 4096), (541, 512),
    (127, 64), (43, 32), (13, 8)]
def x44751 : List ℕ := [131071, 69247] ++ x32189
def q44751 : List (ℕ × ℕ) := [(131071, 65536), (69247, 65536), (8191, 4096), (751, 512), (127, 64), (43, 32),
    (61, 32), (13, 8)]
def x57025 : List ℕ := [7995391, 6152191] ++ x44751
def q57025 : List (ℕ × ℕ) := [(7995391, 4194304), (6152191, 4194304), (131071, 65536), (69247, 65536), (8191,
    4096), (127, 64), (43, 32), (13, 8)]
def x61495 : List ℕ := x57025
def q61495 : List (ℕ × ℕ) := [(7995391, 4194304), (6152191, 4194304), (131071, 65536), (69247, 65536), (8191,
    4096), (127, 64), (43, 32), (13, 8)]
def x73233 : List ℕ := [69247] ++ x32189
def q73233 : List (ℕ × ℕ) := [(69247, 65536), (8191, 4096), (751, 512), (127, 64), (43, 32), (61, 32), (13,
    8)]
def x73695 : List ℕ := [262111] ++ x73233
def q73695 : List (ℕ × ℕ) := [(262111, 131072), (69247, 65536), (751, 512), (127, 64), (43, 32), (61, 32),
    (13, 8)]
def x75355 : List ℕ := [524287, 524221] ++ x73695
def q75355 : List (ℕ × ℕ) := [(524287, 262144), (524221, 262144), (69247, 65536), (751, 512), (127, 64), (43,
    32), (61, 32), (13, 8)]
def x81821 : List ℕ := [7995391, 6152191] ++ x75355
def q81821 : List (ℕ × ℕ) := [(7995391, 4194304), (6152191, 4194304), (524287, 262144), (524221, 262144),
    (69247, 65536), (127, 64), (43, 32), (13, 8)]
def x92505 : List ℕ := [16777183, 6152191, 524287, 499711] ++ x73695
def q92505 : List (ℕ × ℕ) := [(16777183, 8388608), (6152191, 4194304), (499711, 262144), (262111, 131072),
    (69247, 65536), (127, 64), (43, 32), (13, 8)]
def x99577 : List ℕ := [524287] ++ x73695
def q99577 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (69247, 65536), (751, 512), (127, 64), (43,
    32), (61, 32), (13, 8)]
def x106382 : List ℕ := [524287, 499711] ++ x73233
def q106382 : List (ℕ × ℕ) := [(524287, 262144), (499711, 262144), (69247, 65536), (8191, 4096), (751, 512),
    (127, 64), (43, 32), (13, 8)]
def x121066 : List ℕ := [131071] ++ x32189
def q121066 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (751, 512), (541, 512), (127, 64), (43, 32),
    (61, 32), (13, 8)]
def x129343 : List ℕ := [262111] ++ x121066
def q129343 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (751, 512), (541, 512), (127, 64), (43,
    32), (61, 32), (13, 8)]
def x146056 : List ℕ := [541, 271, 127, 43, 61, 47] ++ x9
def q146056 : List (ℕ × ℕ) := [(541, 512), (127, 64), (43, 32), (61, 32), (47, 32), (13, 8)]
def x147000 : List ℕ := [131071, 8191, 4327, 1663, 1951] ++ x146056
def q147000 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (4327, 4096), (1663, 1024), (1951, 1024), (127,
    64), (43, 32), (47, 32)]
def x152690 : List ℕ := [262111, 8191, 4327, 1663, 1951] ++ x146056
def q152690 : List (ℕ × ℕ) := [(262111, 131072), (4327, 4096), (1663, 1024), (1951, 1024), (127, 64), (43,
    32), (47, 32)]
def x159276 : List ℕ := [524287, 249727, 8191, 4327, 1663, 1951] ++ x146056
def q159276 : List (ℕ × ℕ) := [(524287, 262144), (249727, 131072), (8191, 4096), (4327, 4096), (1663, 1024),
    (127, 64), (43, 32), (47, 32)]
def x165580 : List ℕ := [8191, 4327, 1663, 1951] ++ x146056
def q165580 : List (ℕ × ℕ) := [(8191, 4096), (4327, 4096), (1663, 1024), (1951, 1024), (127, 64), (43, 32),
    (47, 32)]
def x180736 : List ℕ := [383, 127, 103, 67, 43, 61] ++ x9
def q180736 : List (ℕ × ℕ) := [(383, 256), (127, 64), (103, 64), (67, 64), (43, 32), (61, 32)]
def x180769 : List ℕ := [8191, 5503, 1531] ++ x180736
def q180769 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (1531, 1024), (127, 64), (103, 64), (67, 64), (61,
    32)]
def x180780 : List ℕ := [68071] ++ x180769
def q180780 : List (ℕ × ℕ) := [(68071, 65536), (8191, 4096), (5503, 4096), (1531, 1024), (103, 64), (61,
    32)]
def x191264 : List ℕ := [131071] ++ x180769
def q191264 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (5503, 4096), (1531, 1024), (127, 64), (103,
    64), (67, 64), (61, 32)]
def x193812 : List ℕ := [262111] ++ x191264
def q193812 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (5503, 4096), (1531, 1024), (127, 64),
    (103, 64), (67, 64), (61, 32)]
def x196050 : List ℕ := [524287, 524221] ++ x193812
def q196050 : List (ℕ × ℕ) := [(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (1531,
    1024), (127, 64), (103, 64), (67, 64), (61, 32)]
def x196060 : List ℕ := [1397761, 1048573] ++ x196050
def q196060 : List (ℕ × ℕ) := [(1397761, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536),
    (1531, 1024), (103, 64), (67, 64), (61, 32)]
def x206715 : List ℕ := x196050
def q206715 : List (ℕ × ℕ) := [(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (1531,
    1024), (127, 64), (103, 64), (67, 64), (61, 32)]
def x208116 : List ℕ := [3135487, 4194271, 2795521, 1397761] ++ x206715
def q208116 : List (ℕ × ℕ) := [(3135487, 2097152), (4194271, 2097152), (2795521, 2097152), (524287, 262144),
    (524221, 262144), (103, 64), (67, 64), (61, 32)]
def x221939 : List ℕ := [524287] ++ x193812
def q221939 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (1531,
    1024), (127, 64), (103, 64), (67, 64), (61, 32)]
def x227444 : List ℕ := [195967] ++ x191264
def q227444 : List (ℕ × ℕ) := [(195967, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64),
    (103, 64), (67, 64), (61, 32)]
def x233073 : List ℕ := [524287] ++ x227444
def q233073 : List (ℕ × ℕ) := [(524287, 262144), (195967, 131072), (131071, 65536), (8191, 4096), (5503,
    4096), (127, 64), (103, 64), (67, 64), (61, 32)]
def x233107 : List ℕ := [4534471, 2096893, 1048447, 1048573] ++ x233073
def q233107 : List (ℕ × ℕ) := [(4534471, 4194304), (2096893, 1048576), (1048573, 524288), (195967, 131072),
    (131071, 65536), (127, 64), (67, 64), (61, 32)]
def x237899 : List ℕ := [7995391, 2096893, 1048447, 1048573] ++ x233073
def q237899 : List (ℕ × ℕ) := [(7995391, 4194304), (2096893, 1048576), (1048573, 524288), (195967, 131072),
    (131071, 65536), (5503, 4096), (127, 64), (103, 64), (67, 64)]
def x246958 : List ℕ := [1397761, 1048573] ++ x233073
def q246958 : List (ℕ × ℕ) := [(1397761, 1048576), (1048573, 524288), (195967, 131072), (131071, 65536),
    (8191, 4096), (103, 64), (67, 64), (61, 32)]
def x253253 : List ℕ := [1397761, 2096893, 1048447] ++ x233073
def q253253 : List (ℕ × ℕ) := [(1397761, 1048576), (2096893, 1048576), (524287, 262144), (195967, 131072),
    (131071, 65536), (103, 64), (67, 64), (61, 32)]
def x262332 : List ℕ := [1397761, 1048447] ++ x233073
def q262332 : List (ℕ × ℕ) := [(1397761, 1048576), (1048447, 524288), (524287, 262144), (195967, 131072),
    (131071, 65536), (103, 64), (67, 64), (61, 32)]
def x271900 : List ℕ := [524287, 499711, 210943] ++ x191264
def q271900 : List (ℕ × ℕ) := [(524287, 262144), (499711, 262144), (210943, 131072), (131071, 65536), (8191,
    4096), (5503, 4096), (1531, 1024), (127, 64), (67, 64)]
def x271942 : List ℕ := [127926013, 63963007, 1048573] ++ x271900
def q271942 : List (ℕ × ℕ) := [(127926013, 67108864), (1048573, 524288), (210943, 131072), (131071, 65536),
    (8191, 4096), (5503, 4096), (1531, 1024), (127, 64), (67, 64)]
def x283293 : List ℕ := [140509183, 63963007, 1048573] ++ x271900
def q283293 : List (ℕ × ℕ) := [(140509183, 134217728), (63963007, 33554432), (1048573, 524288), (210943,
    131072), (131071, 65536), (8191, 4096), (5503, 4096), (1531, 1024), (127, 64)]
def x294945 : List ℕ := [67108351, 1048573] ++ x271900
def q294945 : List (ℕ × ℕ) := [(67108351, 33554432), (1048573, 524288), (499711, 262144), (210943, 131072),
    (8191, 4096), (5503, 4096), (1531, 1024), (127, 64), (67, 64)]
def x299940 : List ℕ := [1048447] ++ x271900
def q299940 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (499711, 262144), (210943, 131072),
    (131071, 65536), (5503, 4096), (1531, 1024), (127, 64), (67, 64)]
def x299959 : List ℕ := [127926013, 63963007] ++ x299940
def q299959 : List (ℕ × ℕ) := [(127926013, 67108864), (1048447, 524288), (524287, 262144), (210943, 131072),
    (131071, 65536), (5503, 4096), (1531, 1024), (127, 64), (67, 64)]
def x305812 : List ℕ := [2147483647] ++ x299959
def q305812 : List (ℕ × ℕ) := [(2147483647, 1073741824), (127926013, 67108864), (1048447, 524288), (524287,
    262144), (210943, 131072), (131071, 65536), (5503, 4096), (1531, 1024), (127, 64), (67, 64)]
def x315098 : List ℕ := [140509183, 63963007] ++ x299940
def q315098 : List (ℕ × ℕ) := [(140509183, 134217728), (63963007, 33554432), (1048447, 524288), (524287,
    262144), (210943, 131072), (131071, 65536), (5503, 4096), (1531, 1024), (127, 64)]
def x330331 : List ℕ := [524287, 210943] ++ x191264
def q330331 : List (ℕ × ℕ) := [(524287, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (5503,
    4096), (1531, 1024), (127, 64), (67, 64), (61, 32)]
def x330383 : List ℕ := [2096893, 1048447, 1048573] ++ x330331
def q330383 : List (ℕ × ℕ) := [(2096893, 1048576), (1048573, 524288), (210943, 131072), (131071, 65536),
    (5503, 4096), (1531, 1024), (127, 64), (67, 64), (61, 32)]
def x339505 : List ℕ := [1397761, 2096893, 1048447] ++ x330331
def q339505 : List (ℕ × ℕ) := [(1397761, 1048576), (2096893, 1048576), (524287, 262144), (210943, 131072),
    (131071, 65536), (1531, 1024), (67, 64), (61, 32)]
def x349916 : List ℕ := x191264
def q349916 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (5503, 4096), (1531, 1024), (127, 64), (103,
    64), (67, 64), (61, 32)]
def x357761 : List ℕ := x180769
def q357761 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (1531, 1024), (127, 64), (103, 64), (67, 64), (61,
    32)]
def x364338 : List ℕ := [13183, 5503, 1531] ++ x180736
def q364338 : List (ℕ × ℕ) := [(13183, 8192), (5503, 4096), (1531, 1024), (127, 64), (67, 64), (61, 32)]
def x366683 : List ℕ := [524287, 274423, 131071, 34303, 48991] ++ x364338
def q366683 : List (ℕ × ℕ) := [(524287, 262144), (274423, 262144), (131071, 65536), (48991, 32768), (13183,
    8192), (5503, 4096), (127, 64), (61, 32)]
def x374269 : List ℕ := [8191, 1531] ++ x180736
def q374269 : List (ℕ × ℕ) := [(8191, 4096), (1531, 1024), (127, 64), (103, 64), (67, 64), (43, 32), (61,
    32)]
def x374940 : List ℕ := [13183, 16381] ++ x374269
def q374940 : List (ℕ × ℕ) := [(13183, 8192), (16381, 8192), (1531, 1024), (127, 64), (67, 64), (43, 32),
    (61, 32)]
def x376905 : List ℕ := [524287, 131071, 48991, 31231] ++ x374940
def q376905 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (48991, 32768), (31231, 16384), (13183,
    8192), (16381, 8192), (127, 64), (67, 64), (43, 32)]
def x383586 : List ℕ := [34303, 48991] ++ x374940
def q383586 : List (ℕ × ℕ) := [(34303, 32768), (48991, 32768), (13183, 8192), (16381, 8192), (127, 64), (43,
    32), (61, 32)]
def x383601 : List ℕ := [274423, 131071] ++ x383586
def q383601 : List (ℕ × ℕ) := [(274423, 262144), (131071, 65536), (48991, 32768), (13183, 8192), (16381,
    8192), (127, 64), (43, 32), (61, 32)]
def x393381 : List ℕ := [16381] ++ x374269
def q393381 : List (ℕ × ℕ) := [(16381, 8192), (1531, 1024), (127, 64), (103, 64), (67, 64), (43, 32), (61,
    32)]
def x400958 : List ℕ := [20983, 13183] ++ x374269
def q400958 : List (ℕ × ℕ) := [(20983, 16384), (13183, 8192), (8191, 4096), (1531, 1024), (127, 64), (67,
    64)]
def x407959 : List ℕ := [8191, 5503, 1951] ++ x180736
def q407959 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (1951, 1024), (383, 256), (127, 64), (103, 64),
    (67, 64)]
def x407967 : List ℕ := [15607, 16381] ++ x407959
def q407967 : List (ℕ × ℕ) := [(15607, 8192), (16381, 8192), (5503, 4096), (383, 256), (127, 64), (103, 64),
    (67, 64)]
def x412674 : List ℕ := x407967
def q412674 : List (ℕ × ℕ) := [(15607, 8192), (16381, 8192), (5503, 4096), (383, 256), (127, 64), (103, 64),
    (67, 64)]
def x417575 : List ℕ := [524287, 131071, 102643, 13183, 16381] ++ x407959
def q417575 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (102643, 65536), (13183, 8192), (16381,
    8192), (5503, 4096), (1951, 1024), (127, 64)]
def x423166 : List ℕ := [524287, 131071, 98047, 13183, 16381] ++ x407959
def q423166 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (98047, 65536), (13183, 8192), (16381,
    8192), (5503, 4096), (1951, 1024), (127, 64), (67, 64)]
def x429579 : List ℕ := [524287, 131071, 34303, 52321, 26161, 16381] ++ x407959
def q429579 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (34303, 32768), (52321, 32768), (16381,
    8192), (5503, 4096), (1951, 1024), (383, 256)]
def x437710 : List ℕ := [13183, 15607] ++ x407959
def q437710 : List (ℕ × ℕ) := [(13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (383, 256), (127,
    64), (67, 64)]
def x442298 : List ℕ := [262111, 131071] ++ x437710
def q442298 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (5503, 4096),
    (383, 256), (127, 64), (67, 64)]
def x452806 : List ℕ := [26161, 15607] ++ x407959
def q452806 : List (ℕ × ℕ) := [(26161, 16384), (15607, 8192), (8191, 4096), (5503, 4096), (383, 256), (67,
    64)]
def x466123 : List ℕ := [8191, 761, 487, 127, 103, 67, 43, 61] ++ x9
def q466123 : List (ℕ × ℕ) := [(8191, 4096), (761, 512), (487, 256), (103, 64), (67, 64), (43, 32)]
def x468500 : List ℕ := [15583] ++ x466123
def q468500 : List (ℕ × ℕ) := [(15583, 8192), (8191, 4096), (761, 512), (103, 64), (67, 64), (43, 32)]
def x476409 : List ℕ := [823, 487, 127, 103, 67, 43, 61] ++ x9
def q476409 : List (ℕ × ℕ) := [(823, 512), (487, 256), (127, 64), (67, 64), (43, 32)]
def x477418 : List ℕ := [8191, 5843] ++ x476409
def q477418 : List (ℕ × ℕ) := [(8191, 4096), (5843, 4096), (823, 512), (127, 64), (67, 64), (43, 32)]
def x478979 : List ℕ := [524287, 131071, 93487] ++ x477418
def q478979 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (93487, 65536), (8191, 4096), (823, 512),
    (127, 64), (67, 64), (43, 32)]
def x488211 : List ℕ := [131071, 110281] ++ x477418
def q488211 : List (ℕ × ℕ) := [(131071, 65536), (110281, 65536), (8191, 4096), (5843, 4096), (127, 64), (43,
    32)]
def x503054 : List ℕ := [131071, 65257, 8191, 6143] ++ x476409
def q503054 : List (ℕ × ℕ) := [(131071, 65536), (65257, 32768), (8191, 4096), (6143, 4096), (823, 512), (127,
    64), (43, 32)]
def x509175 : List ℕ := [8191, 6143] ++ x476409
def q509175 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (43,
    32)]
def x510293 : List ℕ := [131071, 68071] ++ x509175
def q510293 : List (ℕ × ℕ) := [(131071, 65536), (68071, 65536), (8191, 4096), (6143, 4096), (823, 512), (487,
    256), (43, 32)]
def x518497 : List ℕ := [24571, 15583, 6143] ++ x476409
def q518497 : List (ℕ × ℕ) := [(24571, 16384), (15583, 8192), (823, 512), (127, 64), (67, 64), (43, 32)]
def x525673 : List ℕ := [8191, 5503] ++ x476409
def q525673 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64)]
def x531183 : List ℕ := [131071] ++ x525673
def q531183 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (487, 256), (127,
    64), (67, 64)]
def x535226 : List ℕ := [524287] ++ x531183
def q535226 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (823, 512),
    (487, 256), (127, 64), (67, 64)]
def x538779 : List ℕ := [2096893, 1048447, 1048573] ++ x535226
def q538779 : List (ℕ × ℕ) := [(2096893, 1048576), (1048573, 524288), (131071, 65536), (5503, 4096), (823,
    512), (487, 256), (127, 64), (67, 64)]
def x540225 : List ℕ := [532610821, 4194271] ++ x538779
def q540225 : List (ℕ × ℕ) := [(532610821, 268435456), (4194271, 2097152), (1048573, 524288), (5503, 4096),
    (823, 512), (487, 256), (67, 64)]
def x549834 : List ℕ := [4194271] ++ x538779
def q549834 : List (ℕ × ℕ) := [(4194271, 2097152), (2096893, 1048576), (1048573, 524288), (5503, 4096), (823,
    512), (487, 256), (127, 64), (67, 64)]
def x560466 : List ℕ := [1397761, 1048447, 1048573] ++ x535226
def q560466 : List (ℕ × ℕ) := [(1397761, 1048576), (1048447, 524288), (1048573, 524288), (131071, 65536),
    (823, 512), (487, 256), (67, 64)]
def x566280 : List ℕ := [67108351, 10113017, 1685503, 1048447, 1048573] ++ x535226
def q566280 : List (ℕ × ℕ) := [(67108351, 33554432), (10113017, 8388608), (1048447, 524288), (1048573,
    524288), (5503, 4096), (487, 256), (127, 64), (67, 64)]
def x571765 : List ℕ := [1685503, 1397761, 1048573] ++ x535226
def q571765 : List (ℕ × ℕ) := [(1685503, 1048576), (1397761, 1048576), (1048573, 524288), (131071, 65536),
    (8191, 4096), (487, 256), (67, 64)]
def x577947 : List ℕ := [1048447] ++ x535226
def q577947 : List (ℕ × ℕ) := [(1048447, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (823,
    512), (487, 256), (127, 64), (67, 64)]
def x585118 : List ℕ := [1685503, 1397761] ++ x577947
def q585118 : List (ℕ × ℕ) := [(1685503, 1048576), (1397761, 1048576), (1048447, 524288), (524287, 262144),
    (131071, 65536), (487, 256), (67, 64)]
def x599454 : List ℕ := x525673
def q599454 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64)]
def x614618 : List ℕ := [15583, 16381, 8191] ++ x476409
def q614618 : List (ℕ × ℕ) := [(15583, 8192), (16381, 8192), (823, 512), (127, 64), (67, 64), (43, 32)]
def x625976 : List ℕ := [487, 127, 103, 67, 43, 61] ++ x9
def q625976 : List (ℕ × ℕ) := [(487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]
def x630114 : List ℕ := [127, 103, 67, 43, 61] ++ x9
def q630114 : List (ℕ × ℕ) := [(127, 64), (103, 64), (67, 64), (43, 32), (61, 32)]
def x631821 : List ℕ := [8191, 5503, 4933, 2143, 2467, 1951, 617] ++ x630114
def q631821 : List (ℕ × ℕ) := [(8191, 4096), (5503, 4096), (4933, 4096), (2143, 2048), (1951, 1024), (127,
    64)]

set_option maxHeartbeats 0 in
theorem c631821 : search []
      100000 8193 8192 2 [] q631821 (succProd x631821) x631821.prod
      (genZ 8193 q631821 (succProd x631821) 8 1 (2 * 8192) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c630114 : search [(x631821.prod, 8193, succProd x631821, 8192, 2, [], q631821)]
      100000 513 512 2 [547] q630114 (succProd x630114) x630114.prod
      (genZ 513 q630114 (succProd x630114) 8 1 (2 * 512) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c625976 : search []
      100000 1025 1024 2 [] q625976 (succProd x625976) x625976.prod
      (genZ 1025 q625976 (succProd x625976) 8 1 (2 * 1024) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c614618 : search []
      100000 32769 32768 3 [] q614618 (succProd x614618) x614618.prod
      (genZ 32769 q614618 (succProd x614618) 8 1 (2 * 32768) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c599454 : search []
      100000 131073 131072 3 [] q599454 (succProd x599454) x599454.prod
      (genZ 131073 q599454 (succProd x599454) 8 1 (2 * 131072) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c585118 : search []
      100000 2097153 2097152 3 [] q585118 (succProd x585118) x585118.prod
      (genZ 2097153 q585118 (succProd x585118) 8 1 (2 * 2097152) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c577947 : search [(x585118.prod, 2097153, succProd x585118, 2097152, 3, [], q585118)]
      100000 1048577 1048576 3 [] q577947 (succProd x577947) x577947.prod
      (genZ 1048577 q577947 (succProd x577947) 8 1 (2 * 1048576) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c571765 : search []
      100000 2097153 2097152 3 [] q571765 (succProd x571765) x571765.prod
      (genZ 2097153 q571765 (succProd x571765) 8 1 (2 * 2097152) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c566280 : search []
      100000 134217729 134217728 4 [] q566280 (succProd x566280) x566280.prod
      (genZ 134217729 q566280 (succProd x566280) 8 1 (2 * 134217728) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c560466 : search []
      100000 268435457 268435456 4 [] q560466 (succProd x560466) x560466.prod
      (genZ 268435457 q560466 (succProd x560466) 8 1 (2 * 268435456) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c549834 : search []
      100000 1073741825 1073741824 4 [] q549834 (succProd x549834) x549834.prod
      (genZ 1073741825 q549834 (succProd x549834) 8 1 (2 * 1073741824) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c540225 : search []
      100000 1073741825 1073741824 4 [] q540225 (succProd x540225) x540225.prod
      (genZ 1073741825 q540225 (succProd x540225) 8 1 (2 * 1073741824) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c538779 : search [(x540225.prod, 1073741825, succProd x540225, 1073741824, 4, [], q540225),
      (x549834.prod, 1073741825, succProd x549834, 1073741824, 4, [], q549834)]
      100000 2097153 2097152 3 [] q538779 (succProd x538779) x538779.prod
      (genZ 2097153 q538779 (succProd x538779) 8 1 (2 * 2097152) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c535226 : search [(x538779.prod, 2097153, succProd x538779, 2097152, 3, [], q538779),
      (x560466.prod, 268435457, succProd x560466, 268435456, 4, [], q560466),
      (x566280.prod, 134217729, succProd x566280, 134217728, 4, [], q566280),
      (x571765.prod, 2097153, succProd x571765, 2097152, 3, [], q571765),
      (x577947.prod, 1048577, succProd x577947, 1048576, 3, [], q577947)]
      100000 524289 524288 3 [] q535226 (succProd x535226) x535226.prod
      (genZ 524289 q535226 (succProd x535226) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c531183 : search [(x535226.prod, 524289, succProd x535226, 524288, 3, [], q535226)]
      100000 262145 262144 3 [] q531183 (succProd x531183) x531183.prod
      (genZ 262145 q531183 (succProd x531183) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c525673 : search [(x531183.prod, 262145, succProd x531183, 262144, 3, [], q531183),
      (x599454.prod, 131073, succProd x599454, 131072, 3, [], q599454)]
      100000 65537 65536 3 [] q525673 (succProd x525673) x525673.prod
      (genZ 65537 q525673 (succProd x525673) 8 1 (2 * 65536) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c518497 : search []
      100000 32769 32768 3 [] q518497 (succProd x518497) x518497.prod
      (genZ 32769 q518497 (succProd x518497) 8 1 (2 * 32768) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c510293 : search []
      100000 131073 131072 3 [] q510293 (succProd x510293) x510293.prod
      (genZ 131073 q510293 (succProd x510293) 8 1 (2 * 131072) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c509175 : search [(x510293.prod, 131073, succProd x510293, 131072, 3, [], q510293)]
      100000 65537 65536 3 [] q509175 (succProd x509175) x509175.prod
      (genZ 65537 q509175 (succProd x509175) 8 1 (2 * 65536) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c503054 : search []
      100000 131073 131072 3 [] q503054 (succProd x503054) x503054.prod
      (genZ 131073 q503054 (succProd x503054) 8 1 (2 * 131072) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c488211 : search []
      100000 262145 262144 3 [] q488211 (succProd x488211) x488211.prod
      (genZ 262145 q488211 (succProd x488211) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c478979 : search []
      100000 524289 524288 3 [] q478979 (succProd x478979) x478979.prod
      (genZ 524289 q478979 (succProd x478979) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c477418 : search [(x478979.prod, 524289, succProd x478979, 524288, 3, [], q478979),
      (x488211.prod, 262145, succProd x488211, 262144, 3, [], q488211)]
      100000 65537 65536 3 [] q477418 (succProd x477418) x477418.prod
      (genZ 65537 q477418 (succProd x477418) 8 1 (2 * 65536) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c476409 : search [(x477418.prod, 65537, succProd x477418, 65536, 3, [], q477418),
      (x503054.prod, 131073, succProd x503054, 131072, 3, [], q503054),
      (x509175.prod, 65537, succProd x509175, 65536, 3, [], q509175),
      (x518497.prod, 32769, succProd x518497, 32768, 3, [], q518497),
      (x525673.prod, 65537, succProd x525673, 65536, 3, [], q525673),
      (x614618.prod, 32769, succProd x614618, 32768, 3, [], q614618)]
      100000 4097 4096 2 [] q476409 (succProd x476409) x476409.prod
      (genZ 4097 q476409 (succProd x476409) 8 1 (2 * 4096) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c468500 : search []
      100000 32769 32768 3 [] q468500 (succProd x468500) x468500.prod
      (genZ 32769 q468500 (succProd x468500) 8 1 (2 * 32768) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c466123 : search [(x468500.prod, 32769, succProd x468500, 32768, 3, [], q468500)]
      100000 8193 8192 2 [] q466123 (succProd x466123) x466123.prod
      (genZ 8193 q466123 (succProd x466123) 8 1 (2 * 8192) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c452806 : search []
      100000 32769 32768 3 [] q452806 (succProd x452806) x452806.prod
      (genZ 32769 q452806 (succProd x452806) 8 1 (2 * 32768) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c442298 : search []
      100000 262145 262144 3 [] q442298 (succProd x442298) x442298.prod
      (genZ 262145 q442298 (succProd x442298) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c437710 : search [(x442298.prod, 262145, succProd x442298, 262144, 3, [], q442298)]
      100000 65537 65536 3 [] q437710 (succProd x437710) x437710.prod
      (genZ 65537 q437710 (succProd x437710) 8 1 (2 * 65536) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c429579 : search []
      100000 1048577 1048576 3 [] q429579 (succProd x429579) x429579.prod
      (genZ 1048577 q429579 (succProd x429579) 8 1 (2 * 1048576) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c423166 : search []
      100000 1048577 1048576 3 [] q423166 (succProd x423166) x423166.prod
      (genZ 1048577 q423166 (succProd x423166) 8 1 (2 * 1048576) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c417575 : search []
      100000 524289 524288 3 [] q417575 (succProd x417575) x417575.prod
      (genZ 524289 q417575 (succProd x417575) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c412674 : search []
      100000 65537 65536 3 [] q412674 (succProd x412674) x412674.prod
      (genZ 65537 q412674 (succProd x412674) 8 1 (2 * 65536) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c407967 : search [(x412674.prod, 65537, succProd x412674, 65536, 3, [], q412674)]
      100000 32769 32768 3 [] q407967 (succProd x407967) x407967.prod
      (genZ 32769 q407967 (succProd x407967) 8 1 (2 * 32768) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c407959 : search [(x407967.prod, 32769, succProd x407967, 32768, 3, [], q407967),
      (x417575.prod, 524289, succProd x417575, 524288, 3, [], q417575),
      (x423166.prod, 1048577, succProd x423166, 1048576, 3, [], q423166),
      (x429579.prod, 1048577, succProd x429579, 1048576, 3, [], q429579),
      (x437710.prod, 65537, succProd x437710, 65536, 3, [], q437710),
      (x452806.prod, 32769, succProd x452806, 32768, 3, [], q452806)]
      100000 8193 8192 2 [] q407959 (succProd x407959) x407959.prod
      (genZ 8193 q407959 (succProd x407959) 8 1 (2 * 8192) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c400958 : search []
      100000 32769 32768 3 [] q400958 (succProd x400958) x400958.prod
      (genZ 32769 q400958 (succProd x400958) 8 1 (2 * 32768) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c393381 : search []
      100000 16385 16384 2 [] q393381 (succProd x393381) x393381.prod
      (genZ 16385 q393381 (succProd x393381) 8 1 (2 * 16384) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c383601 : search []
      100000 2097153 2097152 3 [] q383601 (succProd x383601) x383601.prod
      (genZ 2097153 q383601 (succProd x383601) 8 1 (2 * 2097152) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c383586 : search [(x383601.prod, 2097153, succProd x383601, 2097152, 3, [], q383601)]
      100000 65537 65536 3 [] q383586 (succProd x383586) x383586.prod
      (genZ 65537 q383586 (succProd x383586) 8 1 (2 * 65536) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c376905 : search []
      100000 8388609 8388608 4 [] q376905 (succProd x376905) x376905.prod
      (genZ 8388609 q376905 (succProd x376905) 8 1 (2 * 8388608) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c374940 : search [(x376905.prod, 8388609, succProd x376905, 8388608, 4, [], q376905),
      (x383586.prod, 65537, succProd x383586, 65536, 3, [], q383586)]
      100000 16385 16384 2 [] q374940 (succProd x374940) x374940.prod
      (genZ 16385 q374940 (succProd x374940) 8 1 (2 * 16384) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c374269 : search [(x374940.prod, 16385, succProd x374940, 16384, 2, [], q374940),
      (x393381.prod, 16385, succProd x393381, 16384, 2, [], q393381),
      (x400958.prod, 32769, succProd x400958, 32768, 3, [], q400958)]
      100000 8193 8192 2 [] q374269 (succProd x374269) x374269.prod
      (genZ 8193 q374269 (succProd x374269) 8 1 (2 * 8192) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c366683 : search []
      100000 1048577 1048576 3 [] q366683 (succProd x366683) x366683.prod
      (genZ 1048577 q366683 (succProd x366683) 8 1 (2 * 1048576) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c364338 : search [(x366683.prod, 1048577, succProd x366683, 1048576, 3, [], q366683)]
      100000 16385 16384 2 [] q364338 (succProd x364338) x364338.prod
      (genZ 16385 q364338 (succProd x364338) 8 1 (2 * 16384) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c357761 : search []
      100000 131073 131072 3 [] q357761 (succProd x357761) x357761.prod
      (genZ 131073 q357761 (succProd x357761) 8 1 (2 * 131072) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c349916 : search []
      100000 262145 262144 3 [] q349916 (succProd x349916) x349916.prod
      (genZ 262145 q349916 (succProd x349916) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c339505 : search []
      100000 2097153 2097152 3 [] q339505 (succProd x339505) x339505.prod
      (genZ 2097153 q339505 (succProd x339505) 8 1 (2 * 2097152) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c330383 : search []
      100000 2097153 2097152 3 [] q330383 (succProd x330383) x330383.prod
      (genZ 2097153 q330383 (succProd x330383) 8 1 (2 * 2097152) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c330331 : search [(x330383.prod, 2097153, succProd x330383, 2097152, 3, [], q330383),
      (x339505.prod, 2097153, succProd x339505, 2097152, 3, [], q339505)]
      100000 524289 524288 3 [] q330331 (succProd x330331) x330331.prod
      (genZ 524289 q330331 (succProd x330331) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c315098 : search []
      100000 1073741825 1073741824 4 [] q315098 (succProd x315098) x315098.prod
      (genZ 1073741825 q315098 (succProd x315098) 8 1 (2 * 1073741824) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c305812 : search []
      100000 2147483649 2147483648 5 [] q305812 (succProd x305812) x305812.prod
      (genZ 2147483649 q305812 (succProd x305812) 8 1 (2 * 2147483648) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c299959 : search [(x305812.prod, 2147483649, succProd x305812, 2147483648, 5, [], q305812)]
      100000 1073741825 1073741824 4 [] q299959 (succProd x299959) x299959.prod
      (genZ 1073741825 q299959 (succProd x299959) 8 1 (2 * 1073741824) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c299940 : search [(x299959.prod, 1073741825, succProd x299959, 1073741824, 4, [], q299959),
      (x315098.prod, 1073741825, succProd x315098, 1073741824, 4, [], q315098)]
      100000 33554433 33554432 4 [] q299940 (succProd x299940) x299940.prod
      (genZ 33554433 q299940 (succProd x299940) 8 1 (2 * 33554432) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c294945 : search []
      100000 67108865 67108864 4 [] q294945 (succProd x294945) x294945.prod
      (genZ 67108865 q294945 (succProd x294945) 8 1 (2 * 67108864) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c283293 : search []
      100000 1073741825 1073741824 4 [] q283293 (succProd x283293) x283293.prod
      (genZ 1073741825 q283293 (succProd x283293) 8 1 (2 * 1073741824) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c271942 : search []
      100000 1073741825 1073741824 4 [] q271942 (succProd x271942) x271942.prod
      (genZ 1073741825 q271942 (succProd x271942) 8 1 (2 * 1073741824) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c271900 : search [(x271942.prod, 1073741825, succProd x271942, 1073741824, 4, [], q271942),
      (x283293.prod, 1073741825, succProd x283293, 1073741824, 4, [], q283293),
      (x294945.prod, 67108865, succProd x294945, 67108864, 4, [], q294945),
      (x299940.prod, 33554433, succProd x299940, 33554432, 4, [], q299940)]
      100000 524289 524288 3 [] q271900 (succProd x271900) x271900.prod
      (genZ 524289 q271900 (succProd x271900) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c262332 : search []
      100000 2097153 2097152 3 [] q262332 (succProd x262332) x262332.prod
      (genZ 2097153 q262332 (succProd x262332) 8 1 (2 * 2097152) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c253253 : search []
      100000 2097153 2097152 3 [] q253253 (succProd x253253) x253253.prod
      (genZ 2097153 q253253 (succProd x253253) 8 1 (2 * 2097152) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c246958 : search []
      100000 2097153 2097152 3 [] q246958 (succProd x246958) x246958.prod
      (genZ 2097153 q246958 (succProd x246958) 8 1 (2 * 2097152) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c237899 : search []
      100000 8388609 8388608 4 [] q237899 (succProd x237899) x237899.prod
      (genZ 8388609 q237899 (succProd x237899) 8 1 (2 * 8388608) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c233107 : search []
      100000 134217729 134217728 4 [] q233107 (succProd x233107) x233107.prod
      (genZ 134217729 q233107 (succProd x233107) 8 1 (2 * 134217728) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c233073 : search [(x233107.prod, 134217729, succProd x233107, 134217728, 4, [], q233107),
      (x237899.prod, 8388609, succProd x237899, 8388608, 4, [], q237899),
      (x246958.prod, 2097153, succProd x246958, 2097152, 3, [], q246958),
      (x253253.prod, 2097153, succProd x253253, 2097152, 3, [], q253253),
      (x262332.prod, 2097153, succProd x262332, 2097152, 3, [], q262332)]
      100000 524289 524288 3 [] q233073 (succProd x233073) x233073.prod
      (genZ 524289 q233073 (succProd x233073) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c227444 : search [(x233073.prod, 524289, succProd x233073, 524288, 3, [], q233073)]
      100000 262145 262144 3 [] q227444 (succProd x227444) x227444.prod
      (genZ 262145 q227444 (succProd x227444) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c221939 : search []
      100000 524289 524288 3 [] q221939 (succProd x221939) x221939.prod
      (genZ 524289 q221939 (succProd x221939) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c208116 : search []
      100000 4194305 4194304 3 [] q208116 (succProd x208116) x208116.prod
      (genZ 4194305 q208116 (succProd x208116) 8 1 (2 * 4194304) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c206715 : search [(x208116.prod, 4194305, succProd x208116, 4194304, 3, [], q208116)]
      100000 1048577 1048576 3 [] q206715 (succProd x206715) x206715.prod
      (genZ 1048577 q206715 (succProd x206715) 8 1 (2 * 1048576) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c196060 : search []
      100000 2097153 2097152 3 [] q196060 (succProd x196060) x196060.prod
      (genZ 2097153 q196060 (succProd x196060) 8 1 (2 * 2097152) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c196050 : search [(x196060.prod, 2097153, succProd x196060, 2097152, 3, [], q196060),
      (x206715.prod, 1048577, succProd x206715, 1048576, 3, [], q206715)]
      100000 524289 524288 3 [] q196050 (succProd x196050) x196050.prod
      (genZ 524289 q196050 (succProd x196050) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c193812 : search [(x196050.prod, 524289, succProd x196050, 524288, 3, [], q196050),
      (x221939.prod, 524289, succProd x221939, 524288, 3, [], q221939)]
      100000 262145 262144 3 [] q193812 (succProd x193812) x193812.prod
      (genZ 262145 q193812 (succProd x193812) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c191264 : search [(x193812.prod, 262145, succProd x193812, 262144, 3, [], q193812),
      (x227444.prod, 262145, succProd x227444, 262144, 3, [], q227444),
      (x271900.prod, 524289, succProd x271900, 524288, 3, [], q271900),
      (x330331.prod, 524289, succProd x330331, 524288, 3, [], q330331),
      (x349916.prod, 262145, succProd x349916, 262144, 3, [], q349916)]
      100000 131073 131072 3 [] q191264 (succProd x191264) x191264.prod
      (genZ 131073 q191264 (succProd x191264) 8 1 (2 * 131072) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c180780 : search []
      100000 262145 262144 3 [] q180780 (succProd x180780) x180780.prod
      (genZ 262145 q180780 (succProd x180780) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c180769 : search [(x180780.prod, 262145, succProd x180780, 262144, 3, [], q180780),
      (x191264.prod, 131073, succProd x191264, 131072, 3, [], q191264),
      (x357761.prod, 131073, succProd x357761, 131072, 3, [], q357761)]
      100000 65537 65536 3 [] q180769 (succProd x180769) x180769.prod
      (genZ 65537 q180769 (succProd x180769) 8 1 (2 * 65536) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c180736 : search [(x180769.prod, 65537, succProd x180769, 65536, 3, [], q180769),
      (x364338.prod, 16385, succProd x364338, 16384, 2, [], q364338),
      (x374269.prod, 8193, succProd x374269, 8192, 2, [], q374269),
      (x407959.prod, 8193, succProd x407959, 8192, 2, [], q407959)]
      100000 1025 1024 2 [] q180736 (succProd x180736) x180736.prod
      (genZ 1025 q180736 (succProd x180736) 8 1 (2 * 1024) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c165580 : search []
      100000 262145 262144 3 [] q165580 (succProd x165580) x165580.prod
      (genZ 262145 q165580 (succProd x165580) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c159276 : search []
      100000 524289 524288 3 [] q159276 (succProd x159276) x159276.prod
      (genZ 524289 q159276 (succProd x159276) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c152690 : search []
      100000 262145 262144 3 [] q152690 (succProd x152690) x152690.prod
      (genZ 262145 q152690 (succProd x152690) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c147000 : search []
      100000 1048577 1048576 3 [] q147000 (succProd x147000) x147000.prod
      (genZ 1048577 q147000 (succProd x147000) 8 1 (2 * 1048576) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c146056 : search [(x147000.prod, 1048577, succProd x147000, 1048576, 3, [], q147000),
      (x152690.prod, 262145, succProd x152690, 262144, 3, [], q152690),
      (x159276.prod, 524289, succProd x159276, 524288, 3, [], q159276),
      (x165580.prod, 262145, succProd x165580, 262144, 3, [], q165580)]
      100000 1025 1024 2 [] q146056 (succProd x146056) x146056.prod
      (genZ 1025 q146056 (succProd x146056) 8 1 (2 * 1024) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c129343 : search []
      100000 262145 262144 3 [] q129343 (succProd x129343) x129343.prod
      (genZ 262145 q129343 (succProd x129343) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c121066 : search [(x129343.prod, 262145, succProd x129343, 262144, 3, [], q129343)]
      100000 131073 131072 3 [] q121066 (succProd x121066) x121066.prod
      (genZ 131073 q121066 (succProd x121066) 8 1 (2 * 131072) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c106382 : search []
      100000 524289 524288 3 [] q106382 (succProd x106382) x106382.prod
      (genZ 524289 q106382 (succProd x106382) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c99577 : search []
      100000 524289 524288 3 [] q99577 (succProd x99577) x99577.prod
      (genZ 524289 q99577 (succProd x99577) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c92505 : search []
      100000 33554433 33554432 4 [] q92505 (succProd x92505) x92505.prod
      (genZ 33554433 q92505 (succProd x92505) 8 1 (2 * 33554432) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c81821 : search []
      100000 8388609 8388608 4 [] q81821 (succProd x81821) x81821.prod
      (genZ 8388609 q81821 (succProd x81821) 8 1 (2 * 8388608) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c75355 : search [(x81821.prod, 8388609, succProd x81821, 8388608, 4, [], q81821)]
      100000 4194305 4194304 3 [] q75355 (succProd x75355) x75355.prod
      (genZ 4194305 q75355 (succProd x75355) 8 1 (2 * 4194304) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c73695 : search [(x75355.prod, 4194305, succProd x75355, 4194304, 3, [], q75355),
      (x92505.prod, 33554433, succProd x92505, 33554432, 4, [], q92505),
      (x99577.prod, 524289, succProd x99577, 524288, 3, [], q99577)]
      100000 262145 262144 3 [] q73695 (succProd x73695) x73695.prod
      (genZ 262145 q73695 (succProd x73695) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c73233 : search [(x73695.prod, 262145, succProd x73695, 262144, 3, [], q73695),
      (x106382.prod, 524289, succProd x106382, 524288, 3, [], q106382)]
      100000 131073 131072 3 [] q73233 (succProd x73233) x73233.prod
      (genZ 131073 q73233 (succProd x73233) 8 1 (2 * 131072) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c61495 : search []
      100000 33554433 33554432 4 [] q61495 (succProd x61495) x61495.prod
      (genZ 33554433 q61495 (succProd x61495) 8 1 (2 * 33554432) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c57025 : search [(x61495.prod, 33554433, succProd x61495, 33554432, 4, [], q61495)]
      100000 16777217 16777216 4 [] q57025 (succProd x57025) x57025.prod
      (genZ 16777217 q57025 (succProd x57025) 8 1 (2 * 16777216) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c44751 : search [(x57025.prod, 16777217, succProd x57025, 16777216, 4, [], q57025)]
      100000 4194305 4194304 3 [] q44751 (succProd x44751) x44751.prod
      (genZ 4194305 q44751 (succProd x44751) 8 1 (2 * 4194304) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c32449 : search []
      100000 524289 524288 3 [] q32449 (succProd x32449) x32449.prod
      (genZ 524289 q32449 (succProd x32449) 8 1 (2 * 524288) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c32189 : search [(x32449.prod, 524289, succProd x32449, 524288, 3, [], q32449),
      (x44751.prod, 4194305, succProd x44751, 4194304, 3, [], q44751),
      (x73233.prod, 131073, succProd x73233, 131072, 3, [], q73233),
      (x121066.prod, 131073, succProd x121066, 131072, 3, [], q121066)]
      100000 65537 65536 3 [] q32189 (succProd x32189) x32189.prod
      (genZ 65537 q32189 (succProd x32189) 8 1 (2 * 65536) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c26281 : search []
      100000 262145 262144 3 [] q26281 (succProd x26281) x26281.prod
      (genZ 262145 q26281 (succProd x26281) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c13686 : search []
      100000 262145 262144 3 [] q13686 (succProd x13686) x13686.prod
      (genZ 262145 q13686 (succProd x13686) 8 1 (2 * 262144) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c11970 : search [(x13686.prod, 262145, succProd x13686, 262144, 3, [], q13686)]
      100000 32769 32768 3 [] q11970 (succProd x11970) x11970.prod
      (genZ 32769 q11970 (succProd x11970) 8 1 (2 * 32768) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c7029 : search []
      100000 131073 131072 3 [] q7029 (succProd x7029) x7029.prod
      (genZ 131073 q7029 (succProd x7029) 8 1 (2 * 131072) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c4144 : search [(x7029.prod, 131073, succProd x7029, 131072, 3, [], q7029),
      (x11970.prod, 32769, succProd x11970, 32768, 3, [], q11970)]
      100000 257 256 2 [547] q4144 (succProd x4144) x4144.prod
      (genZ 257 q4144 (succProd x4144) 8 1 (2 * 256) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c138 : search []
      100000 32769 32768 3 [] q138 (succProd x138) x138.prod
      (genZ 32769 q138 (succProd x138) 8 1 (2 * 32768) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c9 : search [(x138.prod, 32769, succProd x138, 32768, 3, [], q138),
      (x4144.prod, 257, succProd x4144, 256, 2, [547], q4144),
      (x26281.prod, 262145, succProd x26281, 262144, 3, [], q26281),
      (x32189.prod, 65537, succProd x32189, 65536, 3, [], q32189),
      (x146056.prod, 1025, succProd x146056, 1024, 2, [], q146056),
      (x180736.prod, 1025, succProd x180736, 1024, 2, [], q180736),
      (x466123.prod, 8193, succProd x466123, 8192, 2, [], q466123),
      (x476409.prod, 4097, succProd x476409, 4096, 2, [], q476409),
      (x625976.prod, 1025, succProd x625976, 1024, 2, [], q625976),
      (x630114.prod, 513, succProd x630114, 512, 2, [547], q630114)]
      100000 33 32 1 [137, 547] q9 (succProd x9) x9.prod
      (genZ 33 q9 (succProd x9) 8 1 (2 * 32) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem c0 : search [(x9.prod, 33, succProd x9, 32, 1, [137, 547], q9)]
      100000 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod
      (genZ 3 (mkOQ x0) (succProd x0) 8 1 (2 * 2 ^ Nat.log2 3) []) = true := by
    decide +kernel

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d631821 : ∀ X, Inv P X 8193 8192 2 [] q631821 (succProd x631821) x631821.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c631821
  have d630114 : ∀ X, Inv P X 513 512 2 [547] q630114 (succProd x630114) x630114.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d631821) _ _ _ _ _ _ _ _ (by norm_num) c630114
  have d625976 : ∀ X, Inv P X 1025 1024 2 [] q625976 (succProd x625976) x625976.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c625976
  have d614618 : ∀ X, Inv P X 32769 32768 3 [] q614618 (succProd x614618) x614618.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c614618
  have d599454 : ∀ X, Inv P X 131073 131072 3 [] q599454 (succProd x599454) x599454.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c599454
  have d585118 : ∀ X, Inv P X 2097153 2097152 3 [] q585118 (succProd x585118) x585118.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c585118
  have d577947 : ∀ X, Inv P X 1048577 1048576 3 [] q577947 (succProd x577947) x577947.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d585118) _ _ _ _ _ _ _ _ (by norm_num) c577947
  have d571765 : ∀ X, Inv P X 2097153 2097152 3 [] q571765 (succProd x571765) x571765.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c571765
  have d566280 : ∀ X, Inv P X 134217729 134217728 4 [] q566280 (succProd x566280) x566280.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c566280
  have d560466 : ∀ X, Inv P X 268435457 268435456 4 [] q560466 (succProd x560466) x560466.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c560466
  have d549834 : ∀ X, Inv P X 1073741825 1073741824 4 [] q549834 (succProd x549834) x549834.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c549834
  have d540225 : ∀ X, Inv P X 1073741825 1073741824 4 [] q540225 (succProd x540225) x540225.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c540225
  have d538779 : ∀ X, Inv P X 2097153 2097152 3 [] q538779 (succProd x538779) x538779.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d540225
      · exact d549834) _ _ _ _ _ _ _ _ (by norm_num) c538779
  have d535226 : ∀ X, Inv P X 524289 524288 3 [] q535226 (succProd x535226) x535226.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d538779
      · exact d560466
      · exact d566280
      · exact d571765
      · exact d577947) _ _ _ _ _ _ _ _ (by norm_num) c535226
  have d531183 : ∀ X, Inv P X 262145 262144 3 [] q531183 (succProd x531183) x531183.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d535226) _ _ _ _ _ _ _ _ (by norm_num) c531183
  have d525673 : ∀ X, Inv P X 65537 65536 3 [] q525673 (succProd x525673) x525673.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d531183
      · exact d599454) _ _ _ _ _ _ _ _ (by norm_num) c525673
  have d518497 : ∀ X, Inv P X 32769 32768 3 [] q518497 (succProd x518497) x518497.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c518497
  have d510293 : ∀ X, Inv P X 131073 131072 3 [] q510293 (succProd x510293) x510293.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c510293
  have d509175 : ∀ X, Inv P X 65537 65536 3 [] q509175 (succProd x509175) x509175.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d510293) _ _ _ _ _ _ _ _ (by norm_num) c509175
  have d503054 : ∀ X, Inv P X 131073 131072 3 [] q503054 (succProd x503054) x503054.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c503054
  have d488211 : ∀ X, Inv P X 262145 262144 3 [] q488211 (succProd x488211) x488211.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c488211
  have d478979 : ∀ X, Inv P X 524289 524288 3 [] q478979 (succProd x478979) x478979.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c478979
  have d477418 : ∀ X, Inv P X 65537 65536 3 [] q477418 (succProd x477418) x477418.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d478979
      · exact d488211) _ _ _ _ _ _ _ _ (by norm_num) c477418
  have d476409 : ∀ X, Inv P X 4097 4096 2 [] q476409 (succProd x476409) x476409.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d477418
      · exact d503054
      · exact d509175
      · exact d518497
      · exact d525673
      · exact d614618) _ _ _ _ _ _ _ _ (by norm_num) c476409
  have d468500 : ∀ X, Inv P X 32769 32768 3 [] q468500 (succProd x468500) x468500.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c468500
  have d466123 : ∀ X, Inv P X 8193 8192 2 [] q466123 (succProd x466123) x466123.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d468500) _ _ _ _ _ _ _ _ (by norm_num) c466123
  have d452806 : ∀ X, Inv P X 32769 32768 3 [] q452806 (succProd x452806) x452806.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c452806
  have d442298 : ∀ X, Inv P X 262145 262144 3 [] q442298 (succProd x442298) x442298.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c442298
  have d437710 : ∀ X, Inv P X 65537 65536 3 [] q437710 (succProd x437710) x437710.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d442298) _ _ _ _ _ _ _ _ (by norm_num) c437710
  have d429579 : ∀ X, Inv P X 1048577 1048576 3 [] q429579 (succProd x429579) x429579.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c429579
  have d423166 : ∀ X, Inv P X 1048577 1048576 3 [] q423166 (succProd x423166) x423166.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c423166
  have d417575 : ∀ X, Inv P X 524289 524288 3 [] q417575 (succProd x417575) x417575.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c417575
  have d412674 : ∀ X, Inv P X 65537 65536 3 [] q412674 (succProd x412674) x412674.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c412674
  have d407967 : ∀ X, Inv P X 32769 32768 3 [] q407967 (succProd x407967) x407967.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d412674) _ _ _ _ _ _ _ _ (by norm_num) c407967
  have d407959 : ∀ X, Inv P X 8193 8192 2 [] q407959 (succProd x407959) x407959.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d407967
      · exact d417575
      · exact d423166
      · exact d429579
      · exact d437710
      · exact d452806) _ _ _ _ _ _ _ _ (by norm_num) c407959
  have d400958 : ∀ X, Inv P X 32769 32768 3 [] q400958 (succProd x400958) x400958.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c400958
  have d393381 : ∀ X, Inv P X 16385 16384 2 [] q393381 (succProd x393381) x393381.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c393381
  have d383601 : ∀ X, Inv P X 2097153 2097152 3 [] q383601 (succProd x383601) x383601.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c383601
  have d383586 : ∀ X, Inv P X 65537 65536 3 [] q383586 (succProd x383586) x383586.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d383601) _ _ _ _ _ _ _ _ (by norm_num) c383586
  have d376905 : ∀ X, Inv P X 8388609 8388608 4 [] q376905 (succProd x376905) x376905.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c376905
  have d374940 : ∀ X, Inv P X 16385 16384 2 [] q374940 (succProd x374940) x374940.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d376905
      · exact d383586) _ _ _ _ _ _ _ _ (by norm_num) c374940
  have d374269 : ∀ X, Inv P X 8193 8192 2 [] q374269 (succProd x374269) x374269.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d374940
      · exact d393381
      · exact d400958) _ _ _ _ _ _ _ _ (by norm_num) c374269
  have d366683 : ∀ X, Inv P X 1048577 1048576 3 [] q366683 (succProd x366683) x366683.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c366683
  have d364338 : ∀ X, Inv P X 16385 16384 2 [] q364338 (succProd x364338) x364338.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d366683) _ _ _ _ _ _ _ _ (by norm_num) c364338
  have d357761 : ∀ X, Inv P X 131073 131072 3 [] q357761 (succProd x357761) x357761.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c357761
  have d349916 : ∀ X, Inv P X 262145 262144 3 [] q349916 (succProd x349916) x349916.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c349916
  have d339505 : ∀ X, Inv P X 2097153 2097152 3 [] q339505 (succProd x339505) x339505.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c339505
  have d330383 : ∀ X, Inv P X 2097153 2097152 3 [] q330383 (succProd x330383) x330383.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c330383
  have d330331 : ∀ X, Inv P X 524289 524288 3 [] q330331 (succProd x330331) x330331.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d330383
      · exact d339505) _ _ _ _ _ _ _ _ (by norm_num) c330331
  have d315098 : ∀ X, Inv P X 1073741825 1073741824 4 [] q315098 (succProd x315098) x315098.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c315098
  have d305812 : ∀ X, Inv P X 2147483649 2147483648 5 [] q305812 (succProd x305812) x305812.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c305812
  have d299959 : ∀ X, Inv P X 1073741825 1073741824 4 [] q299959 (succProd x299959) x299959.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d305812) _ _ _ _ _ _ _ _ (by norm_num) c299959
  have d299940 : ∀ X, Inv P X 33554433 33554432 4 [] q299940 (succProd x299940) x299940.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d299959
      · exact d315098) _ _ _ _ _ _ _ _ (by norm_num) c299940
  have d294945 : ∀ X, Inv P X 67108865 67108864 4 [] q294945 (succProd x294945) x294945.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c294945
  have d283293 : ∀ X, Inv P X 1073741825 1073741824 4 [] q283293 (succProd x283293) x283293.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c283293
  have d271942 : ∀ X, Inv P X 1073741825 1073741824 4 [] q271942 (succProd x271942) x271942.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c271942
  have d271900 : ∀ X, Inv P X 524289 524288 3 [] q271900 (succProd x271900) x271900.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d271942
      · exact d283293
      · exact d294945
      · exact d299940) _ _ _ _ _ _ _ _ (by norm_num) c271900
  have d262332 : ∀ X, Inv P X 2097153 2097152 3 [] q262332 (succProd x262332) x262332.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c262332
  have d253253 : ∀ X, Inv P X 2097153 2097152 3 [] q253253 (succProd x253253) x253253.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c253253
  have d246958 : ∀ X, Inv P X 2097153 2097152 3 [] q246958 (succProd x246958) x246958.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c246958
  have d237899 : ∀ X, Inv P X 8388609 8388608 4 [] q237899 (succProd x237899) x237899.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c237899
  have d233107 : ∀ X, Inv P X 134217729 134217728 4 [] q233107 (succProd x233107) x233107.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c233107
  have d233073 : ∀ X, Inv P X 524289 524288 3 [] q233073 (succProd x233073) x233073.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d233107
      · exact d237899
      · exact d246958
      · exact d253253
      · exact d262332) _ _ _ _ _ _ _ _ (by norm_num) c233073
  have d227444 : ∀ X, Inv P X 262145 262144 3 [] q227444 (succProd x227444) x227444.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d233073) _ _ _ _ _ _ _ _ (by norm_num) c227444
  have d221939 : ∀ X, Inv P X 524289 524288 3 [] q221939 (succProd x221939) x221939.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c221939
  have d208116 : ∀ X, Inv P X 4194305 4194304 3 [] q208116 (succProd x208116) x208116.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c208116
  have d206715 : ∀ X, Inv P X 1048577 1048576 3 [] q206715 (succProd x206715) x206715.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d208116) _ _ _ _ _ _ _ _ (by norm_num) c206715
  have d196060 : ∀ X, Inv P X 2097153 2097152 3 [] q196060 (succProd x196060) x196060.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c196060
  have d196050 : ∀ X, Inv P X 524289 524288 3 [] q196050 (succProd x196050) x196050.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d196060
      · exact d206715) _ _ _ _ _ _ _ _ (by norm_num) c196050
  have d193812 : ∀ X, Inv P X 262145 262144 3 [] q193812 (succProd x193812) x193812.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d196050
      · exact d221939) _ _ _ _ _ _ _ _ (by norm_num) c193812
  have d191264 : ∀ X, Inv P X 131073 131072 3 [] q191264 (succProd x191264) x191264.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d193812
      · exact d227444
      · exact d271900
      · exact d330331
      · exact d349916) _ _ _ _ _ _ _ _ (by norm_num) c191264
  have d180780 : ∀ X, Inv P X 262145 262144 3 [] q180780 (succProd x180780) x180780.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c180780
  have d180769 : ∀ X, Inv P X 65537 65536 3 [] q180769 (succProd x180769) x180769.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d180780
      · exact d191264
      · exact d357761) _ _ _ _ _ _ _ _ (by norm_num) c180769
  have d180736 : ∀ X, Inv P X 1025 1024 2 [] q180736 (succProd x180736) x180736.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d180769
      · exact d364338
      · exact d374269
      · exact d407959) _ _ _ _ _ _ _ _ (by norm_num) c180736
  have d165580 : ∀ X, Inv P X 262145 262144 3 [] q165580 (succProd x165580) x165580.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c165580
  have d159276 : ∀ X, Inv P X 524289 524288 3 [] q159276 (succProd x159276) x159276.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c159276
  have d152690 : ∀ X, Inv P X 262145 262144 3 [] q152690 (succProd x152690) x152690.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c152690
  have d147000 : ∀ X, Inv P X 1048577 1048576 3 [] q147000 (succProd x147000) x147000.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c147000
  have d146056 : ∀ X, Inv P X 1025 1024 2 [] q146056 (succProd x146056) x146056.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d147000
      · exact d152690
      · exact d159276
      · exact d165580) _ _ _ _ _ _ _ _ (by norm_num) c146056
  have d129343 : ∀ X, Inv P X 262145 262144 3 [] q129343 (succProd x129343) x129343.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c129343
  have d121066 : ∀ X, Inv P X 131073 131072 3 [] q121066 (succProd x121066) x121066.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d129343) _ _ _ _ _ _ _ _ (by norm_num) c121066
  have d106382 : ∀ X, Inv P X 524289 524288 3 [] q106382 (succProd x106382) x106382.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c106382
  have d99577 : ∀ X, Inv P X 524289 524288 3 [] q99577 (succProd x99577) x99577.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c99577
  have d92505 : ∀ X, Inv P X 33554433 33554432 4 [] q92505 (succProd x92505) x92505.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c92505
  have d81821 : ∀ X, Inv P X 8388609 8388608 4 [] q81821 (succProd x81821) x81821.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c81821
  have d75355 : ∀ X, Inv P X 4194305 4194304 3 [] q75355 (succProd x75355) x75355.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d81821) _ _ _ _ _ _ _ _ (by norm_num) c75355
  have d73695 : ∀ X, Inv P X 262145 262144 3 [] q73695 (succProd x73695) x73695.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d75355
      · exact d92505
      · exact d99577) _ _ _ _ _ _ _ _ (by norm_num) c73695
  have d73233 : ∀ X, Inv P X 131073 131072 3 [] q73233 (succProd x73233) x73233.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d73695
      · exact d106382) _ _ _ _ _ _ _ _ (by norm_num) c73233
  have d61495 : ∀ X, Inv P X 33554433 33554432 4 [] q61495 (succProd x61495) x61495.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c61495
  have d57025 : ∀ X, Inv P X 16777217 16777216 4 [] q57025 (succProd x57025) x57025.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d61495) _ _ _ _ _ _ _ _ (by norm_num) c57025
  have d44751 : ∀ X, Inv P X 4194305 4194304 3 [] q44751 (succProd x44751) x44751.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d57025) _ _ _ _ _ _ _ _ (by norm_num) c44751
  have d32449 : ∀ X, Inv P X 524289 524288 3 [] q32449 (succProd x32449) x32449.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c32449
  have d32189 : ∀ X, Inv P X 65537 65536 3 [] q32189 (succProd x32189) x32189.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d32449
      · exact d44751
      · exact d73233
      · exact d121066) _ _ _ _ _ _ _ _ (by norm_num) c32189
  have d26281 : ∀ X, Inv P X 262145 262144 3 [] q26281 (succProd x26281) x26281.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c26281
  have d13686 : ∀ X, Inv P X 262145 262144 3 [] q13686 (succProd x13686) x13686.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c13686
  have d11970 : ∀ X, Inv P X 32769 32768 3 [] q11970 (succProd x11970) x11970.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d13686) _ _ _ _ _ _ _ _ (by norm_num) c11970
  have d7029 : ∀ X, Inv P X 131073 131072 3 [] q7029 (succProd x7029) x7029.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c7029
  have d4144 : ∀ X, Inv P X 257 256 2 [547] q4144 (succProd x4144) x4144.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d7029
      · exact d11970) _ _ _ _ _ _ _ _ (by norm_num) c4144
  have d138 : ∀ X, Inv P X 32769 32768 3 [] q138 (succProd x138) x138.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c138
  have d9 : ∀ X, Inv P X 33 32 1 [137, 547] q9 (succProd x9) x9.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d138
      · exact d4144
      · exact d26281
      · exact d32189
      · exact d146056
      · exact d180736
      · exact d466123
      · exact d476409
      · exact d625976
      · exact d630114) _ _ _ _ _ _ _ _ (by norm_num) c9
  have d0 : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d9) _ _ _ _ _ _ _ _ (by norm_num) c0
  exact d0

theorem impossible_balance {m : ℕ} {P : Finset ℕ}
    (hm : 64 ≤ m) (hcls : m % 4 = 2) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^7)*(∏ p ∈ P,(p+1)) = 2^(m+1)*3^7*(∏ p ∈ P,p)) : False := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h5P := S2 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 7 * 3 = 3 ^ 8 := by norm_num
      rw [e8]
      exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 7 : ℕ) = 2188 := by norm_num
  have e2 : (3 ^ 7 : ℕ) = 2187 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc5 := S4 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)


end OMA.P_Erdos1052_z3_e7_even_c1


namespace X1BlockFour
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (five_dvd_two_pow_add_one)

theorem seed_of_balance
    (exclude : ∀ {a : ℕ} {P : Finset ℕ}, 64 ≤ a → a % 4 = 2 →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
      (2^a+1)*(1+3^7)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^7*(∏ p ∈ P,p) → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  refine ⟨63,?_⟩
  intro a ha h4 _ _ _ Q hQ heq
  let G : Finset ℕ := {5,7,11,23,137,547}
  have dis : Disjoint G Q := Finset.disjoint_left.mpr (by
    intro p hg hq
    exact (hQ p hq).2.1 (by
      simp only [G,mem_insert,mem_singleton] at hg ⊢
      tauto))
  have gprops : ∀ p ∈ G, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    simp only [G,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have pr (p : ℕ) (hp : p ∈ G ∪ Q) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    rcases mem_union.mp hp with hg | hq
    · exact gprops p hg
    · obtain ⟨prime,bad,_⟩ := hQ p hq
      simp only [mem_insert,mem_singleton,not_or] at bad
      exact ⟨prime,bad.1,bad.2.1⟩
  have e5 := Nat.div_mul_cancel (five_dvd_two_pow_add_one h4)
  apply False.elim
  apply exclude (P := G ∪ Q) (by omega) h4 (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩)
    (fun hp => (pr 3 hp).2.2 rfl)
  rw [prod_union (f := fun p : ℕ => p+1) dis, prod_union (f := fun p : ℕ => p) dis]
  have gx : (∏ p ∈ G,(p+1)) = 1045426176 := by decide
  have gy : (∏ p ∈ G,p) = 663584845 := by decide
  rw [gx,gy,← e5]
  nlinarith only [heq]

end X1BlockFour

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1 := X1BlockFour.seed_of_balance OMA.P_Erdos1052_z3_e7_even_c1.impossible_balance
