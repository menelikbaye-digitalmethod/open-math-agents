import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
For the branch containing 887, the balance is incompatible with an exponent at least 256.
The search starts with the required primes and the primes forced by divisibility of their successors.

The window search and its soundness proof are adapted from @PastaPastaPasta's proof
of the branch containing 257, following @Saevarl's search (PR #58439), adapted from
@aroth01. The balance with the peeled primes restored is from @Raimo33's reduction.
-/

namespace OMA.Erdos1052.H2Search887

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

-- Section 1. Boolean bounds and candidate generation.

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
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 7)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

/-- The numbers known not to be simple primes: 3, 17 and the excluded primes of this part. -/
def BADL : List ℕ := [3, 17, 47, 103, 257, 73]

def isBad (v : ℕ) : Bool := memB v BADL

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
def isClosed (y : ℕ) : Bool := Nat.beq y 547

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 7)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 2187) Pi) (Nat.mul 2188 S)

/-- `ledgerGo S k r` returns the least `t` in `[r, r + k)` with `3 ^ 7 ∣ 3 ^ (t + 1) * S`,
or `r + k` if there is none. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 7)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 6 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi)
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
            (genZ (advN N) OQ S 7 1 (Nat.mul 2 (advP PN (advN N))) []))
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
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 7) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 2187 * Pi) (2188 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0) r (ledgerGo S k (r + 1)) := rfl
theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 256 + 1) * 2188 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 256 * 2187 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl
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
  hb : ∀ v ∈ BADL, v ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1)
  hm : 256 ≤ m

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
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0))) = true := by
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
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2 :=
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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 :=
  beq_false_iff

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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 7 ∣ 3 ^ a * s) :
    3 ^ 7 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 7 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 7 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 6 0 c h ?_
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
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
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
    ¬ 3 ^ 7 ∣ 3 ^ j * w * S →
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
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0)) = true := by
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
    p ∈ genZ N OQ S 7 1 (2 * PN) [] := by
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
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 p hp (e ▸ hcp)), fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 7 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 7 ≤ j)).trans hjdvd).trans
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
  have hled : ¬ 3 ^ 7 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 7 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN'
  rwa [Nat.add_sub_cancel] at hmem

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false := by
  unfold isBad
  by_contra h
  rw [Bool.not_eq_false, memB_iff] at h
  exact C.hb p h hp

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
    (h : (2 ^ 256 + 1) * 2188 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 256 * 2187 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 256 + 1) * 2188 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 256 * 2187 * Pi * ((k : ℚ) + 2) ^ E * k) := by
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
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr (fun e => C.hc547 q hqP (e ▸ (hg q).1)),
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
  have hledB : ¬ 3 ^ 7 ∣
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
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ) *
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
    Win P X N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 7 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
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
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) = true) :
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

def x0 : List ℕ := [5, 7, 11, 23, 137, 547, 61, 43, 887, 31, 37, 19]

/- The certificates describe finite parts of the search. Each cut state is a starting state for
an earlier part, so the certificates can be checked in order.
-/
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 13 (2 ^ Nat.log2 13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have window_false0 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(1994623, 1048576), (524287, 262144), (699007, 524288), (131071, 65536), (56767, 32768), (8191, 4096), (1663, 1024), (1531, 1024)] 36610943288817427292654571954418414148830009342689818668288296490106880 18313848882455086961524252720539102443046626432596376287463138662128685 → False := by
    refine chunk_sound C [] ?_ 200 3145729 2097152 3 []
        [(1994623, 1048576), (524287, 262144), (699007, 524288), (131071, 65536), (56767, 32768), (8191, 4096), (1663, 1024), (1531, 1024)] 36610943288817427292654571954418414148830009342689818668288296490106880 18313848882455086961524252720539102443046626432596376287463138662128685 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false1 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (699007, 524288), (131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024)] 18354809372000651397283183173579789548721969324890214229994373120 9181609197555170556804094167438710193879558409081002418734336595 → False := by
    refine chunk_sound C [
        (18313848882455086961524252720539102443046626432596376287463138662128685, 3145729, 36610943288817427292654571954418414148830009342689818668288296490106880, 2097152, 3, [], [(1994623, 1048576), (524287, 262144), (699007, 524288), (131071, 65536), (56767, 32768), (8191, 4096), (1663, 1024), (1531, 1024)])] ?_ 200 786433 524288 3 []
        [(524287, 262144), (699007, 524288), (131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024)] 18354809372000651397283183173579789548721969324890214229994373120 9181609197555170556804094167438710193879558409081002418734336595 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false0
  have window_false2 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(3135487, 2097152), (1994623, 1048576), (1048573, 524288), (131071, 65536), (56767, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32)] 172199941850605088603953766498171041660271659987442597420110110248069832376320 86139386958603931167391767649799441347590878823829209834888274849659716659705 → False := by
    refine chunk_sound C [] ?_ 200 3145729 2097152 3 []
        [(3135487, 2097152), (1994623, 1048576), (1048573, 524288), (131071, 65536), (56767, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32)] 172199941850605088603953766498171041660271659987442597420110110248069832376320 86139386958603931167391767649799441347590878823829209834888274849659716659705 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false3 :
      ∀ X, Inv P X 6291457 4194304 3 []
        [(4194271, 2097152), (1994623, 1048576), (1816543, 1048576), (1048573, 524288), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 418437280024295735375527014798458005334653477068038919811815230915041054099526123520 209314320634449291285040084175544692279567236816287089889906648898091777602308477895 → False := by
    refine chunk_sound C [] ?_ 200 6291457 4194304 3 []
        [(4194271, 2097152), (1994623, 1048576), (1816543, 1048576), (1048573, 524288), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 418437280024295735375527014798458005334653477068038919811815230915041054099526123520 209314320634449291285040084175544692279567236816287089889906648898091777602308477895 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false4 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(1994623, 1048576), (1816543, 1048576), (1048573, 524288), (131071, 65536), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 99763982885300651787849480147796329216286754189532514775344858634595241820160 49904815553036342021066374627568102366195993729610482939682879074359233726745 → False := by
    refine chunk_sound C [
        (209314320634449291285040084175544692279567236816287089889906648898091777602308477895, 6291457, 418437280024295735375527014798458005334653477068038919811815230915041054099526123520, 4194304, 3, [], [(4194271, 2097152), (1994623, 1048576), (1816543, 1048576), (1048573, 524288), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)])] ?_ 200 3145729 2097152 3 []
        [(1994623, 1048576), (1816543, 1048576), (1048573, 524288), (131071, 65536), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 99763982885300651787849480147796329216286754189532514775344858634595241820160 49904815553036342021066374627568102366195993729610482939682879074359233726745 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false3
  have window_false5 :
      ∀ X, Inv P X 1572865 1048576 3 []
        [(1048573, 524288), (131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 27533842076823457010870857719873383775667217346407239253344911360 13773234747446045399058578001985260039065231392082331005582947705 → False := by
    refine chunk_sound C [
        (86139386958603931167391767649799441347590878823829209834888274849659716659705, 3145729, 172199941850605088603953766498171041660271659987442597420110110248069832376320, 2097152, 3, [], [(3135487, 2097152), (1994623, 1048576), (1048573, 524288), (131071, 65536), (56767, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32)]),
        (49904815553036342021066374627568102366195993729610482939682879074359233726745, 3145729, 99763982885300651787849480147796329216286754189532514775344858634595241820160, 2097152, 3, [], [(1994623, 1048576), (1816543, 1048576), (1048573, 524288), (131071, 65536), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)])] ?_ 200 1572865 1048576 3 []
        [(1048573, 524288), (131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 27533842076823457010870857719873383775667217346407239253344911360 13773234747446045399058578001985260039065231392082331005582947705 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false2
    · exact window_false4
  have window_false6 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(3135487, 2097152), (1816543, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (15583, 8192), (1663, 1024), (127, 64), (43, 32)] 328807844059246037472627385260518758231832796850709547840121987917273304595913768960 164479098584493123826195607082537622372720931825769527874836506877393141589565352935 → False := by
    refine chunk_sound C [] ?_ 200 3145729 2097152 3 []
        [(3135487, 2097152), (1816543, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (15583, 8192), (1663, 1024), (127, 64), (43, 32)] 328807844059246037472627385260518758231832796850709547840121987917273304595913768960 164479098584493123826195607082537622372720931825769527874836506877393141589565352935 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false7 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(1816543, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (15583, 8192), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 104866561141119352863932946087026567549240436209837048599810296807793014865920 52457273330903022026943695535187236423790285791575448367298766308835961236505 → False := by
    refine chunk_sound C [] ?_ 200 3145729 2097152 3 []
        [(1816543, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (15583, 8192), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 104866561141119352863932946087026567549240436209837048599810296807793014865920 52457273330903022026943695535187236423790285791575448367298766308835961236505 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false8 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(3135487, 2097152), (2096893, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (15583, 8192), (1663, 1024), (127, 64), (43, 32)] 181007365667578675480818182912452854558894690605187404125703527091704524963840 90545117062735714941069717084890158048953937135410242353105050019401215159545 → False := by
    refine chunk_sound C [] ?_ 200 3145729 2097152 3 []
        [(3135487, 2097152), (2096893, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (15583, 8192), (1663, 1024), (127, 64), (43, 32)] 181007365667578675480818182912452854558894690605187404125703527091704524963840 90545117062735714941069717084890158048953937135410242353105050019401215159545 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false9 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(3135487, 2097152), (1994623, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (1663, 1024), (127, 64), (43, 32)] 361041635737328448002251487273568362571680763353681320766827272021764046401474396160 180603373031025099942901302301014861718078648950843383833077454184848109985177126535 → False := by
    refine chunk_sound C [] ?_ 200 3145729 2097152 3 []
        [(3135487, 2097152), (1994623, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (1663, 1024), (127, 64), (43, 32)] 361041635737328448002251487273568362571680763353681320766827272021764046401474396160 180603373031025099942901302301014861718078648950843383833077454184848109985177126535 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false10 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(3135487, 2097152), (1994623, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (56767, 32768), (1663, 1024), (127, 64), (43, 32)] 172179249755747523719487721970480321166296800579181074850148492018082004336640 86129036164947424567157838907857893425214662336534760635415089937754625526995 → False := by
    refine chunk_sound C [] ?_ 200 3145729 2097152 3 []
        [(3135487, 2097152), (1994623, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (56767, 32768), (1663, 1024), (127, 64), (43, 32)] 172179249755747523719487721970480321166296800579181074850148492018082004336640 86129036164947424567157838907857893425214662336534760635415089937754625526995 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false11 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(1689607, 1048576), (1994623, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (56767, 32768), (1531, 1024), (43, 32)] 92781550374713302062274265104219602972533910074919431206692448927148660490240 46411999924588532237780559997087869200700455778144029081581835250619689883195 → False := by
    refine chunk_sound C [] ?_ 200 3145729 2097152 3 []
        [(1689607, 1048576), (1994623, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (56767, 32768), (1531, 1024), (43, 32)] 92781550374713302062274265104219602972533910074919431206692448927148660490240 46411999924588532237780559997087869200700455778144029081581835250619689883195 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false12 :
      ∀ X, Inv P X 6291457 4194304 3 []
        [(4194271, 2097152), (1994623, 1048576), (2096893, 1048576), (524287, 262144), (56767, 32768), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 482957301577067449870418687626897032685262587091059401476045245868352336359891927040 241589102428493780061155599785098743854829394289851251289814184157464874552386551655 → False := by
    refine chunk_sound C [] ?_ 200 6291457 4194304 3 []
        [(4194271, 2097152), (1994623, 1048576), (2096893, 1048576), (524287, 262144), (56767, 32768), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 482957301577067449870418687626897032685262587091059401476045245868352336359891927040 241589102428493780061155599785098743854829394289851251289814184157464874552386551655 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false13 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(1994623, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 115146872109645595199934264546242359266462114782031160944270005824217489080320 57599783711756770142214368071376108948331997214736780548947405677283340669305 → False := by
    refine chunk_sound C [
        (241589102428493780061155599785098743854829394289851251289814184157464874552386551655, 6291457, 482957301577067449870418687626897032685262587091059401476045245868352336359891927040, 4194304, 3, [], [(4194271, 2097152), (1994623, 1048576), (2096893, 1048576), (524287, 262144), (56767, 32768), (1663, 1024), (1531, 1024), (127, 64), (43, 32)])] ?_ 200 3145729 2097152 3 []
        [(1994623, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 115146872109645595199934264546242359266462114782031160944270005824217489080320 57599783711756770142214368071376108948331997214736780548947405677283340669305 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false12
  have window_false14 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(1994623, 1048576), (1816543, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 99751994926564741988326252378942035349109757495901086667398549216101211832320 49898818825331468274465370822203026610003396080033456904442223399681963509555 → False := by
    refine chunk_sound C [] ?_ 200 3145729 2097152 3 []
        [(1994623, 1048576), (1816543, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 99751994926564741988326252378942035349109757495901086667398549216101211832320 49898818825331468274465370822203026610003396080033456904442223399681963509555 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false15 :
      ∀ X, Inv P X 1572865 1048576 3 []
        [(1048447, 524288), (524287, 262144), (131071, 65536), (56767, 32768), (15583, 8192), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 27530533522442288151464302027978768759125004713454631891207454720 13771579710001653638332065512317635426601509534705303012580358995 → False := by
    refine chunk_sound C [
        (164479098584493123826195607082537622372720931825769527874836506877393141589565352935, 3145729, 328807844059246037472627385260518758231832796850709547840121987917273304595913768960, 2097152, 3, [], [(3135487, 2097152), (1816543, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (15583, 8192), (1663, 1024), (127, 64), (43, 32)]),
        (52457273330903022026943695535187236423790285791575448367298766308835961236505, 3145729, 104866561141119352863932946087026567549240436209837048599810296807793014865920, 2097152, 3, [], [(1816543, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (15583, 8192), (1663, 1024), (1531, 1024), (127, 64), (43, 32)]),
        (90545117062735714941069717084890158048953937135410242353105050019401215159545, 3145729, 181007365667578675480818182912452854558894690605187404125703527091704524963840, 2097152, 3, [], [(3135487, 2097152), (2096893, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (15583, 8192), (1663, 1024), (127, 64), (43, 32)]),
        (180603373031025099942901302301014861718078648950843383833077454184848109985177126535, 3145729, 361041635737328448002251487273568362571680763353681320766827272021764046401474396160, 2097152, 3, [], [(3135487, 2097152), (1994623, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (1663, 1024), (127, 64), (43, 32)]),
        (86129036164947424567157838907857893425214662336534760635415089937754625526995, 3145729, 172179249755747523719487721970480321166296800579181074850148492018082004336640, 2097152, 3, [], [(3135487, 2097152), (1994623, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (56767, 32768), (1663, 1024), (127, 64), (43, 32)]),
        (46411999924588532237780559997087869200700455778144029081581835250619689883195, 3145729, 92781550374713302062274265104219602972533910074919431206692448927148660490240, 2097152, 3, [], [(1689607, 1048576), (1994623, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (56767, 32768), (1531, 1024), (43, 32)]),
        (57599783711756770142214368071376108948331997214736780548947405677283340669305, 3145729, 115146872109645595199934264546242359266462114782031160944270005824217489080320, 2097152, 3, [], [(1994623, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (1663, 1024), (1531, 1024), (127, 64), (43, 32)]),
        (49898818825331468274465370822203026610003396080033456904442223399681963509555, 3145729, 99751994926564741988326252378942035349109757495901086667398549216101211832320, 2097152, 3, [], [(1994623, 1048576), (1816543, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (1663, 1024), (1531, 1024), (127, 64), (43, 32)])] ?_ 200 1572865 1048576 3 []
        [(1048447, 524288), (524287, 262144), (131071, 65536), (56767, 32768), (15583, 8192), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 27530533522442288151464302027978768759125004713454631891207454720 13771579710001653638332065512317635426601509534705303012580358995 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false6
    · exact window_false7
    · exact window_false8
    · exact window_false9
    · exact window_false10
    · exact window_false11
    · exact window_false13
    · exact window_false14
  have window_false16 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 26258368104514757194886443608055686842957404385772715376640 13135217812633021638988013235115971934300455373238039703085 → False := by
    refine chunk_sound C [
        (13773234747446045399058578001985260039065231392082331005582947705, 1572865, 27533842076823457010870857719873383775667217346407239253344911360, 1048576, 3, [], [(1048573, 524288), (131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)]),
        (13771579710001653638332065512317635426601509534705303012580358995, 1572865, 27530533522442288151464302027978768759125004713454631891207454720, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (56767, 32768), (15583, 8192), (1663, 1024), (1531, 1024), (127, 64), (43, 32)])] ?_ 200 786433 524288 3 []
        [(524287, 262144), (131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 26258368104514757194886443608055686842957404385772715376640 13135217812633021638988013235115971934300455373238039703085 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false5
    · exact window_false15
  have window_false17 :
      ∀ X, Inv P X 393217 262144 3 []
        [(131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 50083862504033579244397055832015393911280449649377280 25053487522355163563063767049566309930058260787007955 → False := by
    refine chunk_sound C [
        (9181609197555170556804094167438710193879558409081002418734336595, 786433, 18354809372000651397283183173579789548721969324890214229994373120, 524288, 3, [], [(524287, 262144), (699007, 524288), (131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024)]),
        (13135217812633021638988013235115971934300455373238039703085, 786433, 26258368104514757194886443608055686842957404385772715376640, 524288, 3, [], [(524287, 262144), (131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)])] ?_ 200 393217 262144 3 []
        [(131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 50083862504033579244397055832015393911280449649377280 25053487522355163563063767049566309930058260787007955 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false1
    · exact window_false16
  have window_false18 :
      ∀ X, Inv P X 196609 131072 3 []
        [(195967, 131072), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (127, 64), (43, 32)] 74881243646167392405441301248843328201338250403512320 37457994440367238656628218579261324458222850147230035 → False := by
    refine chunk_sound C [] ?_ 200 196609 131072 3 []
        [(195967, 131072), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (127, 64), (43, 32)] 74881243646167392405441301248843328201338250403512320 37457994440367238656628218579261324458222850147230035 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false19 :
      ∀ X, Inv P X 98305 65536 3 []
        [(56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 382109546692150720553566404968379164972537610240 191144399007829066407243151036967063118907010605 → False := by
    refine chunk_sound C [
        (25053487522355163563063767049566309930058260787007955, 393217, 50083862504033579244397055832015393911280449649377280, 262144, 3, [], [(131071, 65536), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)]),
        (37457994440367238656628218579261324458222850147230035, 196609, 74881243646167392405441301248843328201338250403512320, 131072, 3, [], [(195967, 131072), (56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (127, 64), (43, 32)])] ?_ 200 98305 65536 3 []
        [(56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)] 382109546692150720553566404968379164972537610240 191144399007829066407243151036967063118907010605 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false17
    · exact window_false18
  have window_false20 :
      ∀ X, Inv P X 1572865 1048576 3 []
        [(1048447, 524288), (131071, 65536), (48991, 32768), (15583, 8192), (1663, 1024), (127, 64), (43, 32), (887, 512)] 45317535683008453257206834456386259707114749956076192399360 22669139332723119912985053280297874620364379232306166174605 → False := by
    refine chunk_sound C [] ?_ 200 1572865 1048576 3 []
        [(1048447, 524288), (131071, 65536), (48991, 32768), (15583, 8192), (1663, 1024), (127, 64), (43, 32), (887, 512)] 45317535683008453257206834456386259707114749956076192399360 22669139332723119912985053280297874620364379232306166174605 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false21 :
      ∀ X, Inv P X 196609 131072 3 []
        [(131071, 65536), (48991, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (887, 512)] 43223446163289408017571529018498065433015991213752320 21621635936507157646485757773447656028740011876905715 → False := by
    refine chunk_sound C [
        (22669139332723119912985053280297874620364379232306166174605, 1572865, 45317535683008453257206834456386259707114749956076192399360, 1048576, 3, [], [(1048447, 524288), (131071, 65536), (48991, 32768), (15583, 8192), (1663, 1024), (127, 64), (43, 32), (887, 512)])] ?_ 200 196609 131072 3 []
        [(131071, 65536), (48991, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (887, 512)] 43223446163289408017571529018498065433015991213752320 21621635936507157646485757773447656028740011876905715 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false20
  have window_false22 :
      ∀ X, Inv P X 49153 32768 3 []
        [(48991, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (887, 512)] 329768723779979004040310127399429820503356866560 164961249525121175900738971804958045858656849165 → False := by
    refine chunk_sound C [
        (21621635936507157646485757773447656028740011876905715, 196609, 43223446163289408017571529018498065433015991213752320, 131072, 3, [], [(131071, 65536), (48991, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (887, 512)])] ?_ 200 49153 32768 3 []
        [(48991, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (887, 512)] 329768723779979004040310127399429820503356866560 164961249525121175900738971804958045858656849165 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false21
  have window_false23 :
      ∀ X, Inv P X 6291457 4194304 3 []
        [(3405823, 2097152), (4194271, 2097152), (908287, 524288), (1048573, 524288), (48991, 32768), (16381, 8192), (487, 256), (127, 64), (43, 32)] 324099785495190526609833884150274258649403666839733823046824211959053841932463636480 162123999918276944480265296957476648012498727157678115170355222334060790375249023605 → False := by
    refine chunk_sound C [] ?_ 200 6291457 4194304 3 []
        [(3405823, 2097152), (4194271, 2097152), (908287, 524288), (1048573, 524288), (48991, 32768), (16381, 8192), (487, 256), (127, 64), (43, 32)] 324099785495190526609833884150274258649403666839733823046824211959053841932463636480 162123999918276944480265296957476648012498727157678115170355222334060790375249023605 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false24 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (699007, 524288), (131071, 65536), (48991, 32768), (16381, 8192), (1663, 1024), (487, 256), (887, 512)] 16651732886187563574886838900535009314352817222069832067254845440 8329683581789473396240277634863386319241171604582091781167423545 → False := by
    refine chunk_sound C [] ?_ 200 786433 524288 3 []
        [(524287, 262144), (699007, 524288), (131071, 65536), (48991, 32768), (16381, 8192), (1663, 1024), (487, 256), (887, 512)] 16651732886187563574886838900535009314352817222069832067254845440 8329683581789473396240277634863386319241171604582091781167423545 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false25 :
      ∀ X, Inv P X 6291457 4194304 3 []
        [(4194271, 2097152), (524287, 262144), (195967, 131072), (56767, 32768), (16381, 8192), (1663, 1024), (487, 256), (127, 64), (43, 32)] 22688065422254500012772830390670197787440475225759883608516075842437120 11349220929619900971401141881288778548991956393180433748593426672625415 → False := by
    refine chunk_sound C [] ?_ 200 6291457 4194304 3 []
        [(4194271, 2097152), (524287, 262144), (195967, 131072), (56767, 32768), (16381, 8192), (1663, 1024), (487, 256), (127, 64), (43, 32)] 22688065422254500012772830390670197787440475225759883608516075842437120 11349220929619900971401141881288778548991956393180433748593426672625415 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false26 :
      ∀ X, Inv P X 49153 32768 3 []
        [(16381, 8192), (1663, 1024), (1531, 1024), (487, 256), (127, 64), (43, 32), (887, 512)] 7075746684792228634440181234196623801712640 3539606409982609009288943659978101067687705 → False := by
    refine chunk_sound C [
        (11349220929619900971401141881288778548991956393180433748593426672625415, 6291457, 22688065422254500012772830390670197787440475225759883608516075842437120, 4194304, 3, [], [(4194271, 2097152), (524287, 262144), (195967, 131072), (56767, 32768), (16381, 8192), (1663, 1024), (487, 256), (127, 64), (43, 32)])] ?_ 200 49153 32768 3 []
        [(16381, 8192), (1663, 1024), (1531, 1024), (487, 256), (127, 64), (43, 32), (887, 512)] 7075746684792228634440181234196623801712640 3539606409982609009288943659978101067687705 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false25
  have window_false27 :
      ∀ X, Inv P X 24577 16384 2 []
        [(16381, 8192), (1663, 1024), (1531, 1024), (487, 256), (127, 64), (43, 32), (887, 512)] 7075746684792228634440181234196623801712640 3539606409982609009288943659978101067687705 → False := by
    refine chunk_sound C [
        (162123999918276944480265296957476648012498727157678115170355222334060790375249023605, 6291457, 324099785495190526609833884150274258649403666839733823046824211959053841932463636480, 4194304, 3, [], [(3405823, 2097152), (4194271, 2097152), (908287, 524288), (1048573, 524288), (48991, 32768), (16381, 8192), (487, 256), (127, 64), (43, 32)]),
        (8329683581789473396240277634863386319241171604582091781167423545, 786433, 16651732886187563574886838900535009314352817222069832067254845440, 524288, 3, [], [(524287, 262144), (699007, 524288), (131071, 65536), (48991, 32768), (16381, 8192), (1663, 1024), (487, 256), (887, 512)]),
        (3539606409982609009288943659978101067687705, 49153, 7075746684792228634440181234196623801712640, 32768, 3, [], [(16381, 8192), (1663, 1024), (1531, 1024), (487, 256), (127, 64), (43, 32), (887, 512)])] ?_ 200 24577 16384 2 []
        [(16381, 8192), (1663, 1024), (1531, 1024), (487, 256), (127, 64), (43, 32), (887, 512)] 7075746684792228634440181234196623801712640 3539606409982609009288943659978101067687705 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false23
    · exact window_false24
    · exact window_false26
  have window_false28 :
      ∀ X, Inv P X 6145 4096 2 []
        [(5503, 4096), (1663, 1024), (1531, 1024), (487, 256), (127, 64), (887, 512)] 290197613468732670843883333336946442240 145170091133988441099965484792144015565 → False := by
    refine chunk_sound C [] ?_ 200 6145 4096 2 []
        [(5503, 4096), (1663, 1024), (1531, 1024), (487, 256), (127, 64), (887, 512)] 290197613468732670843883333336946442240 145170091133988441099965484792144015565 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false29 :
      ∀ X, Inv P X 196609 131072 3 []
        [(131071, 65536), (92221, 65536), (15583, 8192), (8191, 4096), (3061, 2048), (127, 64), (43, 32)] 531207542425911481724200591059294570260293548362516398080 265726178704138743742146908299829782590307658362110333985 → False := by
    refine chunk_sound C [] ?_ 200 196609 131072 3 []
        [(131071, 65536), (92221, 65536), (15583, 8192), (8191, 4096), (3061, 2048), (127, 64), (43, 32)] 531207542425911481724200591059294570260293548362516398080 265726178704138743742146908299829782590307658362110333985 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false30 :
      ∀ X, Inv P X 24577 16384 2 []
        [(15583, 8192), (8191, 4096), (3547, 2048), (3061, 2048), (127, 64), (13, 8), (43, 32)] 43946042366712947203088203576216083351333765120 21983553876369039744299477442634602274994997835 → False := by
    refine chunk_sound C [
        (265726178704138743742146908299829782590307658362110333985, 196609, 531207542425911481724200591059294570260293548362516398080, 131072, 3, [], [(131071, 65536), (92221, 65536), (15583, 8192), (8191, 4096), (3061, 2048), (127, 64), (43, 32)])] ?_ 200 24577 16384 2 []
        [(15583, 8192), (8191, 4096), (3547, 2048), (3061, 2048), (127, 64), (13, 8), (43, 32)] 43946042366712947203088203576216083351333765120 21983553876369039744299477442634602274994997835 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false29
  have window_false31 :
      ∀ X, Inv P X 24577 16384 2 []
        [(12241, 8192), (5503, 4096), (487, 256), (127, 64), (13, 8), (887, 512)] 40021319333893406135905388262827051947476910080 20021080290186840643242932597578703647522984855 → False := by
    refine chunk_sound C [] ?_ 200 24577 16384 2 []
        [(12241, 8192), (5503, 4096), (487, 256), (127, 64), (13, 8), (887, 512)] 40021319333893406135905388262827051947476910080 20021080290186840643242932597578703647522984855 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false32 :
      ∀ X, Inv P X 393217 262144 3 []
        [(262111, 131072), (131071, 65536), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)] 920080444810971935446817861091030350012211232037268357120 460255932937369526106082944394775125390830618047082984505 → False := by
    refine chunk_sound C [] ?_ 200 393217 262144 3 []
        [(262111, 131072), (131071, 65536), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)] 920080444810971935446817861091030350012211232037268357120 460255932937369526106082944394775125390830618047082984505 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false33 :
      ∀ X, Inv P X 196609 131072 3 []
        [(131071, 65536), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)] 3510256855126708946735814694066011285298693810421760 1755958097666139635902663163296371099995157082484455 → False := by
    refine chunk_sound C [
        (460255932937369526106082944394775125390830618047082984505, 393217, 920080444810971935446817861091030350012211232037268357120, 262144, 3, [], [(262111, 131072), (131071, 65536), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)])] ?_ 200 196609 131072 3 []
        [(131071, 65536), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)] 3510256855126708946735814694066011285298693810421760 1755958097666139635902663163296371099995157082484455 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false32
  have window_false34 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (56767, 32768), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8)] 797081044607332053953194914210957314575345000920089886720 398724174843235923053873508480921058186080338287600691545 → False := by
    refine chunk_sound C [] ?_ 200 786433 524288 3 []
        [(524287, 262144), (56767, 32768), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8)] 797081044607332053953194914210957314575345000920089886720 398724174843235923053873508480921058186080338287600691545 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false35 :
      ∀ X, Inv P X 98305 65536 3 []
        [(56767, 32768), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8)] 1520311440672554119020833805486597661162080766525440 760507460309402909196439180221750793336627340154535 → False := by
    refine chunk_sound C [
        (398724174843235923053873508480921058186080338287600691545, 786433, 797081044607332053953194914210957314575345000920089886720, 524288, 3, [], [(524287, 262144), (56767, 32768), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8)])] ?_ 200 98305 65536 3 []
        [(56767, 32768), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8)] 1520311440672554119020833805486597661162080766525440 760507460309402909196439180221750793336627340154535 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false34
  have window_false36 :
      ∀ X, Inv P X 12289 8192 2 []
        [(8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)] 26781134453786536764036672165420618326558638080 13396999318431534327979973932421138924667982105 → False := by
    refine chunk_sound C [
        (1755958097666139635902663163296371099995157082484455, 196609, 3510256855126708946735814694066011285298693810421760, 131072, 3, [], [(131071, 65536), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)]),
        (760507460309402909196439180221750793336627340154535, 98305, 1520311440672554119020833805486597661162080766525440, 65536, 3, [], [(56767, 32768), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8)])] ?_ 200 12289 8192 2 []
        [(8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)] 26781134453786536764036672165420618326558638080 13396999318431534327979973932421138924667982105 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false33
    · exact window_false35
  have window_false37 :
      ∀ X, Inv P X 6145 4096 2 []
        [(5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)] 3269181451878239351078695332692946573066240 1635575548581557114879742880285818450087655 → False := by
    refine chunk_sound C [
        (20021080290186840643242932597578703647522984855, 24577, 40021319333893406135905388262827051947476910080, 16384, 2, [], [(12241, 8192), (5503, 4096), (487, 256), (127, 64), (13, 8), (887, 512)]),
        (13396999318431534327979973932421138924667982105, 12289, 26781134453786536764036672165420618326558638080, 8192, 2, [], [(8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)])] ?_ 200 6145 4096 2 []
        [(5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)] 3269181451878239351078695332692946573066240 1635575548581557114879742880285818450087655 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false31
    · exact window_false36
  have window_false38 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (405157, 262144), (524221, 262144), (131071, 65536), (24481, 16384), (127, 64), (43, 32), (887, 512)] 86943108330893237796525995479407029648752058459674074905724781416832338350246461440 43491446844430054926829436941981552619352929978079357176002395178777384424588184295 → False := by
    refine chunk_sound C [] ?_ 200 786433 524288 3 []
        [(524287, 262144), (405157, 262144), (524221, 262144), (131071, 65536), (24481, 16384), (127, 64), (43, 32), (887, 512)] 86943108330893237796525995479407029648752058459674074905724781416832338350246461440 43491446844430054926829436941981552619352929978079357176002395178777384424588184295 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false39 :
      ∀ X, Inv P X 1572865 1048576 3 []
        [(908287, 524288), (1048573, 524288), (524221, 262144), (131071, 65536), (15583, 8192), (24481, 16384), (127, 64), (13, 8), (43, 32)] 204377652026937376581458752240550361214455499869028946976642423947281320175951388249948160 102235630122565183723241233083772196178608031558524613127998180189795746055634287811199185 → False := by
    refine chunk_sound C [] ?_ 200 1572865 1048576 3 []
        [(908287, 524288), (1048573, 524288), (524221, 262144), (131071, 65536), (15583, 8192), (24481, 16384), (127, 64), (13, 8), (43, 32)] 204377652026937376581458752240550361214455499869028946976642423947281320175951388249948160 102235630122565183723241233083772196178608031558524613127998180189795746055634287811199185 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false40 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (524221, 262144), (131071, 65536), (15583, 8192), (24481, 16384), (127, 64), (13, 8), (43, 32), (887, 512)] 214590624721449996782800772734111210068052607771965689695686081520869237063680 107344675877326702801209005254707564275954580515897188438068193758906755713435 → False := by
    refine chunk_sound C [
        (102235630122565183723241233083772196178608031558524613127998180189795746055634287811199185, 1572865, 204377652026937376581458752240550361214455499869028946976642423947281320175951388249948160, 1048576, 3, [], [(908287, 524288), (1048573, 524288), (524221, 262144), (131071, 65536), (15583, 8192), (24481, 16384), (127, 64), (13, 8), (43, 32)])] ?_ 200 786433 524288 3 []
        [(524287, 262144), (524221, 262144), (131071, 65536), (15583, 8192), (24481, 16384), (127, 64), (13, 8), (43, 32), (887, 512)] 214590624721449996782800772734111210068052607771965689695686081520869237063680 107344675877326702801209005254707564275954580515897188438068193758906755713435 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false39
  have window_false41 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (699007, 524288), (524221, 262144), (131071, 65536), (15583, 8192), (24481, 16384), (13, 8), (887, 512)] 150000563405291319351152002547325608727249317253466192822802136471739763661408829440 75034679850982506544964703136077370381842183462675745998528733914832134590981059045 → False := by
    refine chunk_sound C [] ?_ 200 786433 524288 3 []
        [(524287, 262144), (699007, 524288), (524221, 262144), (131071, 65536), (15583, 8192), (24481, 16384), (13, 8), (887, 512)] 150000563405291319351152002547325608727249317253466192822802136471739763661408829440 75034679850982506544964703136077370381842183462675745998528733914832134590981059045 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false42 :
      ∀ X, Inv P X 393217 262144 3 []
        [(262111, 131072), (131071, 65536), (15583, 8192), (24481, 16384), (127, 64), (13, 8), (43, 32), (887, 512)] 780774432734295613320802212400424904154404291537142794477769850880 390568312396338159166874144917972327057134634783507722950062376905 → False := by
    refine chunk_sound C [
        (43491446844430054926829436941981552619352929978079357176002395178777384424588184295, 786433, 86943108330893237796525995479407029648752058459674074905724781416832338350246461440, 524288, 3, [], [(524287, 262144), (405157, 262144), (524221, 262144), (131071, 65536), (24481, 16384), (127, 64), (43, 32), (887, 512)]),
        (107344675877326702801209005254707564275954580515897188438068193758906755713435, 786433, 214590624721449996782800772734111210068052607771965689695686081520869237063680, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (15583, 8192), (24481, 16384), (127, 64), (13, 8), (43, 32), (887, 512)]),
        (75034679850982506544964703136077370381842183462675745998528733914832134590981059045, 786433, 150000563405291319351152002547325608727249317253466192822802136471739763661408829440, 524288, 3, [], [(524287, 262144), (699007, 524288), (524221, 262144), (131071, 65536), (15583, 8192), (24481, 16384), (13, 8), (887, 512)])] ?_ 200 393217 262144 3 []
        [(262111, 131072), (131071, 65536), (15583, 8192), (24481, 16384), (127, 64), (13, 8), (43, 32), (887, 512)] 780774432734295613320802212400424904154404291537142794477769850880 390568312396338159166874144917972327057134634783507722950062376905 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false38
    · exact window_false40
    · exact window_false41
  have window_false43 :
      ∀ X, Inv P X 12582913 8388608 4 []
        [(12534271, 8388608), (1048447, 524288), (1048573, 524288), (131071, 65536), (152563, 131072), (15583, 8192), (127, 64), (13, 8)] 3283263653470056859756358850789768852040801934579304172510316267048631182465154613688401920 1642382464665947954241223718012133783279180946182456996052224543009580011962461098617896255 → False := by
    refine chunk_sound C [] ?_ 200 12582913 8388608 4 []
        [(12534271, 8388608), (1048447, 524288), (1048573, 524288), (131071, 65536), (152563, 131072), (15583, 8192), (127, 64), (13, 8)] 3283263653470056859756358850789768852040801934579304172510316267048631182465154613688401920 1642382464665947954241223718012133783279180946182456996052224543009580011962461098617896255 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false44 :
      ∀ X, Inv P X 1572865 1048576 3 []
        [(1048447, 524288), (1048573, 524288), (131071, 65536), (152563, 131072), (15583, 8192), (24481, 16384), (127, 64), (13, 8)] 261942907691013635235964150992556157393169857378179137369152055025503769382470287360 131031351138486470752166098691510163078425617746932150745123074410117669544759411905 → False := by
    refine chunk_sound C [
        (1642382464665947954241223718012133783279180946182456996052224543009580011962461098617896255, 12582913, 3283263653470056859756358850789768852040801934579304172510316267048631182465154613688401920, 8388608, 4, [], [(12534271, 8388608), (1048447, 524288), (1048573, 524288), (131071, 65536), (152563, 131072), (15583, 8192), (127, 64), (13, 8)])] ?_ 200 1572865 1048576 3 []
        [(1048447, 524288), (1048573, 524288), (131071, 65536), (152563, 131072), (15583, 8192), (24481, 16384), (127, 64), (13, 8)] 261942907691013635235964150992556157393169857378179137369152055025503769382470287360 131031351138486470752166098691510163078425617746932150745123074410117669544759411905 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false43
  have window_false45 :
      ∀ X, Inv P X 196609 131072 3 []
        [(131071, 65536), (152563, 131072), (15583, 8192), (24481, 16384), (8191, 4096), (127, 64), (13, 8)] 454454853481241133373042320583027198592252687149282189662077583360 227332212093817270457843509700549050336756684330212347961094217365 → False := by
    refine chunk_sound C [
        (131031351138486470752166098691510163078425617746932150745123074410117669544759411905, 1572865, 261942907691013635235964150992556157393169857378179137369152055025503769382470287360, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (131071, 65536), (152563, 131072), (15583, 8192), (24481, 16384), (127, 64), (13, 8)])] ?_ 200 196609 131072 3 []
        [(131071, 65536), (152563, 131072), (15583, 8192), (24481, 16384), (8191, 4096), (127, 64), (13, 8)] 454454853481241133373042320583027198592252687149282189662077583360 227332212093817270457843509700549050336756684330212347961094217365 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false44
  have window_false46 :
      ∀ X, Inv P X 24577 16384 2 []
        [(15583, 8192), (24481, 16384), (8191, 4096), (127, 64), (13, 8), (43, 32), (887, 512)] 22726300921906879259975098626353248607205765121226833920 11368551800258302558402731205224431715606256800927822505 → False := by
    refine chunk_sound C [
        (390568312396338159166874144917972327057134634783507722950062376905, 393217, 780774432734295613320802212400424904154404291537142794477769850880, 262144, 3, [], [(262111, 131072), (131071, 65536), (15583, 8192), (24481, 16384), (127, 64), (13, 8), (43, 32), (887, 512)]),
        (227332212093817270457843509700549050336756684330212347961094217365, 196609, 454454853481241133373042320583027198592252687149282189662077583360, 131072, 3, [], [(131071, 65536), (152563, 131072), (15583, 8192), (24481, 16384), (8191, 4096), (127, 64), (13, 8)])] ?_ 200 24577 16384 2 []
        [(15583, 8192), (24481, 16384), (8191, 4096), (127, 64), (13, 8), (43, 32), (887, 512)] 22726300921906879259975098626353248607205765121226833920 11368551800258302558402731205224431715606256800927822505 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false42
    · exact window_false45
  have window_false47 :
      ∀ X, Inv P X 24577 16384 2 []
        [(24481, 16384), (16381, 8192), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)] 23890032193447028749801852264946029176286245137059676160 11950731376502037746852027200974229348222171125970523035 → False := by
    refine chunk_sound C [] ?_ 200 24577 16384 2 []
        [(24481, 16384), (16381, 8192), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)] 23890032193447028749801852264946029176286245137059676160 11950731376502037746852027200974229348222171125970523035 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false48 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (783421, 524288), (131071, 65536), (101293, 65536), (56767, 32768), (16381, 8192), (127, 64), (43, 32)] 5993243739828477260986379224768090627458533362764401793760063603309398620312216870584320 2997996435661180553719995468061666169803775809308736589603939525857200553949262833567365 → False := by
    refine chunk_sound C [] ?_ 200 786433 524288 3 []
        [(524287, 262144), (783421, 524288), (131071, 65536), (101293, 65536), (56767, 32768), (16381, 8192), (127, 64), (43, 32)] 5993243739828477260986379224768090627458533362764401793760063603309398620312216870584320 2997996435661180553719995468061666169803775809308736589603939525857200553949262833567365 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false49 :
      ∀ X, Inv P X 24577 16384 2 []
        [(16381, 8192), (12241, 8192), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)] 975820284022834276194830988683360394423913288826880 488163529941670591350517838363393217116219563170235 → False := by
    refine chunk_sound C [
        (2997996435661180553719995468061666169803775809308736589603939525857200553949262833567365, 786433, 5993243739828477260986379224768090627458533362764401793760063603309398620312216870584320, 524288, 3, [], [(524287, 262144), (783421, 524288), (131071, 65536), (101293, 65536), (56767, 32768), (16381, 8192), (127, 64), (43, 32)])] ?_ 200 24577 16384 2 []
        [(16381, 8192), (12241, 8192), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)] 975820284022834276194830988683360394423913288826880 488163529941670591350517838363393217116219563170235 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false48
  have window_false50 :
      ∀ X, Inv P X 6145 4096 2 []
        [(6121, 4096), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)] 593964653320901044890751332247991746560 297215255057524462089722493237473823385 → False := by
    refine chunk_sound C [
        (11368551800258302558402731205224431715606256800927822505, 24577, 22726300921906879259975098626353248607205765121226833920, 16384, 2, [], [(15583, 8192), (24481, 16384), (8191, 4096), (127, 64), (13, 8), (43, 32), (887, 512)]),
        (11950731376502037746852027200974229348222171125970523035, 24577, 23890032193447028749801852264946029176286245137059676160, 16384, 2, [], [(24481, 16384), (16381, 8192), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)]),
        (488163529941670591350517838363393217116219563170235, 24577, 975820284022834276194830988683360394423913288826880, 16384, 2, [], [(16381, 8192), (12241, 8192), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)])] ?_ 200 6145 4096 2 []
        [(6121, 4096), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)] 593964653320901044890751332247991746560 297215255057524462089722493237473823385 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false46
    · exact window_false47
    · exact window_false49
  have window_false51 :
      ∀ X, Inv P X 6145 4096 2 []
        [(3301, 2048), (3061, 2048), (487, 256), (43, 32), (887, 512)] 320364469987849599841434318700239912960 160285501869774260636852466946071081685 → False := by
    refine chunk_sound C [] ?_ 200 6145 4096 2 []
        [(3301, 2048), (3061, 2048), (487, 256), (43, 32), (887, 512)] 320364469987849599841434318700239912960 160285501869774260636852466946071081685 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false52 :
      ∀ X, Inv P X 3073 2048 2 []
        [(3061, 2048), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)] 97021341607465051435928018988564480 48556650066578085621585115706171185 → False := by
    refine chunk_sound C [
        (21983553876369039744299477442634602274994997835, 24577, 43946042366712947203088203576216083351333765120, 16384, 2, [], [(15583, 8192), (8191, 4096), (3547, 2048), (3061, 2048), (127, 64), (13, 8), (43, 32)]),
        (1635575548581557114879742880285818450087655, 6145, 3269181451878239351078695332692946573066240, 4096, 2, [], [(5503, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8), (887, 512)]),
        (297215255057524462089722493237473823385, 6145, 593964653320901044890751332247991746560, 4096, 2, [], [(6121, 4096), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)]),
        (160285501869774260636852466946071081685, 6145, 320364469987849599841434318700239912960, 4096, 2, [], [(3301, 2048), (3061, 2048), (487, 256), (43, 32), (887, 512)])] ?_ 200 3073 2048 2 []
        [(3061, 2048), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)] 97021341607465051435928018988564480 48556650066578085621585115706171185 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false30
    · exact window_false37
    · exact window_false50
    · exact window_false51
  have window_false53 :
      ∀ X, Inv P X 24577 16384 2 []
        [(15583, 8192), (8191, 4096), (3547, 2048), (3301, 2048), (1531, 1024), (43, 32)] 47390539482327286631155208428695462843273707520 23707190900324795882369348264664103923475494235 → False := by
    refine chunk_sound C [] ?_ 200 24577 16384 2 []
        [(15583, 8192), (8191, 4096), (3547, 2048), (3301, 2048), (1531, 1024), (43, 32)] 47390539482327286631155208428695462843273707520 23707190900324795882369348264664103923475494235 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false54 :
      ∀ X, Inv P X 6145 4096 2 []
        [(5503, 4096), (3301, 2048), (1531, 1024), (487, 256), (887, 512)] 575860889227016393705830989590503096320 288157829725373327763671716956625012255 → False := by
    refine chunk_sound C [] ?_ 200 6145 4096 2 []
        [(5503, 4096), (3301, 2048), (1531, 1024), (487, 256), (887, 512)] 575860889227016393705830989590503096320 288157829725373327763671716956625012255 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false55 :
      ∀ X, Inv P X 3073 2048 2 []
        [(1531, 1024), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)] 31685611236925229077703467991040 15863002308584804188691641851085 → False := by
    refine chunk_sound C [
        (23707190900324795882369348264664103923475494235, 24577, 47390539482327286631155208428695462843273707520, 16384, 2, [], [(15583, 8192), (8191, 4096), (3547, 2048), (3301, 2048), (1531, 1024), (43, 32)]),
        (288157829725373327763671716956625012255, 6145, 575860889227016393705830989590503096320, 4096, 2, [], [(5503, 4096), (3301, 2048), (1531, 1024), (487, 256), (887, 512)])] ?_ 200 3073 2048 2 []
        [(1531, 1024), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)] 31685611236925229077703467991040 15863002308584804188691641851085 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false53
    · exact window_false54
  have window_false56 :
      ∀ X, Inv P X 385 256 2 [547, 887]
        [(383, 256), (127, 64), (13, 8), (61, 32), (43, 32), (887, 512)] 42382200537341668821565440 21275571533395123892252305 → False := by
    refine chunk_sound C [
        (191144399007829066407243151036967063118907010605, 98305, 382109546692150720553566404968379164972537610240, 65536, 3, [], [(56767, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (1531, 1024), (127, 64), (43, 32)]),
        (164961249525121175900738971804958045858656849165, 49153, 329768723779979004040310127399429820503356866560, 32768, 3, [], [(48991, 32768), (15583, 8192), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (887, 512)]),
        (3539606409982609009288943659978101067687705, 24577, 7075746684792228634440181234196623801712640, 16384, 2, [], [(16381, 8192), (1663, 1024), (1531, 1024), (487, 256), (127, 64), (43, 32), (887, 512)]),
        (145170091133988441099965484792144015565, 6145, 290197613468732670843883333336946442240, 4096, 2, [], [(5503, 4096), (1663, 1024), (1531, 1024), (487, 256), (127, 64), (887, 512)]),
        (48556650066578085621585115706171185, 3073, 97021341607465051435928018988564480, 2048, 2, [], [(3061, 2048), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)]),
        (15863002308584804188691641851085, 3073, 31685611236925229077703467991040, 2048, 2, [], [(1531, 1024), (487, 256), (127, 64), (13, 8), (43, 32), (887, 512)])] ?_ 200 385 256 2 [547, 887]
        [(383, 256), (127, 64), (13, 8), (61, 32), (43, 32), (887, 512)] 42382200537341668821565440 21275571533395123892252305 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false19
    · exact window_false22
    · exact window_false27
    · exact window_false28
    · exact window_false52
    · exact window_false55
  have window_false57 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (131071, 65536), (1117, 1024), (127, 64), (191, 128), (61, 32), (887, 512)] 1628077797910102668015643379152516546560 814413012405790862853903589107203936365 → False := by
    refine chunk_sound C [] ?_ 200 786433 524288 3 []
        [(524287, 262144), (131071, 65536), (1117, 1024), (127, 64), (191, 128), (61, 32), (887, 512)] 1628077797910102668015643379152516546560 814413012405790862853903589107203936365 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false58 :
      ∀ X, Inv P X 393217 262144 3 []
        [(131071, 65536), (1117, 1024), (127, 64), (191, 128), (61, 32), (887, 512)] 3105311961956219993621145971589120 1553372508579825291975394371989395 → False := by
    refine chunk_sound C [
        (814413012405790862853903589107203936365, 786433, 1628077797910102668015643379152516546560, 524288, 3, [], [(524287, 262144), (131071, 65536), (1117, 1024), (127, 64), (191, 128), (61, 32), (887, 512)])] ?_ 200 393217 262144 3 []
        [(131071, 65536), (1117, 1024), (127, 64), (191, 128), (61, 32), (887, 512)] 3105311961956219993621145971589120 1553372508579825291975394371989395 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false57
  have window_false59 :
      ∀ X, Inv P X 12289 8192 2 []
        [(9931, 8192), (3547, 2048), (1951, 1024), (127, 64), (43, 32)] 1457651291614414620376913831358627840 729167441653839464406030519862137895 → False := by
    refine chunk_sound C [] ?_ 200 12289 8192 2 []
        [(9931, 8192), (3547, 2048), (1951, 1024), (127, 64), (43, 32)] 1457651291614414620376913831358627840 729167441653839464406030519862137895 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false60 :
      ∀ X, Inv P X 393217 262144 3 []
        [(388111, 262144), (262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (13, 8), (887, 512)] 388152909957887800335096561381484675949474610080624148480 194167607523572621919380729687663636511019965961508407735 → False := by
    refine chunk_sound C [] ?_ 200 393217 262144 3 []
        [(388111, 262144), (262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (13, 8), (887, 512)] 388152909957887800335096561381484675949474610080624148480 194167607523572621919380729687663636511019965961508407735 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false61 :
      ∀ X, Inv P X 196609 131072 3 []
        [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (13, 8), (887, 512)] 3815565130970175579041668611865996735461457920 1908690800005635362974234982963067857058846535 → False := by
    refine chunk_sound C [
        (194167607523572621919380729687663636511019965961508407735, 393217, 388152909957887800335096561381484675949474610080624148480, 262144, 3, [], [(388111, 262144), (262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (13, 8), (887, 512)])] ?_ 200 196609 131072 3 []
        [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (13, 8), (887, 512)] 3815565130970175579041668611865996735461457920 1908690800005635362974234982963067857058846535 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false60
  have window_false62 :
      ∀ X, Inv P X 1572865 1048576 3 []
        [(1048447, 524288), (131071, 65536), (56767, 32768), (15607, 8192), (5503, 4096), (127, 64), (191, 128), (13, 8)] 227095935116557845667464665833616297195652540143637626880 113599914615665890173640931750785173167108821047397358215 → False := by
    refine chunk_sound C [] ?_ 200 1572865 1048576 3 []
        [(1048447, 524288), (131071, 65536), (56767, 32768), (15607, 8192), (5503, 4096), (127, 64), (191, 128), (13, 8)] 227095935116557845667464665833616297195652540143637626880 113599914615665890173640931750785173167108821047397358215 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false63 :
      ∀ X, Inv P X 393217 262144 3 []
        [(262111, 131072), (56767, 32768), (15607, 8192), (5503, 4096), (127, 64), (191, 128), (13, 8)] 433151121361842814764909106890900225058846550261760 216675674946620454589369467455793691155346522245145 → False := by
    refine chunk_sound C [] ?_ 200 393217 262144 3 []
        [(262111, 131072), (56767, 32768), (15607, 8192), (5503, 4096), (127, 64), (191, 128), (13, 8)] 433151121361842814764909106890900225058846550261760 216675674946620454589369467455793691155346522245145 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false64 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (499423, 262144), (776221, 524288), (56767, 32768), (8191, 4096), (5503, 4096), (13, 8)] 130357157982318110692185048631212328037050096224032674379939331440640 65208450270988371180488779312288829941988917847050663341015802855045 → False := by
    refine chunk_sound C [] ?_ 200 786433 524288 3 []
        [(524287, 262144), (499423, 262144), (776221, 524288), (56767, 32768), (8191, 4096), (5503, 4096), (13, 8)] 130357157982318110692185048631212328037050096224032674379939331440640 65208450270988371180488779312288829941988917847050663341015802855045 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false65 :
      ∀ X, Inv P X 393217 262144 3 []
        [(388111, 262144), (56767, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (13, 8)] 641371429060811937355170321441372650424395114741760 320834352160755600684957034934571785495430157815145 → False := by
    refine chunk_sound C [
        (65208450270988371180488779312288829941988917847050663341015802855045, 786433, 130357157982318110692185048631212328037050096224032674379939331440640, 524288, 3, [], [(524287, 262144), (499423, 262144), (776221, 524288), (56767, 32768), (8191, 4096), (5503, 4096), (13, 8)])] ?_ 200 393217 262144 3 []
        [(388111, 262144), (56767, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (13, 8)] 641371429060811937355170321441372650424395114741760 320834352160755600684957034934571785495430157815145 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false64
  have window_false66 :
      ∀ X, Inv P X 196609 131072 3 []
        [(56767, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (13, 8)] 1652542124594993036430644559924384328298004480 826656168366151953139583868879191224921298695 → False := by
    refine chunk_sound C [
        (216675674946620454589369467455793691155346522245145, 393217, 433151121361842814764909106890900225058846550261760, 262144, 3, [], [(262111, 131072), (56767, 32768), (15607, 8192), (5503, 4096), (127, 64), (191, 128), (13, 8)]),
        (320834352160755600684957034934571785495430157815145, 393217, 641371429060811937355170321441372650424395114741760, 262144, 3, [], [(388111, 262144), (56767, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (13, 8)])] ?_ 200 196609 131072 3 []
        [(56767, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (13, 8)] 1652542124594993036430644559924384328298004480 826656168366151953139583868879191224921298695 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false63
    · exact window_false65
  have window_false67 :
      ∀ X, Inv P X 49153 32768 3 []
        [(15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (13, 8), (887, 512)] 29110451743852047569592808623245214351360 14562266252684692746482707715383783270585 → False := by
    refine chunk_sound C [
        (1908690800005635362974234982963067857058846535, 196609, 3815565130970175579041668611865996735461457920, 131072, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (13, 8), (887, 512)]),
        (113599914615665890173640931750785173167108821047397358215, 1572865, 227095935116557845667464665833616297195652540143637626880, 1048576, 3, [], [(1048447, 524288), (131071, 65536), (56767, 32768), (15607, 8192), (5503, 4096), (127, 64), (191, 128), (13, 8)]),
        (826656168366151953139583868879191224921298695, 196609, 1652542124594993036430644559924384328298004480, 131072, 3, [], [(56767, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (13, 8)])] ?_ 200 49153 32768 3 []
        [(15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (13, 8), (887, 512)] 29110451743852047569592808623245214351360 14562266252684692746482707715383783270585 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false61
    · exact window_false62
    · exact window_false66
  have window_false68 :
      ∀ X, Inv P X 50331649 33554432 4 []
        [(29064703, 16777216), (4194271, 2097152), (2795521, 2097152), (1048573, 524288), (16381, 8192), (1951, 1024), (191, 128), (13, 8)] 59534645538989766045623329884821306876017656683788167979898031020237164239397106913116160 29780934293355178718596774058188857433110068606019945716622970777945027982639715006554905 → False := by
    refine chunk_sound C [] ?_ 200 50331649 33554432 4 []
        [(29064703, 16777216), (4194271, 2097152), (2795521, 2097152), (1048573, 524288), (16381, 8192), (1951, 1024), (191, 128), (13, 8)] 59534645538989766045623329884821306876017656683788167979898031020237164239397106913116160 29780934293355178718596774058188857433110068606019945716622970777945027982639715006554905 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false69 :
      ∀ X, Inv P X 6291457 4194304 3 []
        [(4194271, 2097152), (2795521, 2097152), (1048573, 524288), (56767, 32768), (16381, 8192), (1951, 1024), (191, 128), (13, 8)] 2048348592815181122973876833041936600352704664867330765862884102320022396904407040 1024642649654984560433897227788250835837203242917016757976951313692936342154940135 → False := by
    refine chunk_sound C [
        (29780934293355178718596774058188857433110068606019945716622970777945027982639715006554905, 50331649, 59534645538989766045623329884821306876017656683788167979898031020237164239397106913116160, 33554432, 4, [], [(29064703, 16777216), (4194271, 2097152), (2795521, 2097152), (1048573, 524288), (16381, 8192), (1951, 1024), (191, 128), (13, 8)])] ?_ 200 6291457 4194304 3 []
        [(4194271, 2097152), (2795521, 2097152), (1048573, 524288), (56767, 32768), (16381, 8192), (1951, 1024), (191, 128), (13, 8)] 2048348592815181122973876833041936600352704664867330765862884102320022396904407040 1024642649654984560433897227788250835837203242917016757976951313692936342154940135 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false68
  have window_false70 :
      ∀ X, Inv P X 3145729 2097152 3 []
        [(2795521, 2097152), (1048573, 524288), (131071, 65536), (56767, 32768), (16381, 8192), (1951, 1024), (191, 128), (13, 8)] 488368086956492359812114434410056524792074683012291707801230845858356920320 244295766691037503402593019809223303844029926277299859254910165245149000185 → False := by
    refine chunk_sound C [
        (1024642649654984560433897227788250835837203242917016757976951313692936342154940135, 6291457, 2048348592815181122973876833041936600352704664867330765862884102320022396904407040, 4194304, 3, [], [(4194271, 2097152), (2795521, 2097152), (1048573, 524288), (56767, 32768), (16381, 8192), (1951, 1024), (191, 128), (13, 8)])] ?_ 200 3145729 2097152 3 []
        [(2795521, 2097152), (1048573, 524288), (131071, 65536), (56767, 32768), (16381, 8192), (1951, 1024), (191, 128), (13, 8)] 488368086956492359812114434410056524792074683012291707801230845858356920320 244295766691037503402593019809223303844029926277299859254910165245149000185 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false69
  have window_false71 :
      ∀ X, Inv P X 1572865 1048576 3 []
        [(1397761, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (16381, 8192), (1951, 1024), (191, 128), (13, 8)] 166603943671675802427097420889187819163510322027596743117373440 83340194854211212661679105937528974930793351171330286453046445 → False := by
    refine chunk_sound C [] ?_ 200 1572865 1048576 3 []
        [(1397761, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (16381, 8192), (1951, 1024), (191, 128), (13, 8)] 166603943671675802427097420889187819163510322027596743117373440 83340194854211212661679105937528974930793351171330286453046445 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false72 :
      ∀ X, Inv P X 786433 524288 3 []
        [(524287, 262144), (131071, 65536), (56767, 32768), (16381, 8192), (5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8)] 119193356001719750878259260796321418927907842699684741120 59624066527976680320655037547569988668158112274795395245 → False := by
    refine chunk_sound C [
        (244295766691037503402593019809223303844029926277299859254910165245149000185, 3145729, 488368086956492359812114434410056524792074683012291707801230845858356920320, 2097152, 3, [], [(2795521, 2097152), (1048573, 524288), (131071, 65536), (56767, 32768), (16381, 8192), (1951, 1024), (191, 128), (13, 8)]),
        (83340194854211212661679105937528974930793351171330286453046445, 1572865, 166603943671675802427097420889187819163510322027596743117373440, 1048576, 3, [], [(1397761, 1048576), (524287, 262144), (131071, 65536), (56767, 32768), (16381, 8192), (1951, 1024), (191, 128), (13, 8)])] ?_ 200 786433 524288 3 []
        [(524287, 262144), (131071, 65536), (56767, 32768), (16381, 8192), (5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8)] 119193356001719750878259260796321418927907842699684741120 59624066527976680320655037547569988668158112274795395245 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false70
    · exact window_false71
  have window_false73 :
      ∀ X, Inv P X 393217 262144 3 []
        [(131071, 65536), (56767, 32768), (16381, 8192), (5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8)] 227343284610213758236425897209780538421455083274240 113724098686362012257895079503344520593030367479635 → False := by
    refine chunk_sound C [
        (59624066527976680320655037547569988668158112274795395245, 786433, 119193356001719750878259260796321418927907842699684741120, 524288, 3, [], [(524287, 262144), (131071, 65536), (56767, 32768), (16381, 8192), (5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8)])] ?_ 200 393217 262144 3 []
        [(131071, 65536), (56767, 32768), (16381, 8192), (5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8)] 227343284610213758236425897209780538421455083274240 113724098686362012257895079503344520593030367479635 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false72
  have window_false74 :
      ∀ X, Inv P X 196609 131072 3 []
        [(131071, 65536), (56767, 32768), (16381, 8192), (5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8)] 227343284610213758236425897209780538421455083274240 113724098686362012257895079503344520593030367479635 → False := by
    refine chunk_sound C [
        (113724098686362012257895079503344520593030367479635, 393217, 227343284610213758236425897209780538421455083274240, 262144, 3, [], [(131071, 65536), (56767, 32768), (16381, 8192), (5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8)])] ?_ 200 196609 131072 3 []
        [(131071, 65536), (56767, 32768), (16381, 8192), (5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8)] 227343284610213758236425897209780538421455083274240 113724098686362012257895079503344520593030367479635 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false73
  have window_false75 :
      ∀ X, Inv P X 6145 4096 2 []
        [(5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8), (887, 512)] 227673112595347860109242673397760 113912822024863539608139294790705 → False := by
    refine chunk_sound C [
        (14562266252684692746482707715383783270585, 49153, 29110451743852047569592808623245214351360, 32768, 3, [], [(15607, 8192), (8191, 4096), (5503, 4096), (127, 64), (191, 128), (13, 8), (887, 512)]),
        (113724098686362012257895079503344520593030367479635, 196609, 227343284610213758236425897209780538421455083274240, 131072, 3, [], [(131071, 65536), (56767, 32768), (16381, 8192), (5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8)])] ?_ 200 6145 4096 2 []
        [(5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8), (887, 512)] 227673112595347860109242673397760 113912822024863539608139294790705 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false67
    · exact window_false74
  have window_false76 :
      ∀ X, Inv P X 3073 2048 2 []
        [(127, 64), (191, 128), (13, 8), (61, 32), (43, 32), (887, 512)] 21191100268670834410782720 10610010869134382933211985 → False := by
    refine chunk_sound C [] ?_ 200 3073 2048 2 []
        [(127, 64), (191, 128), (13, 8), (61, 32), (43, 32), (887, 512)] 21191100268670834410782720 10610010869134382933211985 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false77 :
      ∀ X, Inv P X 3073 2048 2 []
        [(1663, 1024), (127, 64), (191, 128), (61, 32), (43, 32), (887, 512)] 35261990847068268459542446080 17644448075370478817931531055 → False := by
    refine chunk_sound C [] ?_ 200 3073 2048 2 []
        [(1663, 1024), (127, 64), (191, 128), (61, 32), (43, 32), (887, 512)] 35261990847068268459542446080 17644448075370478817931531055 (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have window_false78 :
      ∀ X, Inv P X 193 128 2 [547, 887]
        [(127, 64), (191, 128), (13, 8), (61, 32), (43, 32), (887, 512)] 21191100268670834410782720 10610010869134382933211985 → False := by
    refine chunk_sound C [
        (1553372508579825291975394371989395, 393217, 3105311961956219993621145971589120, 262144, 3, [], [(131071, 65536), (1117, 1024), (127, 64), (191, 128), (61, 32), (887, 512)]),
        (729167441653839464406030519862137895, 12289, 1457651291614414620376913831358627840, 8192, 2, [], [(9931, 8192), (3547, 2048), (1951, 1024), (127, 64), (43, 32)]),
        (113912822024863539608139294790705, 6145, 227673112595347860109242673397760, 4096, 2, [], [(5503, 4096), (1951, 1024), (127, 64), (191, 128), (13, 8), (887, 512)]),
        (10610010869134382933211985, 3073, 21191100268670834410782720, 2048, 2, [], [(127, 64), (191, 128), (13, 8), (61, 32), (43, 32), (887, 512)]),
        (17644448075370478817931531055, 3073, 35261990847068268459542446080, 2048, 2, [], [(1663, 1024), (127, 64), (191, 128), (61, 32), (43, 32), (887, 512)])] ?_ 200 193 128 2 [547, 887]
        [(127, 64), (191, 128), (13, 8), (61, 32), (43, 32), (887, 512)] 21191100268670834410782720 10610010869134382933211985 (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact window_false58
    · exact window_false59
    · exact window_false75
    · exact window_false76
    · exact window_false77
  refine chunk_sound C [
      (21275571533395123892252305, 385, 42382200537341668821565440, 256, 2, [547, 887], [(383, 256), (127, 64), (13, 8), (61, 32), (43, 32), (887, 512)]),
      (10610010869134382933211985, 193, 21191100268670834410782720, 128, 2, [547, 887], [(127, 64), (191, 128), (13, 8), (61, 32), (43, 32), (887, 512)])] ?_ 200 13 (2 ^ Nat.log2 13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod (by decide) (by decide +kernel)
  intro Pi N S PN fu F OQ h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact window_false56
  · exact window_false78

end OMA.Erdos1052.H2Search887

open OMA.Erdos1052.H2Search887 in
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow) in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  refine ⟨255, ?_⟩
  intro R hR _ _ hw he hl47 hl61 hl43 hl103 hl257 hl73 hl887
  let b := ∑ x ∈ R, (x+1).factorization 2
  change (2^(b+13)+1)*(∏ x ∈ R, (x+1)) = 2^b*10395*(∏ x ∈ R, x) at he
  change b+13 ≤ 255
  by_contra! hbig
  let D : Finset ℕ := {5,7,11,23,137,547}
  let P := D ∪ R
  have dis : Disjoint D R := by
    refine Finset.disjoint_left.mpr (fun x hx h => (hR x h).2 ?_)
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p h
    rcases Finset.mem_union.mp h with hd | hr
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact ⟨(hR p hr).1, fun e => (hR p hr).2 (e.symm ▸ (Finset.mem_insert_self 2 _))⟩
  have h3P : 3 ∉ P := fun h => (Finset.mem_union.mp h).elim (by decide) (fun hr => (hR 3 hr).2 (by decide))
  have E : (2^(b+13)+1)*(1+3^7)*(∏ p ∈ P, (p+1)) = 2^(b+13+1)*3^7*(∏ p ∈ P,p) := by
    simp only [P, Finset.prod_union dis]
    calc
      _ = ((2^(b+13)+1)*(∏ p ∈ R,(p+1)))*((1+3^7)*∏ p ∈ D,(p+1)) := by ring
      _ = _ := by
        rw [he]
        simp only [show (∏ p ∈ D,(p+1)) = 1045426176 from by dsimp [D]; decide +kernel,
          show (∏ p ∈ D,p) = 663584845 from by dsimp [D]; decide +kernel, pow_add]
        ring
  have hled : ¬ 3^7 ∣ ∏ p ∈ P,(p+1) := by
    have hpos : (∏ p ∈ P,(p+1)) ≠ 0 := (Finset.prod_pos (fun x _ => Nat.succ_pos x)).ne'
    intro h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp h
    rw [Nat.factorization_prod_apply (fun x _ => Nat.succ_ne_zero x)] at hh
    change 7 ≤ ∑ x ∈ D ∪ R, (x+1).factorization 3 at hh
    rw [Finset.sum_union dis, hw] at hh
    exact (by dsimp [D]; decide +kernel : ¬ 7 ≤ (∑ x ∈ D, (x+1).factorization 3) + 2) hh
  have hb : ∀ v ∈ BADL, v ∉ P := by
    intro v hv
    simp only [BADL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact h3P
      | exact fun h => (Finset.mem_union.mp h).elim (fun hd => by simp [D] at hd) (fun hr => (hR _ hr).2 (by decide))
      | exact fun h => (Finset.mem_union.mp h).elim (fun hd => by simp [D] at hd) (by assumption)
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, _, S8⟩ := facts hp (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have C : Ctx P (b+13) := {
    hP := hp, hz := h3P, hb := hb, E := E
    s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz)
    s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz)
    s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz)
    hc547 := h547, led := hled, hm := by omega }

  have h31 : 31 ∈ P :=
    C.s1 31 (by norm_num) (by decide) (by decide) 61 (Finset.mem_union_right _ hl61) (by decide)
  have h37 : 37 ∈ P :=
    C.s1 37 (by norm_num) (by decide) (by decide) 887 (Finset.mem_union_right _ hl887) (by decide)
  have h19 : 19 ∈ P :=
    C.s1 19 (by norm_num) (by decide) (by decide) 37 h37 (by decide)
  apply root_false C x0
  apply inv_root C _ (by decide +kernel) _ (by decide) (by decide)
  · intro x hx
    simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_right _ hl61
    · exact Finset.mem_union_right _ hl43
    · exact Finset.mem_union_right _ hl887
    · exact h31
    · exact h37
    · exact h19
  · intro p hpP hlt
    have hsmall : ∀ n : Fin 13, (n : ℕ).Prime → (n : ℕ) ≠ 2 → (n : ℕ) ≠ 3 → (n : ℕ) ∈ x0 := by
      decide +kernel
    exact hsmall ⟨p, hlt⟩ (hp p hpP).1 (hp p hpP).2 (fun h => h3P (h ▸ hpP))
