import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H1_R1

/- Finite search for the 8 modulo 16 case with 47 present and 103 absent. Search definitions and soundness proof adapted from @aroth01, with closed root 257 and a new certificate. -/
namespace OMA.BoundNo103Residue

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

end OMA.BoundNo103Residue

namespace OMA.BoundNo103Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.BoundNo103Residue (dvd17 dvd257)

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
def isBad (v : ℕ) : Bool := or (Nat.beq v 3) (Nat.beq v 103)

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
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 257)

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
  hno103 : 103 ∉ P
  hz : 3 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc257 : ∀ p ∈ P, ¬ 257 ∣ p + 1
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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 257 := by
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
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc257 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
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
  exact ⟨fun e => C.hz (e ▸ hp), fun e => C.hno103 (e ▸ hp)⟩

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
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc257 q hqP (e ▸ (hg q).1)⟩,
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

def x0 : List ℕ := [11,23,43,47,137,257,547]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d0 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (28927, 16384), (127, 64), (61, 32), (13, 8), (47, 32)] 37594706006395672958917004053375228009512960 18806099265567894916170107279167143479231435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X 65537 65536 3 [] [(28927, 16384), (8191, 4096), (127, 64), (61, 32), (13, 8), (47, 32)] 1094283529213262554924707364208640 547402610185261753855084379862635 → False := by
    refine chunk_sound C [(18806099265567894916170107279167143479231435,262145,37594706006395672958917004053375228009512960,262144,3,[],[(262111, 131072), (131071, 65536), (28927, 16384), (127, 64), (61, 32), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d0
  have d2 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (227, 128), (127, 64), (13, 8), (47, 32)] 4506831567950562053471600640 2260179426152457944664545015 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d3 : ∀ X, Inv P X 65537 65536 3 [] [(19423, 16384), (487, 256), (191, 128), (127, 64), (13, 8), (47, 32)] 44820836544446319271235773865656320 22421023229197506993206723709308195 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d4 : ∀ X, Inv P X 32769 32768 3 [] [(16381, 8192), (6007, 4096), (487, 256), (191, 128), (127, 64), (19, 16), (13, 8)] 2301136277670008983689441953217991504035840 1151132545148758316500363002187230857083265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d5 : ∀ X, Inv P X 4097 4096 2 [] [(751, 512), (487, 256), (191, 128), (127, 64), (19, 16), (13, 8)] 2854010390820061190914226257920 1428204392364470132337563883245 → False := by
    refine chunk_sound C [(1151132545148758316500363002187230857083265,32769,2301136277670008983689441953217991504035840,32768,3,[],[(16381, 8192), (6007, 4096), (487, 256), (191, 128), (127, 64), (19, 16), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d4
  have d6 : ∀ X, Inv P X 32769 32768 3 [] [(19423, 16384), (15607, 8192), (8191, 4096), (751, 512), (191, 128), (127, 64), (13, 8)] 17238322047315478108289658545385085652340572160 8623429756818276533902352495826429519960400445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d7 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1951, 1024), (751, 512), (607, 512), (191, 128), (127, 64), (13, 8)] 56860289191726193183157438539869716480 28447512018650597890033312595998944245 → False := by
    refine chunk_sound C [(8623429756818276533902352495826429519960400445,32769,17238322047315478108289658545385085652340572160,32768,3,[],[(19423, 16384), (15607, 8192), (8191, 4096), (751, 512), (191, 128), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d6
  have d8 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (16381, 8192), (1663, 1024), (751, 512), (607, 512), (191, 128), (127, 64), (61, 32)] 436534424193325862993258858290279821648951150630666240 218367217254596359300940858287561709989132058080567235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d9 : ∀ X, Inv P X 262145 262144 3 [] [(16381, 8192), (1663, 1024), (751, 512), (607, 512), (191, 128), (127, 64), (61, 32)] 794053006426567898848807020070943871467520 397209548308461395916414740397284791153985 → False := by
    refine chunk_sound C [(218367217254596359300940858287561709989132058080567235,1048577,436534424193325862993258858290279821648951150630666240,1048576,3,[],[(1048573, 524288), (16381, 8192), (1663, 1024), (751, 512), (607, 512), (191, 128), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d8
  have d10 : ∀ X, Inv P X 67108865 67108864 4 [] [(33554167, 16777216), (1048573, 524288), (388111, 262144), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (61, 32)] 3705615102585772891028034511394191406515137000611817211399281195205114378321920 1853654772462396060013466047840537397857137432635093297120184606735748587566585 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X 2097153 2097152 3 [] [(1048573, 524288), (388111, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (61, 32)] 26330386972546066038834668451818527886762983662689992102662635520 13171216980863687120895307426412599664754109277029416401584557905 → False := by
    refine chunk_sound C [(1853654772462396060013466047840537397857137432635093297120184606735748587566585,67108865,3705615102585772891028034511394191406515137000611817211399281195205114378321920,67108864,4,[],[(33554167, 16777216), (1048573, 524288), (388111, 262144), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d10
  have d12 : ∀ X, Inv P X 16777217 16777216 4 [] [(16777183, 8388608), (6152191, 4194304), (1048447, 524288), (388111, 262144), (131071, 65536), (19423, 16384), (1663, 1024), (61, 32)] 2717402688651863701921383315170675415618876656593165041910333911746529586053120 1359322691261876612181857980125439789622307975895703930388482172879544595760635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d13 : ∀ X, Inv P X 2097153 2097152 3 [] [(1048447, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (19423, 16384), (1663, 1024), (751, 512), (61, 32)] 26327223029172931854389037367865531594165864016445188265255895040 13169634283865396277456431154817080814318556370585224431672496795 → False := by
    refine chunk_sound C [(1359322691261876612181857980125439789622307975895703930388482172879544595760635,16777217,2717402688651863701921383315170675415618876656593165041910333911746529586053120,16777216,4,[],[(16777183, 8388608), (6152191, 4194304), (1048447, 524288), (388111, 262144), (131071, 65536), (19423, 16384), (1663, 1024), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d12
  have d14 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (388111, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (61, 32)] 25110661691541146393897491690446766643806716228601884180480 12561087288022566975208504726340082821848463842793412000485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d15 : ∀ X, Inv P X 2097153 2097152 3 [] [(2096893, 1048576), (776221, 524288), (131071, 65536), (19423, 16384), (1663, 1024), (751, 512), (61, 32)] 81733022497147098894182609061551537996116892051479678044622900628029440 40885214784424605295792155210491050521079955628348994555363179794610605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d16 : ∀ X, Inv P X 2097153 2097152 3 [] [(2096893, 1048576), (524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (1663, 1024), (751, 512), (191, 128), (127, 64)] 71079479246241783131563761013169514294375108169535518494561593469173760 35556003683145616487241169359286647017118521287189915460758426670043935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d17 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64)] 32331128579387932727633526836625857105964107731858599444480 16172985279430485004930076976184980912647973686255062866485 → False := by
    refine chunk_sound C [(35556003683145616487241169359286647017118521287189915460758426670043935,2097153,71079479246241783131563761013169514294375108169535518494561593469173760,2097152,3,[],[(2096893, 1048576), (524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (1663, 1024), (751, 512), (191, 128), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d16
  have d18 : ∀ X, Inv P X 33554433 33554432 4 [] [(7995391, 4194304), (573763, 524288), (1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (1663, 1024), (127, 64)] 326302291353865523262213350837423622741636763882250132985296001213658080215040 163225752496429522047369292129756017317037882009515278899997906835931808440605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d19 : ∀ X, Inv P X 2097153 2097152 3 [] [(1270531, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (751, 512), (127, 64), (61, 32)] 189499972564794001618960964637659869295997849362682631930703003918256455024640 94793371427312439788587599958986145336130759644536340006466054274401937752855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d20 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64), (61, 32)] 64699524084648623062150852564328767582055479419863040 32364677342364856897146704747714140598561916160050635 → False := by
    refine chunk_sound C [(163225752496429522047369292129756017317037882009515278899997906835931808440605,33554433,326302291353865523262213350837423622741636763882250132985296001213658080215040,33554432,4,[],[(7995391, 4194304), (573763, 524288), (1048447, 524288), (1048573, 524288), (131071, 65536), (19423, 16384), (1663, 1024), (127, 64)]), (94793371427312439788587599958986145336130759644536340006466054274401937752855,2097153,189499972564794001618960964637659869295997849362682631930703003918256455024640,2097152,3,[],[(1270531, 1048576), (2096893, 1048576), (1048573, 524288), (131071, 65536), (19423, 16384), (751, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d18
    · exact d19
  have d21 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64), (61, 32)] 123404548806473966717054085854203734554396590080 61730840822612151163669335207079596859281111605 → False := by
    refine chunk_sound C [(13171216980863687120895307426412599664754109277029416401584557905,2097153,26330386972546066038834668451818527886762983662689992102662635520,2097152,3,[],[(1048573, 524288), (388111, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (61, 32)]), (13169634283865396277456431154817080814318556370585224431672496795,2097153,26327223029172931854389037367865531594165864016445188265255895040,2097152,3,[],[(1048447, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (19423, 16384), (1663, 1024), (751, 512), (61, 32)]), (12561087288022566975208504726340082821848463842793412000485,2097153,25110661691541146393897491690446766643806716228601884180480,2097152,3,[],[(524287, 262144), (388111, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (61, 32)]), (40885214784424605295792155210491050521079955628348994555363179794610605,2097153,81733022497147098894182609061551537996116892051479678044622900628029440,2097152,3,[],[(2096893, 1048576), (776221, 524288), (131071, 65536), (19423, 16384), (1663, 1024), (751, 512), (61, 32)]), (16172985279430485004930076976184980912647973686255062866485,524289,32331128579387932727633526836625857105964107731858599444480,524288,3,[],[(524287, 262144), (499711, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64)]), (32364677342364856897146704747714140598561916160050635,524289,64699524084648623062150852564328767582055479419863040,524288,3,[],[(524287, 262144), (131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d11
    · exact d13
    · exact d14
    · exact d15
    · exact d17
    · exact d20
  have d22 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (388111, 262144), (155383, 131072), (8191, 4096), (1663, 1024), (751, 512), (61, 32)] 29768333864428935938029234686495822053384878497810937282560 14891008888883204708202600803327212648925237903767948187405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d23 : ∀ X, Inv P X 262145 262144 3 [] [(155383, 131072), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64), (61, 32)] 146294345182381827120687347994763130874636533760 73181125035590968896738655480477367219184083165 → False := by
    refine chunk_sound C [(14891008888883204708202600803327212648925237903767948187405,524289,29768333864428935938029234686495822053384878497810937282560,524288,3,[],[(524287, 262144), (388111, 262144), (155383, 131072), (8191, 4096), (1663, 1024), (751, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d22
  have d24 : ∀ X, Inv P X 131073 131072 3 [] [(19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64), (61, 32)] 941501989795486196266586958726529957232640 470972532616766112745529790778124809143755 → False := by
    refine chunk_sound C [(73181125035590968896738655480477367219184083165,262145,146294345182381827120687347994763130874636533760,262144,3,[],[(155383, 131072), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d23
  have d25 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (1663, 1024), (751, 512), (607, 512), (191, 128), (127, 64), (61, 32)] 48471066196225607303675193509397135360 24248186820612990410622961992386593685 → False := by
    refine chunk_sound C [(61730840822612151163669335207079596859281111605,262145,123404548806473966717054085854203734554396590080,262144,3,[],[(131071, 65536), (19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64), (61, 32)]), (470972532616766112745529790778124809143755,131073,941501989795486196266586958726529957232640,131072,3,[],[(19423, 16384), (8191, 4096), (1663, 1024), (751, 512), (191, 128), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d21
    · exact d24
  have d26 : ∀ X, Inv P X 1025 1024 2 [] [(751, 512), (607, 512), (191, 128), (127, 64), (61, 32), (13, 8)] 3555816224628272959171822878720 1780123339148323142359140199445 → False := by
    refine chunk_sound C [(28447512018650597890033312595998944245,8193,56860289191726193183157438539869716480,8192,2,[],[(8191, 4096), (1951, 1024), (751, 512), (607, 512), (191, 128), (127, 64), (13, 8)]), (397209548308461395916414740397284791153985,262145,794053006426567898848807020070943871467520,262144,3,[],[(16381, 8192), (1663, 1024), (751, 512), (607, 512), (191, 128), (127, 64), (61, 32)]), (24248186820612990410622961992386593685,16385,48471066196225607303675193509397135360,16384,2,[],[(8191, 4096), (1663, 1024), (751, 512), (607, 512), (191, 128), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d7
    · exact d9
    · exact d25
  have d27 : ∀ X, Inv P X 257 256 2 [257, 547] [(191, 128), (127, 64), (61, 32), (19, 16), (13, 8), (47, 32)] 7777103654789580765265920 3905003848023224700638885 → False := by
    refine chunk_sound C [(22421023229197506993206723709308195,65537,44820836544446319271235773865656320,65536,3,[],[(19423, 16384), (487, 256), (191, 128), (127, 64), (13, 8), (47, 32)]), (1428204392364470132337563883245,4097,2854010390820061190914226257920,4096,2,[],[(751, 512), (487, 256), (191, 128), (127, 64), (19, 16), (13, 8)]), (1780123339148323142359140199445,1025,3555816224628272959171822878720,1024,2,[],[(751, 512), (607, 512), (191, 128), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d3
    · exact d5
    · exact d26
  have d28 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (15583, 8192), (8191, 4096), (7247, 4096), (127, 64), (13, 8), (47, 32)] 191049972864269628244419107358731355295829553315840 95568763606539216338369124109397036179040574429365 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d29 : ∀ X, Inv P X 65537 65536 3 [] [(15583, 8192), (8191, 4096), (7247, 4096), (127, 64), (13, 8), (47, 32)] 2780143009502639008051761009246276157440 1390721809418661216372350822739243096245 → False := by
    refine chunk_sound C [(95568763606539216338369124109397036179040574429365,524289,191049972864269628244419107358731355295829553315840,524288,3,[],[(524287, 262144), (131071, 65536), (15583, 8192), (8191, 4096), (7247, 4096), (127, 64), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d28
  have d30 : ∀ X, Inv P X 131073 131072 3 [] [(24571, 16384), (8191, 4096), (487, 256), (151, 128), (127, 64), (13, 8), (47, 32)] 3715880388348659624724852605855528386560 1858806919989178568446134627932269852985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d31 : ∀ X, Inv P X 65537 65536 3 [] [(28387, 16384), (8191, 4096), (6143, 4096), (487, 256), (127, 64), (13, 8)] 4292951833975327585328386609760163594240 2147488992622718327397355568886628314545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d32 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (6143, 4096), (487, 256), (151, 128), (127, 64), (13, 8), (47, 32)] 151224173382250513784993187606036480 75650438321158217754512825197683035 → False := by
    refine chunk_sound C [(1858806919989178568446134627932269852985,131073,3715880388348659624724852605855528386560,131072,3,[],[(24571, 16384), (8191, 4096), (487, 256), (151, 128), (127, 64), (13, 8), (47, 32)]), (2147488992622718327397355568886628314545,65537,4292951833975327585328386609760163594240,65536,3,[],[(28387, 16384), (8191, 4096), (6143, 4096), (487, 256), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d30
    · exact d31
  have d33 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (8191, 4096), (4831, 4096), (487, 256), (127, 64), (13, 8), (47, 32)] 62354364226818942515975431041055425822720 31191557429797658194822878567201960733765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d34 : ∀ X, Inv P X 131073 131072 3 [] [(8191, 4096), (4831, 4096), (487, 256), (127, 64), (13, 8), (47, 32)] 118931511357915768653822767335997440 59493287893458464914870821834609595 → False := by
    refine chunk_sound C [(31191557429797658194822878567201960733765,524289,62354364226818942515975431041055425822720,524288,3,[],[(524287, 262144), (8191, 4096), (4831, 4096), (487, 256), (127, 64), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d33
  have d35 : ∀ X, Inv P X 8193 8192 2 [] [(4831, 4096), (487, 256), (127, 64), (13, 8), (47, 32)] 14518006757558077228249849528320 7263250872110665964457431551045 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d36 : ∀ X, Inv P X 4097 4096 2 [] [(487, 256), (151, 128), (127, 64), (13, 8), (47, 32)] 3004554378633708035647733760 1503467371581590967596239195 → False := by
    refine chunk_sound C [(1390721809418661216372350822739243096245,65537,2780143009502639008051761009246276157440,65536,3,[],[(15583, 8192), (8191, 4096), (7247, 4096), (127, 64), (13, 8), (47, 32)]), (75650438321158217754512825197683035,16385,151224173382250513784993187606036480,16384,2,[],[(8191, 4096), (6143, 4096), (487, 256), (151, 128), (127, 64), (13, 8), (47, 32)]), (59493287893458464914870821834609595,131073,118931511357915768653822767335997440,131072,3,[],[(8191, 4096), (4831, 4096), (487, 256), (127, 64), (13, 8), (47, 32)]), (7263250872110665964457431551045,8193,14518006757558077228249849528320,8192,2,[],[(4831, 4096), (487, 256), (127, 64), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d29
    · exact d32
    · exact d34
    · exact d35
  have d37 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (131071, 65536), (1663, 1024), (563, 512), (151, 128), (127, 64), (61, 32)] 397074974279480175031707185228981332869120 198628422023949877939554895406021597967305 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d38 : ∀ X, Inv P X 4097 4096 2 [] [(3301, 2048), (563, 512), (151, 128), (61, 32)] 11466118333713434874204452290560 5737450681296998551153612901555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d39 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (18013, 16384), (9661, 8192), (8191, 4096), (127, 64), (61, 32), (13, 8)] 14809542172573355121243903250015091877312996712161088634880 7408177858138717417916657727211833670610882927141627505185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d40 : ∀ X, Inv P X 65537 65536 3 [] [(18013, 16384), (9661, 8192), (8191, 4096), (127, 64), (61, 32), (13, 8)] 215507202266211317637410003954065787217594286080 107804204287738469806390517238393957191674767905 → False := by
    refine chunk_sound C [(7408177858138717417916657727211833670610882927141627505185,524289,14809542172573355121243903250015091877312996712161088634880,524288,3,[],[(524287, 262144), (131071, 65536), (18013, 16384), (9661, 8192), (8191, 4096), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d39
  have d41 : ∀ X, Inv P X 4097 4096 2 [] [(563, 512), (151, 128), (127, 64), (61, 32), (13, 8)] 3472476781863547811691233280 1738094723204180112436720055 → False := by
    refine chunk_sound C [(107804204287738469806390517238393957191674767905,65537,215507202266211317637410003954065787217594286080,65536,3,[],[(18013, 16384), (9661, 8192), (8191, 4096), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d40
  have d42 : ∀ X, Inv P X 1025 1024 2 [] [(563, 512), (151, 128), (127, 64), (61, 32), (13, 8)] 3472476781863547811691233280 1738094723204180112436720055 → False := by
    refine chunk_sound C [(198628422023949877939554895406021597967305,2097153,397074974279480175031707185228981332869120,2097152,3,[],[(524287, 262144), (131071, 65536), (1663, 1024), (563, 512), (151, 128), (127, 64), (61, 32)]), (5737450681296998551153612901555,4097,11466118333713434874204452290560,4096,2,[],[(3301, 2048), (563, 512), (151, 128), (61, 32)]), (1738094723204180112436720055,4097,3472476781863547811691233280,4096,2,[],[(563, 512), (151, 128), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d37
    · exact d38
    · exact d41
  have d43 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (115903, 65536), (52813, 32768), (8191, 4096), (751, 512), (61, 32)] 4808351590419710062190239120810403422497659708336158801920 2405287959731707981147977938137600870224295293425842915505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d44 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6007, 4096), (7243, 4096), (127, 64), (61, 32), (13, 8)] 2991125186612867833519114150029209968312320 1496361330968829385033730549208529122244235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d45 : ∀ X, Inv P X 4097 4096 2 [] [(1523, 1024), (751, 512), (151, 128), (61, 32), (13, 8)] 7056072820746729153356586024960 3531058287466100710021464666905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d46 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (15607, 8192), (16381, 8192), (3623, 2048), (751, 512), (127, 64), (13, 8)] 8992079490456133697343299717665163903083362102804480 4498150335266134121308603263785048755047197389126985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d47 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (26407, 16384), (16381, 8192), (1951, 1024), (751, 512), (151, 128)] 13862363165516211276712630993442254008747727823831040 6934430367390783730089286166306962339549577155135195 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d48 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (26407, 16384), (15607, 8192), (751, 512), (151, 128)] 3461820228598032409710891912730347209096552573989677957120 1731709577594162462775648315552148940823799984786909748815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d49 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (26407, 16384), (15607, 8192), (8191, 4096), (751, 512), (151, 128)] 13207408392588025003475201107657593735107711871221760 6606779485005064506165892753650739346398281585995665 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d50 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (26407, 16384), (15607, 8192), (8191, 4096), (751, 512), (151, 128)] 13207408392588025003475201107657593735107711871221760 6606779485005064506165892753650739346398281585995665 → False := by
    refine chunk_sound C [(1731709577594162462775648315552148940823799984786909748815,262145,3461820228598032409710891912730347209096552573989677957120,262144,3,[],[(262111, 131072), (131071, 65536), (26407, 16384), (15607, 8192), (751, 512), (151, 128)]), (6606779485005064506165892753650739346398281585995665,262145,13207408392588025003475201107657593735107711871221760,262144,3,[],[(131071, 65536), (26407, 16384), (15607, 8192), (8191, 4096), (751, 512), (151, 128)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d48
    · exact d49
  have d51 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (3301, 2048), (1951, 1024), (751, 512), (151, 128)] 244469628790468606628627424555533598720 122305138249294092212882813051814949135 → False := by
    refine chunk_sound C [(6934430367390783730089286166306962339549577155135195,131073,13862363165516211276712630993442254008747727823831040,131072,3,[],[(131071, 65536), (26407, 16384), (16381, 8192), (1951, 1024), (751, 512), (151, 128)]), (6606779485005064506165892753650739346398281585995665,131073,13207408392588025003475201107657593735107711871221760,131072,3,[],[(131071, 65536), (26407, 16384), (15607, 8192), (8191, 4096), (751, 512), (151, 128)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d47
    · exact d50
  have d52 : ∀ X, Inv P X 4097 4096 2 [] [(3301, 2048), (1951, 1024), (751, 512), (151, 128)] 29842483983211499832596121161564160 14931649157525832280903774026591985 → False := by
    refine chunk_sound C [(122305138249294092212882813051814949135,8193,244469628790468606628627424555533598720,8192,2,[],[(8191, 4096), (3301, 2048), (1951, 1024), (751, 512), (151, 128)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d51
  have d53 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (24571, 16384), (8191, 4096), (4831, 4096), (1951, 1024), (751, 512), (127, 64), (13, 8)] 7079073307924126198197757840826524080129261353041920 3541165106316978344621741444790594493204569887608655 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d54 : ∀ X, Inv P X 67108865 67108864 4 [] [(6152191, 4194304), (1048447, 524288), (1048573, 524288), (154591, 131072), (24571, 16384), (1951, 1024), (127, 64), (13, 8)] 29607332296435377786712999394872113318451745265233338919731518101676663767040 14810435229921700135759038110301736757275417968767043331247480258719351055885 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d55 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (154591, 131072), (24571, 16384), (8191, 4096), (1951, 1024), (751, 512), (127, 64), (13, 8)] 4377472403274426068927151120516216042381371084357825986560 2189741549628143430622054904904256772515250094459990207185 → False := by
    refine chunk_sound C [(14810435229921700135759038110301736757275417968767043331247480258719351055885,67108865,29607332296435377786712999394872113318451745265233338919731518101676663767040,67108864,4,[],[(6152191, 4194304), (1048447, 524288), (1048573, 524288), (154591, 131072), (24571, 16384), (1951, 1024), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d54
  have d56 : ∀ X, Inv P X 131073 131072 3 [] [(24571, 16384), (8191, 4096), (4831, 4096), (1951, 1024), (751, 512), (127, 64), (13, 8)] 54009043181794175706464827276813690796884623360 27017151820898431724956256111501357990742192305 → False := by
    refine chunk_sound C [(2189741549628143430622054904904256772515250094459990207185,524289,4377472403274426068927151120516216042381371084357825986560,524288,3,[],[(524287, 262144), (154591, 131072), (24571, 16384), (8191, 4096), (1951, 1024), (751, 512), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d55
  have d57 : ∀ X, Inv P X 1048577 1048576 3 [] [(131071, 65536), (49141, 32768), (9661, 8192), (1951, 1024), (751, 512), (127, 64), (13, 8)] 410304544146941844709812279442611482152376819281601495040 205246293146536217287286490248542293877775105949291170705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d58 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (39623, 32768), (8191, 4096), (4831, 4096), (6007, 4096), (1951, 1024)] 11162794636131104505727553394868458043551032782356480 5584030931491799448646713123359935892423826816727235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d59 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (48767, 32768), (8191, 4096), (4831, 4096), (6007, 4096), (1951, 1024), (13, 8)] 13738824167545974776280065716761179130524348039823360 6872685976227458388111810284099992268779061715956315 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d60 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (4831, 4096), (6007, 4096), (1951, 1024), (127, 64), (13, 8)] 2149337884876980677721078895953255239516160 1075211369328753388427441465376819552184795 → False := by
    refine chunk_sound C [(5584030931491799448646713123359935892423826816727235,131073,11162794636131104505727553394868458043551032782356480,131072,3,[],[(131071, 65536), (39623, 32768), (8191, 4096), (4831, 4096), (6007, 4096), (1951, 1024)]), (6872685976227458388111810284099992268779061715956315,131073,13738824167545974776280065716761179130524348039823360,131072,3,[],[(131071, 65536), (48767, 32768), (8191, 4096), (4831, 4096), (6007, 4096), (1951, 1024), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d58
    · exact d59
  have d61 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4831, 4096), (1951, 1024), (751, 512), (127, 64), (13, 8)] 357745986164610632110698884146680299520 178993069640211984089802141730784010685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d62 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (751, 512), (151, 128), (127, 64), (13, 8)] 9037699570930193771228383150080 4523371450325911021176544691485 → False := by
    refine chunk_sound C [(3541165106316978344621741444790594493204569887608655,262145,7079073307924126198197757840826524080129261353041920,262144,3,[],[(131071, 65536), (24571, 16384), (8191, 4096), (4831, 4096), (1951, 1024), (751, 512), (127, 64), (13, 8)]), (27017151820898431724956256111501357990742192305,131073,54009043181794175706464827276813690796884623360,131072,3,[],[(24571, 16384), (8191, 4096), (4831, 4096), (1951, 1024), (751, 512), (127, 64), (13, 8)]), (205246293146536217287286490248542293877775105949291170705,1048577,410304544146941844709812279442611482152376819281601495040,1048576,3,[],[(131071, 65536), (49141, 32768), (9661, 8192), (1951, 1024), (751, 512), (127, 64), (13, 8)]), (1075211369328753388427441465376819552184795,32769,2149337884876980677721078895953255239516160,32768,3,[],[(8191, 4096), (4831, 4096), (6007, 4096), (1951, 1024), (127, 64), (13, 8)]), (178993069640211984089802141730784010685,8193,357745986164610632110698884146680299520,8192,2,[],[(8191, 4096), (4831, 4096), (1951, 1024), (751, 512), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d53
    · exact d56
    · exact d57
    · exact d60
    · exact d61
  have d63 : ∀ X, Inv P X 4097 4096 2 [] [(3623, 2048), (1663, 1024), (751, 512), (127, 64), (61, 32)] 27920268995781199275417153243709440 13969008013026488914520102212653515 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d64 : ∀ X, Inv P X 8388609 8388608 4 [] [(1048447, 524288), (524287, 262144), (6007, 4096), (6143, 4096), (1663, 1024), (151, 128), (127, 64), (61, 32)] 1280617101056666400130187856032379782690637035297832960 640601389382014458557546194102326889454288019564431195 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d65 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (8191, 4096), (6007, 4096), (6143, 4096), (1663, 1024), (151, 128), (127, 64), (61, 32)] 1221440740081211848494334345654128562113368555520 611000259795692541976414825072060761730719835685 → False := by
    refine chunk_sound C [(640601389382014458557546194102326889454288019564431195,8388609,1280617101056666400130187856032379782690637035297832960,8388608,4,[],[(1048447, 524288), (524287, 262144), (6007, 4096), (6143, 4096), (1663, 1024), (151, 128), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d64
  have d66 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (190753, 131072), (154591, 131072), (131071, 65536), (49141, 32768), (1663, 1024), (61, 32)] 559684641377757082056369001471768562727549698261340976738456263720960 279970899525597016055421379582402405327266207751023453684554234909765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d67 : ∀ X, Inv P X 65537 65536 3 [] [(49141, 32768), (4831, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)] 276186773185486696123945224821363658353824235520 138159771766349687283361997779670060263374430715 → False := by
    refine chunk_sound C [(279970899525597016055421379582402405327266207751023453684554234909765,524289,559684641377757082056369001471768562727549698261340976738456263720960,524288,3,[],[(524287, 262144), (190753, 131072), (154591, 131072), (131071, 65536), (49141, 32768), (1663, 1024), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d66
  have d68 : ∀ X, Inv P X 8193 8192 2 [] [(4831, 4096), (6143, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)] 228722843613439584464217319372467732480 114423383377932358844207658986433577565 → False := by
    refine chunk_sound C [(138159771766349687283361997779670060263374430715,65537,276186773185486696123945224821363658353824235520,65536,3,[],[(49141, 32768), (4831, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d67
  have d69 : ∀ X, Inv P X 262145 262144 3 [] [(226801, 131072), (131071, 65536), (49141, 32768), (31231, 16384), (16381, 8192), (1663, 1024), (127, 64)] 7121794171262228882654663348399593110709473671870473998724465950720 3562536923122493951199059071698316905823303732994172628880360202815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d70 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6143, 4096), (1663, 1024), (751, 512), (151, 128), (127, 64), (61, 32)] 387768529569804858429401548075177082880 194005782084173866961892969314402283965 → False := by
    refine chunk_sound C [(3562536923122493951199059071698316905823303732994172628880360202815,262145,7121794171262228882654663348399593110709473671870473998724465950720,262144,3,[],[(226801, 131072), (131071, 65536), (49141, 32768), (31231, 16384), (16381, 8192), (1663, 1024), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d69
  have d71 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (9011, 8192), (8191, 4096), (4831, 4096), (1663, 1024), (127, 64)] 94377633649896287048145839600499609289369743124497967349760 47210521439738235803529243445604768136537489022493330827385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d72 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (9011, 8192), (8191, 4096), (4831, 4096), (1663, 1024), (127, 64), (61, 32)] 360229593266138650630165012097213697029528616960 180198345190828302976387777975352095955724765305 → False := by
    refine chunk_sound C [(47210521439738235803529243445604768136537489022493330827385,524289,94377633649896287048145839600499609289369743124497967349760,524288,3,[],[(524287, 262144), (499711, 262144), (131071, 65536), (9011, 8192), (8191, 4096), (4831, 4096), (1663, 1024), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d71
  have d73 : ∀ X, Inv P X 131073 131072 3 [] [(9011, 8192), (8191, 4096), (4831, 4096), (1663, 1024), (127, 64), (61, 32)] 2748333688859090046922035309579572273479680 1374814758343403979342400515562955161368455 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d74 : ∀ X, Inv P X 4194305 4194304 3 [] [(4194271, 2097152), (1048573, 524288), (499711, 262144), (115931, 65536), (8191, 4096), (1663, 1024), (751, 512), (127, 64)] 51590999094693125482609077964812786806779677949214544393125384985351511080960 25807303549155209989815454935402958333243106491383332422099001561929869218855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d75 : ∀ X, Inv P X 4194305 4194304 3 [] [(4194271, 2097152), (1048447, 524288), (524287, 262144), (499711, 262144), (115931, 65536), (1663, 1024), (751, 512), (127, 64)] 51584799755508736651862932491223353527738185179584932145831885624783583313920 25804202458199030919346620865365048933754478964813494842946015099187834888845 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d76 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (524287, 262144), (499711, 262144), (131071, 65536), (115931, 65536), (1663, 1024), (751, 512), (127, 64)] 12298868493867049311981419538652560808583273850523984173137051107983360 6152249689683625812291723845541942553009683676809031853913591920786195 → False := by
    refine chunk_sound C [(25804202458199030919346620865365048933754478964813494842946015099187834888845,4194305,51584799755508736651862932491223353527738185179584932145831885624783583313920,4194304,3,[],[(4194271, 2097152), (1048447, 524288), (524287, 262144), (499711, 262144), (115931, 65536), (1663, 1024), (751, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d75
  have d77 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (115931, 65536), (8191, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)] 23474615288389343307980249546635487927276565936876143247360 11742716125013735840042474658487671457789109247249435922835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d78 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (115931, 65536), (8191, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)] 44774275376108824363670825093527770857384807466270720 22397496266384128998129792763291234491393281251012205 → False := by
    refine chunk_sound C [(25807303549155209989815454935402958333243106491383332422099001561929869218855,4194305,51590999094693125482609077964812786806779677949214544393125384985351511080960,4194304,3,[],[(4194271, 2097152), (1048573, 524288), (499711, 262144), (115931, 65536), (8191, 4096), (1663, 1024), (751, 512), (127, 64)]), (6152249689683625812291723845541942553009683676809031853913591920786195,1048577,12298868493867049311981419538652560808583273850523984173137051107983360,1048576,3,[],[(1048447, 524288), (524287, 262144), (499711, 262144), (131071, 65536), (115931, 65536), (1663, 1024), (751, 512), (127, 64)]), (11742716125013735840042474658487671457789109247249435922835,524289,23474615288389343307980249546635487927276565936876143247360,524288,3,[],[(524287, 262144), (131071, 65536), (115931, 65536), (8191, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d74
    · exact d76
    · exact d77
  have d79 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (91621, 65536), (9661, 8192), (8191, 4096), (1663, 1024), (127, 64)] 18552178880316119902734071903890527851438201051206448578560 9280342566611894069752970048436560942578740615902912669485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d80 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (195071, 131072), (131071, 65536), (9661, 8192), (1663, 1024), (751, 512), (61, 32)] 5427405111853438143762863795266630122506962097505618303493699629219840 2714946977598175439820292853161321516846180737402142275476594938877285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d81 : ∀ X, Inv P X 262145 262144 3 [] [(190753, 131072), (262111, 131072), (131071, 65536), (9661, 8192), (1663, 1024), (61, 32)] 19310156595700129216086903492937380762472733005135824814080 9659541553468876101005345645802957567657507776060634425065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d82 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (9661, 8192), (1663, 1024), (751, 512), (127, 64), (61, 32)] 101230677184751718003747777204867949099220634980843520 50639002026017289903725475593059912911762896395132105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d83 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (9661, 8192), (8191, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)] 386211532416492636749739718917363375576931368960 193196783141559453451879072580166085787177556055 → False := by
    refine chunk_sound C [(2714946977598175439820292853161321516846180737402142275476594938877285,524289,5427405111853438143762863795266630122506962097505618303493699629219840,524288,3,[],[(524287, 262144), (524221, 262144), (195071, 131072), (131071, 65536), (9661, 8192), (1663, 1024), (751, 512), (61, 32)]), (9659541553468876101005345645802957567657507776060634425065,262145,19310156595700129216086903492937380762472733005135824814080,262144,3,[],[(190753, 131072), (262111, 131072), (131071, 65536), (9661, 8192), (1663, 1024), (61, 32)]), (50639002026017289903725475593059912911762896395132105,262145,101230677184751718003747777204867949099220634980843520,262144,3,[],[(262111, 131072), (131071, 65536), (9661, 8192), (1663, 1024), (751, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d80
    · exact d81
    · exact d82
  have d84 : ∀ X, Inv P X 65537 65536 3 [] [(9661, 8192), (8191, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)] 2946560153324071020124356986369044308295680 1473985726373945826703687868255877240481705 → False := by
    refine chunk_sound C [(22397496266384128998129792763291234491393281251012205,131073,44774275376108824363670825093527770857384807466270720,131072,3,[],[(131071, 65536), (115931, 65536), (8191, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)]), (9280342566611894069752970048436560942578740615902912669485,524289,18552178880316119902734071903890527851438201051206448578560,524288,3,[],[(524287, 262144), (131071, 65536), (91621, 65536), (9661, 8192), (8191, 4096), (1663, 1024), (127, 64)]), (193196783141559453451879072580166085787177556055,131073,386211532416492636749739718917363375576931368960,131072,3,[],[(131071, 65536), (9661, 8192), (8191, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d78
    · exact d79
    · exact d83
  have d85 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4831, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)] 304963791484586112618956425829956976640 152570720046987457478903619527572429405 → False := by
    refine chunk_sound C [(180198345190828302976387777975352095955724765305,131073,360229593266138650630165012097213697029528616960,131072,3,[],[(131071, 65536), (9011, 8192), (8191, 4096), (4831, 4096), (1663, 1024), (127, 64), (61, 32)]), (1374814758343403979342400515562955161368455,131073,2748333688859090046922035309579572273479680,131072,3,[],[(9011, 8192), (8191, 4096), (4831, 4096), (1663, 1024), (127, 64), (61, 32)]), (1473985726373945826703687868255877240481705,65537,2946560153324071020124356986369044308295680,65536,3,[],[(9661, 8192), (8191, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d72
    · exact d73
    · exact d84
  have d86 : ∀ X, Inv P X 4097 4096 2 [] [(1663, 1024), (751, 512), (151, 128), (127, 64), (61, 32)] 7704268486694591411538949570560 3855646705223982587502098319805 → False := by
    refine chunk_sound C [(611000259795692541976414825072060761730719835685,524289,1221440740081211848494334345654128562113368555520,524288,3,[],[(524287, 262144), (8191, 4096), (6007, 4096), (6143, 4096), (1663, 1024), (151, 128), (127, 64), (61, 32)]), (114423383377932358844207658986433577565,8193,228722843613439584464217319372467732480,8192,2,[],[(4831, 4096), (6143, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)]), (194005782084173866961892969314402283965,8193,387768529569804858429401548075177082880,8192,2,[],[(8191, 4096), (6143, 4096), (1663, 1024), (751, 512), (151, 128), (127, 64), (61, 32)]), (152570720046987457478903619527572429405,8193,304963791484586112618956425829956976640,8192,2,[],[(8191, 4096), (4831, 4096), (1663, 1024), (751, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d65
    · exact d68
    · exact d70
    · exact d85
  have d87 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (26407, 16384), (24571, 16384), (4831, 4096), (6007, 4096), (61, 32)] 497996172523078056797041586336204051861650933133429186323084738560 249112990805473507392019054592767924834521612322349961585954206795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d88 : ∀ X, Inv P X 65537 65536 3 [] [(26407, 16384), (24571, 16384), (8191, 4096), (4831, 4096), (6007, 4096), (61, 32)] 14495365627025863909108419187111845001973854729446359040 7251110369689705086293870746245258640769979167722985195 → False := by
    refine chunk_sound C [(249112990805473507392019054592767924834521612322349961585954206795,262145,497996172523078056797041586336204051861650933133429186323084738560,262144,3,[],[(262111, 131072), (131071, 65536), (26407, 16384), (24571, 16384), (4831, 4096), (6007, 4096), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d87
  have d89 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (4831, 4096), (6007, 4096), (6143, 4096), (3301, 2048), (61, 32)] 22338456223046683901382302996262763438842839040 11175388201608068860547083759556206090437732935 → False := by
    refine chunk_sound C [(7251110369689705086293870746245258640769979167722985195,65537,14495365627025863909108419187111845001973854729446359040,65536,3,[],[(26407, 16384), (24571, 16384), (8191, 4096), (4831, 4096), (6007, 4096), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d88
  have d90 : ∀ X, Inv P X 4097 4096 2 [] [(3301, 2048), (751, 512), (151, 128), (61, 32)] 15288157778284579832272603054080 7653331192991200554025512058735 → False := by
    refine chunk_sound C [(11175388201608068860547083759556206090437732935,16385,22338456223046683901382302996262763438842839040,16384,2,[],[(8191, 4096), (4831, 4096), (6007, 4096), (6143, 4096), (3301, 2048), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d89
  have d91 : ∀ X, Inv P X 2049 2048 2 [] [(751, 512), (151, 128), (127, 64), (61, 32), (13, 8)] 4629969042484730415588311040 2318488698270584839147383235 → False := by
    refine chunk_sound C [(7653331192991200554025512058735,4097,15288157778284579832272603054080,4096,2,[],[(3301, 2048), (751, 512), (151, 128), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d90
  have d92 : ∀ X, Inv P X 1025 1024 2 [] [(751, 512), (151, 128), (127, 64), (61, 32), (13, 8)] 4629969042484730415588311040 2318488698270584839147383235 → False := by
    refine chunk_sound C [(2405287959731707981147977938137600870224295293425842915505,262145,4808351590419710062190239120810403422497659708336158801920,262144,3,[],[(131071, 65536), (115903, 65536), (52813, 32768), (8191, 4096), (751, 512), (61, 32)]), (1496361330968829385033730549208529122244235,8193,2991125186612867833519114150029209968312320,8192,2,[],[(8191, 4096), (6007, 4096), (7243, 4096), (127, 64), (61, 32), (13, 8)]), (3531058287466100710021464666905,4097,7056072820746729153356586024960,4096,2,[],[(1523, 1024), (751, 512), (151, 128), (61, 32), (13, 8)]), (4498150335266134121308603263785048755047197389126985,131073,8992079490456133697343299717665163903083362102804480,131072,3,[],[(131071, 65536), (15607, 8192), (16381, 8192), (3623, 2048), (751, 512), (127, 64), (13, 8)]), (14931649157525832280903774026591985,4097,29842483983211499832596121161564160,4096,2,[],[(3301, 2048), (1951, 1024), (751, 512), (151, 128)]), (4523371450325911021176544691485,4097,9037699570930193771228383150080,4096,2,[],[(1951, 1024), (751, 512), (151, 128), (127, 64), (13, 8)]), (13969008013026488914520102212653515,4097,27920268995781199275417153243709440,4096,2,[],[(3623, 2048), (1663, 1024), (751, 512), (127, 64), (61, 32)]), (3855646705223982587502098319805,4097,7704268486694591411538949570560,4096,2,[],[(1663, 1024), (751, 512), (151, 128), (127, 64), (61, 32)]), (2318488698270584839147383235,2049,4629969042484730415588311040,2048,2,[],[(751, 512), (151, 128), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d43
    · exact d44
    · exact d45
    · exact d46
    · exact d52
    · exact d62
    · exact d63
    · exact d86
    · exact d91
  have d93 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (9661, 8192), (8191, 4096), (6091, 4096), (1663, 1024), (1951, 1024), (47, 32)] 9307479154730258573329135203136617864542102157451591680 4655922322033894749184092740681334126017544344883158615 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d94 : ∀ X, Inv P X 1025 1024 2 [] [(151, 128), (127, 64), (61, 32), (13, 8), (47, 32)] 6156873726708418105835520 3087201995034067695269485 → False := by
    refine chunk_sound C [(4655922322033894749184092740681334126017544344883158615,131073,9307479154730258573329135203136617864542102157451591680,131072,3,[],[(131071, 65536), (9661, 8192), (8191, 4096), (6091, 4096), (1663, 1024), (1951, 1024), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d93
  have d95 : ∀ X, Inv P X 1025 1024 2 [] [(607, 512), (487, 256), (281, 256), (127, 64), (13, 8)] 3389137339098822664210643681280 1698290855420908785231706826315 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d96 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (12241, 8192), (8191, 4096), (751, 512), (607, 512), (487, 256), (127, 64), (13, 8)] 5240330017976237924806501994681609973450682773995960401920 2621369699589866485077699741259095907110025434468261866765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d97 : ∀ X, Inv P X 32769 32768 3 [] [(15583, 8192), (8191, 4096), (6121, 4096), (751, 512), (607, 512), (127, 64), (13, 8)] 12723754617345107857131977808141406087817008439623680 6364925996532181995798776709460392879458467676019485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d98 : ∀ X, Inv P X 32769 32768 3 [] [(19423, 16384), (8191, 4096), (6121, 4096), (751, 512), (487, 256), (127, 64), (13, 8)] 15858971360838768930757927165383641674137421196820480 7933386230548968164307234808948803882289791289952285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d99 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (19423, 16384), (15583, 8192), (12241, 8192), (751, 512), (127, 64), (13, 8)] 25380269527596035550644228065621377722642970773719807728863957483520 12695954078118104505543325207877936300119834840929620958185989156685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d100 : ∀ X, Inv P X 65537 65536 3 [] [(19423, 16384), (15583, 8192), (12241, 8192), (751, 512), (127, 64), (13, 8)] 369331530638679913691073715244730959568448754343550648320 184752209419694810455470149381138101648029882812197187405 → False := by
    refine chunk_sound C [(12695954078118104505543325207877936300119834840929620958185989156685,1048577,25380269527596035550644228065621377722642970773719807728863957483520,1048576,3,[],[(524287, 262144), (131071, 65536), (19423, 16384), (15583, 8192), (12241, 8192), (751, 512), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d99
  have d101 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (751, 512), (607, 512), (487, 256), (127, 64), (13, 8)] 16279950368271515173529090189911633428480 8146723610418466234503971121812484009845 → False := by
    refine chunk_sound C [(2621369699589866485077699741259095907110025434468261866765,524289,5240330017976237924806501994681609973450682773995960401920,524288,3,[],[(524287, 262144), (12241, 8192), (8191, 4096), (751, 512), (607, 512), (487, 256), (127, 64), (13, 8)]), (6364925996532181995798776709460392879458467676019485,32769,12723754617345107857131977808141406087817008439623680,32768,3,[],[(15583, 8192), (8191, 4096), (6121, 4096), (751, 512), (607, 512), (127, 64), (13, 8)]), (7933386230548968164307234808948803882289791289952285,32769,15858971360838768930757927165383641674137421196820480,32768,3,[],[(19423, 16384), (8191, 4096), (6121, 4096), (751, 512), (487, 256), (127, 64), (13, 8)]), (184752209419694810455470149381138101648029882812197187405,65537,369331530638679913691073715244730959568448754343550648320,65536,3,[],[(19423, 16384), (15583, 8192), (12241, 8192), (751, 512), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d96
    · exact d97
    · exact d98
    · exact d100
  have d102 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6007, 4096), (3301, 2048), (1531, 1024), (607, 512), (487, 256)] 864061842283178271503302557784249904340538490880 432274617415831997233337194523623071805012260365 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d103 : ∀ X, Inv P X 1025 1024 2 [] [(751, 512), (607, 512), (487, 256), (383, 256), (127, 64), (13, 8)] 3470476635237194408151699129630720 1738378980844420842073137115919795 → False := by
    refine chunk_sound C [(8146723610418466234503971121812484009845,4097,16279950368271515173529090189911633428480,4096,2,[],[(3061, 2048), (751, 512), (607, 512), (487, 256), (127, 64), (13, 8)]), (432274617415831997233337194523623071805012260365,8193,864061842283178271503302557784249904340538490880,8192,2,[],[(8191, 4096), (6007, 4096), (3301, 2048), (1531, 1024), (607, 512), (487, 256)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d101
    · exact d102
  have d104 : ∀ X, Inv P X 65537 65536 3 [] [(15607, 8192), (12241, 8192), (6007, 4096), (1663, 1024), (1213, 1024), (127, 64)] 924502217896110761640867177981612892908873446645489517220331520 462466927623655450285947039505570423307755468392413072220048335 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d105 : ∀ X, Inv P X 2097153 2097152 3 [] [(308101, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (8191, 4096), (1663, 1024), (751, 512)] 622427429400303487718780837895049604294954710986283215081876609450942164552027996160 311356106847679578127092709678658532344541021168884787358379042065788905313014516915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d106 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (499423, 262144), (131071, 65536), (24481, 16384), (8191, 4096), (1663, 1024), (1213, 1024), (751, 512), (127, 64)] 1110614164704270964785731458386364617223423718002261968304333935817505212074525438467112960 555561370228030775806914253965714601703732439199879206746090293183724404223570472385772165 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d107 : ∀ X, Inv P X 33554433 33554432 4 [] [(6152191, 4194304), (2096893, 1048576), (524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (1663, 1024), (1213, 1024), (127, 64)] 14325750279340010685009410649243730095595651845850016405719203758566863542817058218416168845747326812160 7166150601680629173305939976378385910064847732327390494280130918865141389151152215576343929259724518405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d108 : ∀ X, Inv P X 2097153 2097152 3 [] [(1048447, 524288), (524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (1663, 1024), (1213, 1024), (751, 512), (127, 64)] 1110480709759982113315484244395023346181255829623884967722585441122888517728946213533777920 555494612136177626929581277438568012920867850575778467188567824669905004644397472623694935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d109 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (24481, 16384), (15607, 8192), (8191, 4096), (1663, 1024), (1213, 1024), (751, 512), (127, 64)] 4045058407784326383071141252689678436303366471627374215930219811747921920 2023465207266032581627128220171864956315569622574292813993937766086692105 → False := by
    refine chunk_sound C [(311356106847679578127092709678658532344541021168884787358379042065788905313014516915,2097153,622427429400303487718780837895049604294954710986283215081876609450942164552027996160,2097152,3,[],[(308101, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (8191, 4096), (1663, 1024), (751, 512)]), (555561370228030775806914253965714601703732439199879206746090293183724404223570472385772165,1048577,1110614164704270964785731458386364617223423718002261968304333935817505212074525438467112960,1048576,3,[],[(1048573, 524288), (499423, 262144), (131071, 65536), (24481, 16384), (8191, 4096), (1663, 1024), (1213, 1024), (751, 512), (127, 64)]), (7166150601680629173305939976378385910064847732327390494280130918865141389151152215576343929259724518405,33554433,14325750279340010685009410649243730095595651845850016405719203758566863542817058218416168845747326812160,33554432,4,[],[(6152191, 4194304), (2096893, 1048576), (524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (1663, 1024), (1213, 1024), (127, 64)]), (555494612136177626929581277438568012920867850575778467188567824669905004644397472623694935,2097153,1110480709759982113315484244395023346181255829623884967722585441122888517728946213533777920,2097152,3,[],[(1048447, 524288), (524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (1663, 1024), (1213, 1024), (751, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d105
    · exact d106
    · exact d107
    · exact d108
  have d110 : ∀ X, Inv P X 16385 16384 2 [] [(15607, 8192), (12241, 8192), (8191, 4096), (1663, 1024), (1213, 1024), (751, 512), (127, 64)] 1260572930926254886711382144145368312035534499820214734532116480 630608723849735607340135209021163199153291999600841597228968855 → False := by
    refine chunk_sound C [(2023465207266032581627128220171864956315569622574292813993937766086692105,262145,4045058407784326383071141252689678436303366471627374215930219811747921920,262144,3,[],[(131071, 65536), (24481, 16384), (15607, 8192), (8191, 4096), (1663, 1024), (1213, 1024), (751, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d109
  have d111 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (1663, 1024), (1951, 1024), (1213, 1024), (751, 512), (127, 64)] 131548250476575258863941683905118924169354936320 65836137068357093232615685430691402385626533015 → False := by
    refine chunk_sound C [(462466927623655450285947039505570423307755468392413072220048335,65537,924502217896110761640867177981612892908873446645489517220331520,65536,3,[],[(15607, 8192), (12241, 8192), (6007, 4096), (1663, 1024), (1213, 1024), (127, 64)]), (630608723849735607340135209021163199153291999600841597228968855,16385,1260572930926254886711382144145368312035534499820214734532116480,16384,2,[],[(15607, 8192), (12241, 8192), (8191, 4096), (1663, 1024), (1213, 1024), (751, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d104
    · exact d110
  have d112 : ∀ X, Inv P X 257 256 2 [257, 547] [(127, 64), (61, 32), (19, 16), (13, 8), (47, 32)] 40505748202029066485760 20445046324728925134235 → False := by
    refine chunk_sound C [(1698290855420908785231706826315,1025,3389137339098822664210643681280,1024,2,[],[(607, 512), (487, 256), (281, 256), (127, 64), (13, 8)]), (1738378980844420842073137115919795,1025,3470476635237194408151699129630720,1024,2,[],[(751, 512), (607, 512), (487, 256), (383, 256), (127, 64), (13, 8)]), (65836137068357093232615685430691402385626533015,4097,131548250476575258863941683905118924169354936320,4096,2,[],[(3061, 2048), (1663, 1024), (1951, 1024), (1213, 1024), (751, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d95
    · exact d103
    · exact d111
  have d113 : ∀ X, Inv P X 129 128 2 [137, 257, 547] [(127, 64), (61, 32), (19, 16), (13, 8), (47, 32)] 40505748202029066485760 20445046324728925134235 → False := by
    refine chunk_sound C [(2260179426152457944664545015,513,4506831567950562053471600640,512,2,[547],[(487, 256), (227, 128), (127, 64), (13, 8), (47, 32)]), (3905003848023224700638885,257,7777103654789580765265920,256,2,[257, 547],[(191, 128), (127, 64), (61, 32), (19, 16), (13, 8), (47, 32)]), (1503467371581590967596239195,4097,3004554378633708035647733760,4096,2,[],[(487, 256), (151, 128), (127, 64), (13, 8), (47, 32)]), (1738094723204180112436720055,1025,3472476781863547811691233280,1024,2,[],[(563, 512), (151, 128), (127, 64), (61, 32), (13, 8)]), (2318488698270584839147383235,1025,4629969042484730415588311040,1024,2,[],[(751, 512), (151, 128), (127, 64), (61, 32), (13, 8)]), (3087201995034067695269485,1025,6156873726708418105835520,1024,2,[],[(151, 128), (127, 64), (61, 32), (13, 8), (47, 32)]), (20445046324728925134235,257,40505748202029066485760,256,2,[257, 547],[(127, 64), (61, 32), (19, 16), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d2
    · exact d27
    · exact d36
    · exact d42
    · exact d92
    · exact d94
    · exact d112
  have d114 : ∀ X, Inv P X 65 64 1 [137, 257, 547] [(61, 32), (19, 16), (13, 8), (47, 32)] 316451157828352081920 160984616730149016805 → False := by
    refine chunk_sound C [(547402610185261753855084379862635,65537,1094283529213262554924707364208640,65536,3,[],[(28927, 16384), (8191, 4096), (127, 64), (61, 32), (13, 8), (47, 32)]), (20445046324728925134235,129,40505748202029066485760,128,2,[137, 257, 547],[(127, 64), (61, 32), (19, 16), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d1
    · exact d113
  have d115 : ∀ X, Inv P X 513 512 2 [547] [(191, 128), (37, 32), (31, 16), (13, 8), (47, 32)] 37239155605091238543360 18650463711999395110835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d116 : ∀ X, Inv P X 65537 65536 3 [] [(15391, 8192), (8191, 4096), (7927, 4096), (6121, 4096), (751, 512)] 1595016756678905094802718265524690145968811336007680 797888406243320800071370184975792606891716047546635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d117 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (391711, 262144), (131071, 65536), (61561, 32768), (8191, 4096), (751, 512), (991, 512)] 125634888369886858257497961117433326838944363808669661583702069054252263669760 62846349289243806826700415061805066879394639573466390933036946283776495137535 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d118 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (61561, 32768), (12241, 8192), (8191, 4096), (751, 512), (991, 512)] 611749276422102861012043828665812486483395950829228321716263976960 306016749665490395717578593992189653281092222062859853329137964255 → False := by
    refine chunk_sound C [(62846349289243806826700415061805066879394639573466390933036946283776495137535,524289,125634888369886858257497961117433326838944363808669661583702069054252263669760,524288,3,[],[(524287, 262144), (391711, 262144), (131071, 65536), (61561, 32768), (8191, 4096), (751, 512), (991, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d117
  have d119 : ∀ X, Inv P X 65537 65536 3 [] [(61561, 32768), (12241, 8192), (8191, 4096), (751, 512), (991, 512)] 4667276584030936134430266026808261768214385611184908460359680 2334740329023890835635484538854435025910325106719715675695905 → False := by
    refine chunk_sound C [(306016749665490395717578593992189653281092222062859853329137964255,131073,611749276422102861012043828665812486483395950829228321716263976960,131072,3,[],[(131071, 65536), (61561, 32768), (12241, 8192), (8191, 4096), (751, 512), (991, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d118
  have d120 : ∀ X, Inv P X 16385 16384 2 [] [(15391, 8192), (12241, 8192), (8191, 4096), (751, 512), (991, 512)] 2462940859644696792453945132007222094721264931307520 1232112019783586465708798086828393755640405719442205 → False := by
    refine chunk_sound C [(2334740329023890835635484538854435025910325106719715675695905,65537,4667276584030936134430266026808261768214385611184908460359680,65536,3,[],[(61561, 32768), (12241, 8192), (8191, 4096), (751, 512), (991, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d119
  have d121 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (751, 512), (991, 512), (37, 32), (13, 8)] 260629328385494287486057412107960320 130438907527373366392530891390564005 → False := by
    refine chunk_sound C [(797888406243320800071370184975792606891716047546635,65537,1595016756678905094802718265524690145968811336007680,65536,3,[],[(15391, 8192), (8191, 4096), (7927, 4096), (6121, 4096), (751, 512)]), (1232112019783586465708798086828393755640405719442205,16385,2462940859644696792453945132007222094721264931307520,16384,2,[],[(15391, 8192), (12241, 8192), (8191, 4096), (751, 512), (991, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d116
    · exact d120
  have d122 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (16381, 8192), (6007, 4096), (6121, 4096), (7933, 4096), (1663, 1024), (37, 32)] 8904690618646405648770779477061310222024245857634017724113879040 4454401530774775601050787522390993800299906494844072434570424605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d123 : ∀ X, Inv P X 1025 1024 2 [] [(751, 512), (383, 256), (37, 32), (31, 16), (13, 8)] 56007690030057222769213440 28086328946981790648768605 → False := by
    refine chunk_sound C [(4454401530774775601050787522390993800299906494844072434570424605,262145,8904690618646405648770779477061310222024245857634017724113879040,262144,3,[],[(131071, 65536), (16381, 8192), (6007, 4096), (6121, 4096), (7933, 4096), (1663, 1024), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d122
  have d124 : ∀ X, Inv P X 9 8 1 [11, 23, 43, 47, 137, 257, 547] [(7, 4), (5, 4), (47, 32)] 569648541597696 344663977738465 → False := by
    refine chunk_sound C [(160984616730149016805,65,316451157828352081920,64,1,[137, 257, 547],[(61, 32), (19, 16), (13, 8), (47, 32)]), (18650463711999395110835,513,37239155605091238543360,512,2,[547],[(191, 128), (37, 32), (31, 16), (13, 8), (47, 32)]), (130438907527373366392530891390564005,4097,260629328385494287486057412107960320,4096,2,[],[(3061, 2048), (751, 512), (991, 512), (37, 32), (13, 8)]), (28086328946981790648768605,1025,56007690030057222769213440,1024,2,[],[(751, 512), (383, 256), (37, 32), (31, 16), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d114
    · exact d115
    · exact d121
    · exact d123
  have d125 : ∀ X, Inv P X 3 2 1 [11, 23, 43, 47, 137, 257, 547] [(47, 32)] 11867677949952 9847542221099 → False := by
    refine chunk_sound C [(344663977738465,9,569648541597696,8,1,[11, 23, 43, 47, 137, 257, 547],[(7, 4), (5, 4), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d124
  exact d125

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H1_R1.H2 := by
  refine ⟨63, fun n h hS he hcls hd47 hd103 => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have h47P : 47 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, hd47, hn0⟩⟩, by decide⟩
  have hn103 : 103 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := fun h103 => hd103 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp h103).1).2)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h47P hn103
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 257 ∣ 2 ^ m + 1 := dvd257 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h257P := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h43P := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257P (by norm_num)
  have h11P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43P (by norm_num)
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
      hno103 := hn103
      hz := h3P
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc257 := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.BoundNo103Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H1_R1.H2 := OMA.BoundNo103Search.step_proof
