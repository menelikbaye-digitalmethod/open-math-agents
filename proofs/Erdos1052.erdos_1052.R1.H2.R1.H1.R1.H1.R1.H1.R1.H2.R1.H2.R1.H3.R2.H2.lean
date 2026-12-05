import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2.H2

There is no unitary perfect number `n = 2 ^ a * 3 ^ 7 * (simple odd primes)` with `a ≥ 64` and
`a = 8 mod 16`, `61 ∣ n`, not `47 ∣ n`.

Credit: @aroth01. The base lemmas (`facts`, `path_bound`, `tail_bound`, `exists_child`, `kernel_balance_one`, ...)
are those of reduction `...R1.H2.R1.H1.R1`.

Setting. `P` is the set of simple odd primes (3 is not one of them). `547 ∣ 1 + 3 ^ 7` and `257 ∣ 2 ^ a + 1` are
simple primes that divide no `p + 1` ("closed"). Every simple prime `p` has `p + 1 = 2 ^ i * 3 ^ j * d` with `d` a
product of distinct simple primes, each dividing only this `p + 1`. Ledger: `3 ^ 8` does not divide the product of
the `p + 1`, because `3 ^ 7` exactly divides `n`. Balance: the product of the `1 + 1 / p` times
`(1 + 1 / 2 ^ a) * (2188 / 2187)` is `2`.

Proof. A search over lists `X` of known simple primes, window by window: at the start of the window of `N` every
simple prime below `N` is in `X` (`Inv`); inside it every simple prime below `2 * N - 1` is in `X` or among the
candidates still to be decided (`Win`).
* `cand_mem`: a simple prime `p` of the window `[N, 2 * N - 1)` outside `X` has all the odd prime factors of `p + 1`
  below `N`, hence in `X` and open (dividing no `x + 1` with `x` in `X`), so `p` is one of the finitely many
  candidates `2 ^ i * 3 ^ j * d - 1` listed by `genZ`.
* A candidate is skipped (`dead`) when it has a prime factor up to 47 or fails Fermat's test to the base 3 (a
  prime passes: `not_comp`), or is 3, or is a known member.
* `up_kill`: the weight of `X` alone is at least `2`.
* `low_kill`: the unknown simple primes are at least `N` and lie on disjoint paths (`path_bound`) that start at a
  parent of an open member of `X`, at a prime `q` with `3 ∣ q + 1` (the ledger bounds their number) or at a
  Mersenne prime (`tail_bound`); so their weight is at most
  `((N + 1) / (N - 1)) ^ (opens + ledger) * (N + 1) / (N - 3)`, which is too small.
* `search` runs this as a program: it splits on the first live candidate `y` of the window (`incl_win`: `y` is a
  simple prime and joins `X`; `excl_win`: it is not), and when no candidate is left it moves to the window of
  `2 * N - 1` (`adv_inv`). `sound` proves that `search ... = true` refutes the state.
The functions that the kernel evaluates are written with its own arithmetic on numerals (`Nat.mul`, `Nat.beq`,
`Nat.gcd`, ...), and the powers of two needed for the candidates are carried along instead of being recomputed
(`PN` for the window, one for each open member); Section 2 restates them in the usual notation.
The kernel evaluates the search (`decide +kernel`). To keep each evaluation small the search is cut into 98
pieces (Section 8): a piece stops at the window starts (`holes`) where other pieces begin. The cut was computed by
a script; nothing about it is trusted. All the pieces are steps of one theorem (`root_false`), because Lean reuses
memory between the steps of one proof but not between declarations.
-/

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

namespace OMA.P_Erdos1052_z3_e7_even_c3b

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
def isBad (v : ℕ) : Bool := or (Nat.beq v 3) (Nat.beq v 47)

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
  hz : 3 ∉ P
  hx47 : 47 ∉ P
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
  exact ⟨fun e => C.hz (e ▸ hp), fun e => C.hx47 (e ▸ hp)⟩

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

-- Section 8. The pieces of the search (written by a script; each `c` step is one kernel evaluation).

def x0 : List ℕ := [61, 31, 257, 43, 11, 23, 137, 547]
def x4 : List ℕ := [7, 5] ++ x0
def q4 : List (ℕ × ℕ) := [(7, 4), (5, 4), (61, 32)]
def x11 : List ℕ := [17, 13] ++ x4
def q11 : List (ℕ × ℕ) := [(17, 16), (13, 8), (5, 4), (61, 32)]
def x731 : List ℕ := [127, 79, 103] ++ x11
def q731 : List (ℕ × ℕ) := [(127, 64), (79, 64), (103, 64), (17, 16), (61, 32)]
def x5159 : List ℕ := [15607, 8191, 1951, 823] ++ x731
def q5159 : List (ℕ × ℕ) := [(15607, 8192), (8191, 4096), (823, 512), (127, 64), (79, 64), (17, 16)]
def x14970 : List ℕ := [8191, 313, 157, 79, 103] ++ x11
def q14970 : List (ℕ × ℕ) := [(8191, 4096), (313, 256), (103, 64), (17, 16), (61, 32)]
def x17653 : List ℕ := [262111, 131071, 40063, 13183] ++ x14970
def q17653 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (40063, 32768), (13183, 8192), (17, 16),
    (61, 32)]
def x32335 : List ℕ := [313, 157, 127, 79] ++ x11
def q32335 : List (ℕ × ℕ) := [(313, 256), (127, 64), (17, 16), (13, 8), (61, 32)]
def x43154 : List ℕ := [37, 19, 13] ++ x4
def q43154 : List (ℕ × ℕ) := [(37, 32), (13, 8), (61, 32)]
def x43512 : List ℕ := [8191, 3547, 887, 103] ++ x43154
def q43512 : List (ℕ × ℕ) := [(8191, 4096), (3547, 2048), (103, 64), (61, 32)]
def x52071 : List ℕ := [887, 103] ++ x43154
def q52071 : List (ℕ × ℕ) := [(887, 512), (103, 64), (61, 32)]
def x58302 : List ℕ := [13183, 8191, 6143] ++ x52071
def q58302 : List (ℕ × ℕ) := [(13183, 8192), (8191, 4096), (6143, 4096), (887, 512), (61, 32)]
def x65976 : List ℕ := [823, 103] ++ x43154
def q65976 : List (ℕ × ℕ) := [(823, 512), (37, 32), (61, 32)]
def x68042 : List ℕ := [131071, 8191, 4937] ++ x65976
def q68042 : List (ℕ × ℕ) := [(131071, 65536), (8191, 4096), (4937, 4096), (37, 32), (61, 32)]
def x83803 : List ℕ := [8191, 7103] ++ x65976
def q83803 : List (ℕ × ℕ) := [(8191, 4096), (7103, 4096), (823, 512), (61, 32)]
def x93219 : List ℕ := [8191, 6143] ++ x65976
def q93219 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (823, 512), (37, 32), (61, 32)]
def x100759 : List ℕ := [131071, 24571] ++ x93219
def q100759 : List (ℕ × ℕ) := [(131071, 65536), (24571, 16384), (8191, 4096), (823, 512), (37, 32), (61,
    32)]
def x105031 : List ℕ := [524287, 499711] ++ x100759
def q105031 : List (ℕ × ℕ) := [(524287, 262144), (499711, 262144), (131071, 65536), (24571, 16384), (8191,
    4096), (823, 512), (37, 32)]
def x118994 : List ℕ := [524287] ++ x100759
def q118994 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (24571, 16384), (8191, 4096), (823, 512),
    (37, 32), (61, 32)]
def x128843 : List ℕ := [1685503, 1048447, 786271, 1048573] ++ x118994
def q128843 : List (ℕ × ℕ) := [(1685503, 1048576), (1048447, 524288), (786271, 524288), (1048573, 524288),
    (131071, 65536), (37, 32), (61, 32)]
def x150539 : List ℕ := [1048447, 786271] ++ x118994
def q150539 : List (ℕ × ℕ) := [(1048447, 524288), (786271, 524288), (524287, 262144), (131071, 65536), (823,
    512), (37, 32), (61, 32)]
def x160693 : List ℕ := [2096893, 1948861, 974431, 1048447] ++ x118994
def q160693 : List (ℕ × ℕ) := [(2096893, 1048576), (1948861, 1048576), (524287, 262144), (131071, 65536),
    (24571, 16384), (61, 32)]
def x174861 : List ℕ := [24571] ++ x93219
def q174861 : List (ℕ × ℕ) := [(24571, 16384), (8191, 4096), (823, 512), (37, 32), (61, 32)]
def x182151 : List ℕ := [31231] ++ x93219
def q182151 : List (ℕ × ℕ) := [(31231, 16384), (8191, 4096), (6143, 4096), (823, 512), (37, 32)]
def x189146 : List ℕ := x93219
def q189146 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (823, 512), (37, 32), (61, 32)]
def x202228 : List ℕ := [127] ++ x43154
def q202228 : List (ℕ × ℕ) := [(127, 64), (37, 32), (13, 8), (61, 32)]
def x209286 : List ℕ := [1663, 443] ++ x202228
def q209286 : List (ℕ × ℕ) := [(1663, 1024), (443, 256), (127, 64), (61, 32)]
def x209288 : List ℕ := [2657] ++ x209286
def q209288 : List (ℕ × ℕ) := [(2657, 2048), (1663, 1024), (127, 64), (61, 32)]
def x222575 : List ℕ := [1951, 443] ++ x202228
def q222575 : List (ℕ × ℕ) := [(1951, 1024), (443, 256), (127, 64), (13, 8)]
def x222581 : List ℕ := [8191, 2657] ++ x222575
def q222581 : List (ℕ × ℕ) := [(8191, 4096), (2657, 2048), (1951, 1024), (127, 64), (13, 8)]
def x234436 : List ℕ := [8191, 3301] ++ x222575
def q234436 : List (ℕ × ℕ) := [(8191, 4096), (3301, 2048), (1951, 1024), (443, 256)]
def x248080 : List ℕ := [8191, 311] ++ x202228
def q248080 : List (ℕ × ℕ) := [(8191, 4096), (311, 256), (127, 64), (37, 32), (61, 32)]
def x257292 : List ℕ := [131071, 37591] ++ x248080
def q257292 : List (ℕ × ℕ) := [(131071, 65536), (37591, 32768), (8191, 4096), (311, 256), (61, 32)]
def x273922 : List ℕ := [383] ++ x202228
def q273922 : List (ℕ × ℕ) := [(383, 256), (127, 64), (37, 32), (13, 8), (61, 32)]
def x278672 : List ℕ := [1531] ++ x273922
def q278672 : List (ℕ × ℕ) := [(1531, 1024), (127, 64), (37, 32), (13, 8), (61, 32)]
def x285806 : List ℕ := [15391] ++ x278672
def q285806 : List (ℕ × ℕ) := [(15391, 8192), (1531, 1024), (127, 64), (61, 32)]
def x287585 : List ℕ := [524287, 246247, 131071, 30781] ++ x285806
def q287585 : List (ℕ × ℕ) := [(524287, 262144), (246247, 131072), (131071, 65536), (1531, 1024), (127, 64),
    (61, 32)]
def x309854 : List ℕ := [1663] ++ x273922
def q309854 : List (ℕ × ℕ) := [(1663, 1024), (383, 256), (127, 64), (37, 32), (61, 32)]
def x315456 : List ℕ := [1048447, 131071, 31231, 8191] ++ x309854
def q315456 : List (ℕ × ℕ) := [(1048447, 524288), (131071, 65536), (31231, 16384), (1663, 1024), (383, 256),
    (127, 64), (37, 32)]
def x315734 : List ℕ := [25100287, 2096893] ++ x315456
def q315734 : List (ℕ × ℕ) := [(25100287, 16777216), (2096893, 1048576), (131071, 65536), (31231, 16384),
    (1663, 1024), (127, 64), (37, 32)]
def x330346 : List ℕ := [31231, 8191] ++ x309854
def q330346 : List (ℕ × ℕ) := [(31231, 16384), (8191, 4096), (1663, 1024), (383, 256), (127, 64), (37, 32)]
def x339384 : List ℕ := [131071, 36767, 8191] ++ x309854
def q339384 : List (ℕ × ℕ) := [(131071, 65536), (36767, 32768), (8191, 4096), (1663, 1024), (127, 64), (37,
    32), (61, 32)]
def x347868 : List ℕ := [48767, 8191] ++ x309854
def q347868 : List (ℕ × ℕ) := [(48767, 32768), (8191, 4096), (1663, 1024), (383, 256), (37, 32), (61, 32)]
def x357072 : List ℕ := [37591, 8191] ++ x309854
def q357072 : List (ℕ × ℕ) := [(37591, 32768), (8191, 4096), (1663, 1024), (383, 256), (61, 32)]
def x361345 : List ℕ := [98047] ++ x357072
def q361345 : List (ℕ × ℕ) := [(98047, 65536), (37591, 32768), (8191, 4096), (1663, 1024), (61, 32)]
def x368854 : List ℕ := [262111, 131071] ++ x357072
def q368854 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (37591, 32768), (1663, 1024), (383, 256),
    (61, 32)]
def x379356 : List ℕ := [4811647, 1048573, 524287] ++ x368854
def q379356 : List (ℕ × ℕ) := [(4811647, 4194304), (1048573, 524288), (262111, 131072), (131071, 65536),
    (1663, 1024), (383, 256), (61, 32)]
def x387133 : List ℕ := [7995391, 1048573, 524287] ++ x368854
def q387133 : List (ℕ × ℕ) := [(7995391, 4194304), (1048573, 524288), (262111, 131072), (131071, 65536),
    (37591, 32768), (1663, 1024), (383, 256)]
def x399075 : List ℕ := [524287] ++ x368854
def q399075 : List (ℕ × ℕ) := [(524287, 262144), (262111, 131072), (131071, 65536), (37591, 32768), (1663,
    1024), (383, 256), (61, 32)]
def x402339 : List ℕ := [1568767] ++ x399075
def q402339 : List (ℕ × ℕ) := [(1568767, 1048576), (524287, 262144), (262111, 131072), (131071, 65536),
    (37591, 32768), (1663, 1024), (61, 32)]
def x404212 : List ℕ := [4194271] ++ x402339
def q404212 : List (ℕ × ℕ) := [(4194271, 2097152), (1568767, 1048576), (524287, 262144), (262111, 131072),
    (37591, 32768), (1663, 1024), (61, 32)]
def x421803 : List ℕ := [524287, 374783, 131071] ++ x357072
def q421803 : List (ℕ × ℕ) := [(524287, 262144), (374783, 262144), (131071, 65536), (37591, 32768), (8191,
    4096), (1663, 1024), (383, 256)]
def x428613 : List ℕ := [524287, 499711, 131071] ++ x357072
def q428613 : List (ℕ × ℕ) := [(524287, 262144), (499711, 262144), (131071, 65536), (37591, 32768), (8191,
    4096), (1663, 1024), (383, 256)]
def x433788 : List ℕ := [1048447, 1048573] ++ x428613
def q433788 : List (ℕ × ℕ) := [(1048447, 524288), (1048573, 524288), (499711, 262144), (131071, 65536),
    (37591, 32768), (1663, 1024), (383, 256)]
def x448629 : List ℕ := [524287, 131071] ++ x357072
def q448629 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (37591, 32768), (8191, 4096), (1663, 1024),
    (383, 256), (61, 32)]
def x457833 : List ℕ := [8191] ++ x309854
def q457833 : List (ℕ × ℕ) := [(8191, 4096), (1663, 1024), (383, 256), (127, 64), (37, 32), (61, 32)]
def x475986 : List ℕ := [6143, 1951] ++ x273922
def q475986 : List (ℕ × ℕ) := [(6143, 4096), (1951, 1024), (383, 256), (127, 64), (37, 32), (13, 8)]
def x483229 : List ℕ := [24571] ++ x475986
def q483229 : List (ℕ × ℕ) := [(24571, 16384), (1951, 1024), (383, 256), (127, 64), (37, 32), (13, 8)]
def x492513 : List ℕ := [8191, 1951] ++ x273922
def q492513 : List (ℕ × ℕ) := [(8191, 4096), (1951, 1024), (383, 256), (127, 64), (37, 32), (13, 8)]
def x493606 : List ℕ := [15607, 16381] ++ x492513
def q493606 : List (ℕ × ℕ) := [(15607, 8192), (16381, 8192), (383, 256), (127, 64), (37, 32), (13, 8)]
def x504778 : List ℕ := [16381] ++ x492513
def q504778 : List (ℕ × ℕ) := [(16381, 8192), (1951, 1024), (383, 256), (127, 64), (37, 32), (13, 8)]
def x518257 : List ℕ := [15607] ++ x492513
def q518257 : List (ℕ × ℕ) := [(15607, 8192), (8191, 4096), (383, 256), (127, 64), (37, 32), (13, 8)]
def x524353 : List ℕ := [37591] ++ x518257
def q524353 : List (ℕ × ℕ) := [(37591, 32768), (15607, 8192), (8191, 4096), (383, 256), (13, 8)]
def x529616 : List ℕ := [262111, 131071, 98047, 75181] ++ x524353
def q529616 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (98047, 65536), (75181, 65536), (15607,
    8192), (13, 8)]
def x543168 : List ℕ := [131071, 98047, 75181] ++ x524353
def q543168 : List (ℕ × ℕ) := [(131071, 65536), (98047, 65536), (75181, 65536), (15607, 8192), (8191, 4096),
    (13, 8)]
def x561899 : List ℕ := [9397] ++ x492513
def q561899 : List (ℕ × ℕ) := [(9397, 8192), (8191, 4096), (1951, 1024), (383, 256), (13, 8)]
def x566672 : List ℕ := [524287, 131071, 98047] ++ x561899
def q566672 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (98047, 65536), (9397, 8192), (8191, 4096),
    (1951, 1024), (13, 8)]
def x580464 : List ℕ := [15391] ++ x492513
def q580464 : List (ℕ × ℕ) := [(15391, 8192), (8191, 4096), (1951, 1024), (383, 256), (127, 64)]
def x584981 : List ℕ := [61561, 30781] ++ x580464
def q584981 : List (ℕ × ℕ) := [(61561, 32768), (8191, 4096), (1951, 1024), (383, 256), (127, 64)]
def x588312 : List ℕ := [123121] ++ x584981
def q588312 : List (ℕ × ℕ) := [(123121, 65536), (8191, 4096), (1951, 1024), (383, 256), (127, 64)]
def x601488 : List ℕ := [131071] ++ x584981
def q601488 : List (ℕ × ℕ) := [(131071, 65536), (61561, 32768), (8191, 4096), (1951, 1024), (383, 256), (127,
    64)]
def x607963 : List ℕ := [262111] ++ x601488
def q607963 : List (ℕ × ℕ) := [(262111, 131072), (131071, 65536), (61561, 32768), (1951, 1024), (383, 256),
    (127, 64)]
def x618649 : List ℕ := [524287, 249727] ++ x601488
def q618649 : List (ℕ × ℕ) := [(524287, 262144), (249727, 131072), (131071, 65536), (61561, 32768), (8191,
    4096), (383, 256), (127, 64)]
def x627842 : List ℕ := x601488
def q627842 : List (ℕ × ℕ) := [(131071, 65536), (61561, 32768), (8191, 4096), (1951, 1024), (383, 256), (127,
    64)]
def x637546 : List ℕ := [30781] ++ x580464
def q637546 : List (ℕ × ℕ) := [(30781, 16384), (8191, 4096), (1951, 1024), (383, 256), (127, 64)]
def x650379 : List ℕ := [1951] ++ x273922
def q650379 : List (ℕ × ℕ) := [(1951, 1024), (383, 256), (127, 64), (37, 32), (13, 8)]
def x657560 : List ℕ := x273922
def q657560 : List (ℕ × ℕ) := [(383, 256), (127, 64), (37, 32), (13, 8), (61, 32)]
def x658650 : List ℕ := [8191, 2297] ++ x657560
def q658650 : List (ℕ × ℕ) := [(8191, 4096), (2297, 2048), (127, 64), (37, 32), (13, 8), (61, 32)]
def x658894 : List ℕ := [9187, 16381] ++ x658650
def q658894 : List (ℕ × ℕ) := [(9187, 8192), (16381, 8192), (127, 64), (37, 32), (13, 8), (61, 32)]
def x677144 : List ℕ := [8191, 6143, 3301] ++ x657560
def q677144 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (3301, 2048), (383, 256), (37, 32), (61, 32)]
def x693946 : List ℕ := [8191, 887, 487] ++ x202228
def q693946 : List (ℕ × ℕ) := [(8191, 4096), (887, 512), (487, 256), (127, 64), (13, 8)]
def x694289 : List ℕ := [524287, 131071, 16381] ++ x693946
def q694289 : List (ℕ × ℕ) := [(524287, 262144), (131071, 65536), (16381, 8192), (887, 512), (487, 256),
    (127, 64), (13, 8)]
def x694320 : List ℕ := [4194271, 1048573] ++ x694289
def q694320 : List (ℕ × ℕ) := [(4194271, 2097152), (1048573, 524288), (16381, 8192), (887, 512), (487, 256),
    (127, 64), (13, 8)]
def x714276 : List ℕ := [15583] ++ x693946
def q714276 : List (ℕ × ℕ) := [(15583, 8192), (8191, 4096), (887, 512), (127, 64), (13, 8)]
def x728605 : List ℕ := [487] ++ x202228
def q728605 : List (ℕ × ℕ) := [(487, 256), (127, 64), (37, 32), (13, 8)]
def x729948 : List ℕ := [8191, 4603, 1151] ++ x728605
def q729948 : List (ℕ × ℕ) := [(8191, 4096), (4603, 4096), (487, 256), (127, 64), (37, 32), (13, 8)]
def x745258 : List ℕ := [1523] ++ x728605
def q745258 : List (ℕ × ℕ) := [(1523, 1024), (487, 256), (37, 32), (13, 8)]
def x752064 : List ℕ := [15391, 15583, 8191, 6091, 6143] ++ x745258
def q752064 : List (ℕ × ℕ) := [(15391, 8192), (15583, 8192), (8191, 4096), (6091, 4096), (6143, 4096)]
def x756036 : List ℕ := [131071, 123127, 49141, 24571] ++ x752064
def q756036 : List (ℕ × ℕ) := [(131071, 65536), (123127, 65536), (49141, 32768), (15583, 8192), (8191, 4096),
    (6091, 4096)]
def x771312 : List ℕ := [8191, 6143, 5843, 1663] ++ x728605
def q771312 : List (ℕ × ℕ) := [(8191, 4096), (6143, 4096), (5843, 4096), (1663, 1024), (127, 64), (37, 32)]
def x782727 : List ℕ := x202228
def q782727 : List (ℕ × ℕ) := [(127, 64), (37, 32), (13, 8), (61, 32)]
def x782944 : List ℕ := [8191, 3547, 1951, 887, 761] ++ x782727
def q782944 : List (ℕ × ℕ) := [(8191, 4096), (3547, 2048), (1951, 1024), (761, 512), (13, 8)]
def x797956 : List ℕ := [1531, 487, 383, 191] ++ x43154
def q797956 : List (ℕ × ℕ) := [(1531, 1024), (487, 256), (191, 128), (37, 32), (13, 8)]
def x798001 : List ℕ := [8191, 6121, 3061] ++ x797956
def q798001 : List (ℕ × ℕ) := [(8191, 4096), (6121, 4096), (487, 256), (191, 128), (37, 32), (13, 8)]
def x817381 : List ℕ := [127, 73, 37, 19, 17] ++ x4
def q817381 : List (ℕ × ℕ) := [(127, 64), (73, 64), (17, 16), (7, 4), (61, 32)]
def x820456 : List ℕ := [8191, 487, 223] ++ x817381
def q820456 : List (ℕ × ℕ) := [(8191, 4096), (487, 256), (223, 128), (127, 64), (73, 64), (17, 16)]
def x827642 : List ℕ := [8191, 1951, 1087, 1783, 223] ++ x817381
def q827642 : List (ℕ × ℕ) := [(8191, 4096), (1951, 1024), (1087, 1024), (1783, 1024), (127, 64), (73, 64)]
def x839649 : List ℕ := [541, 271] ++ x817381
def q839649 : List (ℕ × ℕ) := [(541, 512), (127, 64), (73, 64), (7, 4), (61, 32)]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have c839649 : search []
      100000 1025 1024 2 [] q839649 (succProd x839649) x839649.prod
      (genZ 1025 q839649 (succProd x839649) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d839649 : ∀ X, Inv P X 1025 1024 2 [] q839649 (succProd x839649) x839649.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c839649
  have c827642 : search []
      100000 8193 8192 2 [] q827642 (succProd x827642) x827642.prod
      (genZ 8193 q827642 (succProd x827642) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d827642 : ∀ X, Inv P X 8193 8192 2 [] q827642 (succProd x827642) x827642.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c827642
  have c820456 : search []
      100000 16385 16384 2 [] q820456 (succProd x820456) x820456.prod
      (genZ 16385 q820456 (succProd x820456) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d820456 : ∀ X, Inv P X 16385 16384 2 [] q820456 (succProd x820456) x820456.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c820456
  have c817381 : search [(x820456.prod, 16385, succProd x820456, 16384, 2, [], q820456),
      (x827642.prod, 8193, succProd x827642, 8192, 2, [], q827642),
      (x839649.prod, 1025, succProd x839649, 1024, 2, [], q839649)]
      100000 129 128 2 [257, 137, 547] q817381 (succProd x817381) x817381.prod
      (genZ 129 q817381 (succProd x817381) 8 1 (2 * 128) []) = true := by
    decide +kernel
  have d817381 : ∀ X, Inv P X 129 128 2 [257, 137, 547] q817381 (succProd x817381) x817381.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d820456
      · exact d827642
      · exact d839649) _ _ _ _ _ _ _ _ (by norm_num) c817381
  have c798001 : search []
      100000 8193 8192 2 [] q798001 (succProd x798001) x798001.prod
      (genZ 8193 q798001 (succProd x798001) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d798001 : ∀ X, Inv P X 8193 8192 2 [] q798001 (succProd x798001) x798001.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c798001
  have c797956 : search [(x798001.prod, 8193, succProd x798001, 8192, 2, [], q798001)]
      100000 2049 2048 2 [] q797956 (succProd x797956) x797956.prod
      (genZ 2049 q797956 (succProd x797956) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d797956 : ∀ X, Inv P X 2049 2048 2 [] q797956 (succProd x797956) x797956.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d798001) _ _ _ _ _ _ _ _ (by norm_num) c797956
  have c782944 : search []
      100000 65537 65536 3 [] q782944 (succProd x782944) x782944.prod
      (genZ 65537 q782944 (succProd x782944) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d782944 : ∀ X, Inv P X 65537 65536 3 [] q782944 (succProd x782944) x782944.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c782944
  have c782727 : search [(x782944.prod, 65537, succProd x782944, 65536, 3, [], q782944)]
      100000 513 512 2 [547] q782727 (succProd x782727) x782727.prod
      (genZ 513 q782727 (succProd x782727) 8 1 (2 * 512) []) = true := by
    decide +kernel
  have d782727 : ∀ X, Inv P X 513 512 2 [547] q782727 (succProd x782727) x782727.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d782944) _ _ _ _ _ _ _ _ (by norm_num) c782727
  have c771312 : search []
      100000 8193 8192 2 [] q771312 (succProd x771312) x771312.prod
      (genZ 8193 q771312 (succProd x771312) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d771312 : ∀ X, Inv P X 8193 8192 2 [] q771312 (succProd x771312) x771312.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c771312
  have c756036 : search []
      100000 131073 131072 3 [] q756036 (succProd x756036) x756036.prod
      (genZ 131073 q756036 (succProd x756036) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d756036 : ∀ X, Inv P X 131073 131072 3 [] q756036 (succProd x756036) x756036.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c756036
  have c752064 : search [(x756036.prod, 131073, succProd x756036, 131072, 3, [], q756036)]
      100000 16385 16384 2 [] q752064 (succProd x752064) x752064.prod
      (genZ 16385 q752064 (succProd x752064) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d752064 : ∀ X, Inv P X 16385 16384 2 [] q752064 (succProd x752064) x752064.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d756036) _ _ _ _ _ _ _ _ (by norm_num) c752064
  have c745258 : search [(x752064.prod, 16385, succProd x752064, 16384, 2, [], q752064)]
      100000 4097 4096 2 [] q745258 (succProd x745258) x745258.prod
      (genZ 4097 q745258 (succProd x745258) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d745258 : ∀ X, Inv P X 4097 4096 2 [] q745258 (succProd x745258) x745258.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d752064) _ _ _ _ _ _ _ _ (by norm_num) c745258
  have c729948 : search []
      100000 8193 8192 2 [] q729948 (succProd x729948) x729948.prod
      (genZ 8193 q729948 (succProd x729948) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d729948 : ∀ X, Inv P X 8193 8192 2 [] q729948 (succProd x729948) x729948.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c729948
  have c728605 : search [(x729948.prod, 8193, succProd x729948, 8192, 2, [], q729948),
      (x745258.prod, 4097, succProd x745258, 4096, 2, [], q745258),
      (x771312.prod, 8193, succProd x771312, 8192, 2, [], q771312)]
      100000 1025 1024 2 [] q728605 (succProd x728605) x728605.prod
      (genZ 1025 q728605 (succProd x728605) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d728605 : ∀ X, Inv P X 1025 1024 2 [] q728605 (succProd x728605) x728605.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d729948
      · exact d745258
      · exact d771312) _ _ _ _ _ _ _ _ (by norm_num) c728605
  have c714276 : search []
      100000 131073 131072 3 [] q714276 (succProd x714276) x714276.prod
      (genZ 131073 q714276 (succProd x714276) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d714276 : ∀ X, Inv P X 131073 131072 3 [] q714276 (succProd x714276) x714276.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c714276
  have c694320 : search []
      100000 16777217 16777216 4 [] q694320 (succProd x694320) x694320.prod
      (genZ 16777217 q694320 (succProd x694320) 8 1 (2 * 16777216) []) = true := by
    decide +kernel
  have d694320 : ∀ X, Inv P X 16777217 16777216 4 [] q694320 (succProd x694320) x694320.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c694320
  have c694289 : search [(x694320.prod, 16777217, succProd x694320, 16777216, 4, [], q694320)]
      100000 524289 524288 3 [] q694289 (succProd x694289) x694289.prod
      (genZ 524289 q694289 (succProd x694289) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d694289 : ∀ X, Inv P X 524289 524288 3 [] q694289 (succProd x694289) x694289.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d694320) _ _ _ _ _ _ _ _ (by norm_num) c694289
  have c693946 : search [(x694289.prod, 524289, succProd x694289, 524288, 3, [], q694289),
      (x714276.prod, 131073, succProd x714276, 131072, 3, [], q714276)]
      100000 8193 8192 2 [] q693946 (succProd x693946) x693946.prod
      (genZ 8193 q693946 (succProd x693946) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d693946 : ∀ X, Inv P X 8193 8192 2 [] q693946 (succProd x693946) x693946.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d694289
      · exact d714276) _ _ _ _ _ _ _ _ (by norm_num) c693946
  have c677144 : search []
      100000 8193 8192 2 [] q677144 (succProd x677144) x677144.prod
      (genZ 8193 q677144 (succProd x677144) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d677144 : ∀ X, Inv P X 8193 8192 2 [] q677144 (succProd x677144) x677144.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c677144
  have c658894 : search []
      100000 32769 32768 3 [] q658894 (succProd x658894) x658894.prod
      (genZ 32769 q658894 (succProd x658894) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d658894 : ∀ X, Inv P X 32769 32768 3 [] q658894 (succProd x658894) x658894.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c658894
  have c658650 : search [(x658894.prod, 32769, succProd x658894, 32768, 3, [], q658894)]
      100000 8193 8192 2 [] q658650 (succProd x658650) x658650.prod
      (genZ 8193 q658650 (succProd x658650) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d658650 : ∀ X, Inv P X 8193 8192 2 [] q658650 (succProd x658650) x658650.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d658894) _ _ _ _ _ _ _ _ (by norm_num) c658650
  have c657560 : search [(x658650.prod, 8193, succProd x658650, 8192, 2, [], q658650),
      (x677144.prod, 8193, succProd x677144, 8192, 2, [], q677144)]
      100000 2049 2048 2 [] q657560 (succProd x657560) x657560.prod
      (genZ 2049 q657560 (succProd x657560) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d657560 : ∀ X, Inv P X 2049 2048 2 [] q657560 (succProd x657560) x657560.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d658650
      · exact d677144) _ _ _ _ _ _ _ _ (by norm_num) c657560
  have c650379 : search []
      100000 8193 8192 2 [] q650379 (succProd x650379) x650379.prod
      (genZ 8193 q650379 (succProd x650379) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d650379 : ∀ X, Inv P X 8193 8192 2 [] q650379 (succProd x650379) x650379.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c650379
  have c637546 : search []
      100000 65537 65536 3 [] q637546 (succProd x637546) x637546.prod
      (genZ 65537 q637546 (succProd x637546) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d637546 : ∀ X, Inv P X 65537 65536 3 [] q637546 (succProd x637546) x637546.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c637546
  have c627842 : search []
      100000 262145 262144 3 [] q627842 (succProd x627842) x627842.prod
      (genZ 262145 q627842 (succProd x627842) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d627842 : ∀ X, Inv P X 262145 262144 3 [] q627842 (succProd x627842) x627842.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c627842
  have c618649 : search []
      100000 524289 524288 3 [] q618649 (succProd x618649) x618649.prod
      (genZ 524289 q618649 (succProd x618649) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d618649 : ∀ X, Inv P X 524289 524288 3 [] q618649 (succProd x618649) x618649.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c618649
  have c607963 : search []
      100000 262145 262144 3 [] q607963 (succProd x607963) x607963.prod
      (genZ 262145 q607963 (succProd x607963) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d607963 : ∀ X, Inv P X 262145 262144 3 [] q607963 (succProd x607963) x607963.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c607963
  have c601488 : search [(x607963.prod, 262145, succProd x607963, 262144, 3, [], q607963),
      (x618649.prod, 524289, succProd x618649, 524288, 3, [], q618649),
      (x627842.prod, 262145, succProd x627842, 262144, 3, [], q627842)]
      100000 131073 131072 3 [] q601488 (succProd x601488) x601488.prod
      (genZ 131073 q601488 (succProd x601488) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d601488 : ∀ X, Inv P X 131073 131072 3 [] q601488 (succProd x601488) x601488.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d607963
      · exact d618649
      · exact d627842) _ _ _ _ _ _ _ _ (by norm_num) c601488
  have c588312 : search []
      100000 131073 131072 3 [] q588312 (succProd x588312) x588312.prod
      (genZ 131073 q588312 (succProd x588312) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d588312 : ∀ X, Inv P X 131073 131072 3 [] q588312 (succProd x588312) x588312.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c588312
  have c584981 : search [(x588312.prod, 131073, succProd x588312, 131072, 3, [], q588312),
      (x601488.prod, 131073, succProd x601488, 131072, 3, [], q601488)]
      100000 65537 65536 3 [] q584981 (succProd x584981) x584981.prod
      (genZ 65537 q584981 (succProd x584981) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d584981 : ∀ X, Inv P X 65537 65536 3 [] q584981 (succProd x584981) x584981.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d588312
      · exact d601488) _ _ _ _ _ _ _ _ (by norm_num) c584981
  have c580464 : search [(x584981.prod, 65537, succProd x584981, 65536, 3, [], q584981),
      (x637546.prod, 65537, succProd x637546, 65536, 3, [], q637546)]
      100000 16385 16384 2 [] q580464 (succProd x580464) x580464.prod
      (genZ 16385 q580464 (succProd x580464) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d580464 : ∀ X, Inv P X 16385 16384 2 [] q580464 (succProd x580464) x580464.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d584981
      · exact d637546) _ _ _ _ _ _ _ _ (by norm_num) c580464
  have c566672 : search []
      100000 524289 524288 3 [] q566672 (succProd x566672) x566672.prod
      (genZ 524289 q566672 (succProd x566672) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d566672 : ∀ X, Inv P X 524289 524288 3 [] q566672 (succProd x566672) x566672.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c566672
  have c561899 : search [(x566672.prod, 524289, succProd x566672, 524288, 3, [], q566672)]
      100000 65537 65536 3 [] q561899 (succProd x561899) x561899.prod
      (genZ 65537 q561899 (succProd x561899) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d561899 : ∀ X, Inv P X 65537 65536 3 [] q561899 (succProd x561899) x561899.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d566672) _ _ _ _ _ _ _ _ (by norm_num) c561899
  have c543168 : search []
      100000 262145 262144 3 [] q543168 (succProd x543168) x543168.prod
      (genZ 262145 q543168 (succProd x543168) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d543168 : ∀ X, Inv P X 262145 262144 3 [] q543168 (succProd x543168) x543168.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c543168
  have c529616 : search []
      100000 262145 262144 3 [] q529616 (succProd x529616) x529616.prod
      (genZ 262145 q529616 (succProd x529616) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d529616 : ∀ X, Inv P X 262145 262144 3 [] q529616 (succProd x529616) x529616.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c529616
  have c524353 : search [(x529616.prod, 262145, succProd x529616, 262144, 3, [], q529616),
      (x543168.prod, 262145, succProd x543168, 262144, 3, [], q543168)]
      100000 65537 65536 3 [] q524353 (succProd x524353) x524353.prod
      (genZ 65537 q524353 (succProd x524353) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d524353 : ∀ X, Inv P X 65537 65536 3 [] q524353 (succProd x524353) x524353.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d529616
      · exact d543168) _ _ _ _ _ _ _ _ (by norm_num) c524353
  have c518257 : search [(x524353.prod, 65537, succProd x524353, 65536, 3, [], q524353)]
      100000 32769 32768 3 [] q518257 (succProd x518257) x518257.prod
      (genZ 32769 q518257 (succProd x518257) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d518257 : ∀ X, Inv P X 32769 32768 3 [] q518257 (succProd x518257) x518257.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d524353) _ _ _ _ _ _ _ _ (by norm_num) c518257
  have c504778 : search []
      100000 16385 16384 2 [] q504778 (succProd x504778) x504778.prod
      (genZ 16385 q504778 (succProd x504778) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d504778 : ∀ X, Inv P X 16385 16384 2 [] q504778 (succProd x504778) x504778.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c504778
  have c493606 : search []
      100000 262145 262144 3 [] q493606 (succProd x493606) x493606.prod
      (genZ 262145 q493606 (succProd x493606) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d493606 : ∀ X, Inv P X 262145 262144 3 [] q493606 (succProd x493606) x493606.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c493606
  have c492513 : search [(x493606.prod, 262145, succProd x493606, 262144, 3, [], q493606),
      (x504778.prod, 16385, succProd x504778, 16384, 2, [], q504778),
      (x518257.prod, 32769, succProd x518257, 32768, 3, [], q518257),
      (x561899.prod, 65537, succProd x561899, 65536, 3, [], q561899),
      (x580464.prod, 16385, succProd x580464, 16384, 2, [], q580464)]
      100000 8193 8192 2 [] q492513 (succProd x492513) x492513.prod
      (genZ 8193 q492513 (succProd x492513) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d492513 : ∀ X, Inv P X 8193 8192 2 [] q492513 (succProd x492513) x492513.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d493606
      · exact d504778
      · exact d518257
      · exact d561899
      · exact d580464) _ _ _ _ _ _ _ _ (by norm_num) c492513
  have c483229 : search []
      100000 32769 32768 3 [] q483229 (succProd x483229) x483229.prod
      (genZ 32769 q483229 (succProd x483229) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d483229 : ∀ X, Inv P X 32769 32768 3 [] q483229 (succProd x483229) x483229.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c483229
  have c475986 : search [(x483229.prod, 32769, succProd x483229, 32768, 3, [], q483229)]
      100000 8193 8192 2 [] q475986 (succProd x475986) x475986.prod
      (genZ 8193 q475986 (succProd x475986) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d475986 : ∀ X, Inv P X 8193 8192 2 [] q475986 (succProd x475986) x475986.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d483229) _ _ _ _ _ _ _ _ (by norm_num) c475986
  have c457833 : search []
      100000 65537 65536 3 [] q457833 (succProd x457833) x457833.prod
      (genZ 65537 q457833 (succProd x457833) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d457833 : ∀ X, Inv P X 65537 65536 3 [] q457833 (succProd x457833) x457833.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c457833
  have c448629 : search []
      100000 524289 524288 3 [] q448629 (succProd x448629) x448629.prod
      (genZ 524289 q448629 (succProd x448629) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d448629 : ∀ X, Inv P X 524289 524288 3 [] q448629 (succProd x448629) x448629.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c448629
  have c433788 : search []
      100000 1048577 1048576 3 [] q433788 (succProd x433788) x433788.prod
      (genZ 1048577 q433788 (succProd x433788) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d433788 : ∀ X, Inv P X 1048577 1048576 3 [] q433788 (succProd x433788) x433788.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c433788
  have c428613 : search [(x433788.prod, 1048577, succProd x433788, 1048576, 3, [], q433788)]
      100000 524289 524288 3 [] q428613 (succProd x428613) x428613.prod
      (genZ 524289 q428613 (succProd x428613) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d428613 : ∀ X, Inv P X 524289 524288 3 [] q428613 (succProd x428613) x428613.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d433788) _ _ _ _ _ _ _ _ (by norm_num) c428613
  have c421803 : search []
      100000 524289 524288 3 [] q421803 (succProd x421803) x421803.prod
      (genZ 524289 q421803 (succProd x421803) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d421803 : ∀ X, Inv P X 524289 524288 3 [] q421803 (succProd x421803) x421803.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c421803
  have c404212 : search []
      100000 4194305 4194304 3 [] q404212 (succProd x404212) x404212.prod
      (genZ 4194305 q404212 (succProd x404212) 8 1 (2 * 4194304) []) = true := by
    decide +kernel
  have d404212 : ∀ X, Inv P X 4194305 4194304 3 [] q404212 (succProd x404212) x404212.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c404212
  have c402339 : search [(x404212.prod, 4194305, succProd x404212, 4194304, 3, [], q404212)]
      100000 2097153 2097152 3 [] q402339 (succProd x402339) x402339.prod
      (genZ 2097153 q402339 (succProd x402339) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d402339 : ∀ X, Inv P X 2097153 2097152 3 [] q402339 (succProd x402339) x402339.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d404212) _ _ _ _ _ _ _ _ (by norm_num) c402339
  have c399075 : search [(x402339.prod, 2097153, succProd x402339, 2097152, 3, [], q402339)]
      100000 1048577 1048576 3 [] q399075 (succProd x399075) x399075.prod
      (genZ 1048577 q399075 (succProd x399075) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d399075 : ∀ X, Inv P X 1048577 1048576 3 [] q399075 (succProd x399075) x399075.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d402339) _ _ _ _ _ _ _ _ (by norm_num) c399075
  have c387133 : search []
      100000 8388609 8388608 4 [] q387133 (succProd x387133) x387133.prod
      (genZ 8388609 q387133 (succProd x387133) 8 1 (2 * 8388608) []) = true := by
    decide +kernel
  have d387133 : ∀ X, Inv P X 8388609 8388608 4 [] q387133 (succProd x387133) x387133.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c387133
  have c379356 : search []
      100000 33554433 33554432 4 [] q379356 (succProd x379356) x379356.prod
      (genZ 33554433 q379356 (succProd x379356) 8 1 (2 * 33554432) []) = true := by
    decide +kernel
  have d379356 : ∀ X, Inv P X 33554433 33554432 4 [] q379356 (succProd x379356) x379356.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c379356
  have c368854 : search [(x379356.prod, 33554433, succProd x379356, 33554432, 4, [], q379356),
      (x387133.prod, 8388609, succProd x387133, 8388608, 4, [], q387133),
      (x399075.prod, 1048577, succProd x399075, 1048576, 3, [], q399075)]
      100000 262145 262144 3 [] q368854 (succProd x368854) x368854.prod
      (genZ 262145 q368854 (succProd x368854) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d368854 : ∀ X, Inv P X 262145 262144 3 [] q368854 (succProd x368854) x368854.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d379356
      · exact d387133
      · exact d399075) _ _ _ _ _ _ _ _ (by norm_num) c368854
  have c361345 : search []
      100000 131073 131072 3 [] q361345 (succProd x361345) x361345.prod
      (genZ 131073 q361345 (succProd x361345) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d361345 : ∀ X, Inv P X 131073 131072 3 [] q361345 (succProd x361345) x361345.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c361345
  have c357072 : search [(x361345.prod, 131073, succProd x361345, 131072, 3, [], q361345),
      (x368854.prod, 262145, succProd x368854, 262144, 3, [], q368854),
      (x421803.prod, 524289, succProd x421803, 524288, 3, [], q421803),
      (x428613.prod, 524289, succProd x428613, 524288, 3, [], q428613),
      (x448629.prod, 524289, succProd x448629, 524288, 3, [], q448629)]
      100000 65537 65536 3 [] q357072 (succProd x357072) x357072.prod
      (genZ 65537 q357072 (succProd x357072) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d357072 : ∀ X, Inv P X 65537 65536 3 [] q357072 (succProd x357072) x357072.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d361345
      · exact d368854
      · exact d421803
      · exact d428613
      · exact d448629) _ _ _ _ _ _ _ _ (by norm_num) c357072
  have c347868 : search []
      100000 65537 65536 3 [] q347868 (succProd x347868) x347868.prod
      (genZ 65537 q347868 (succProd x347868) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d347868 : ∀ X, Inv P X 65537 65536 3 [] q347868 (succProd x347868) x347868.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c347868
  have c339384 : search []
      100000 131073 131072 3 [] q339384 (succProd x339384) x339384.prod
      (genZ 131073 q339384 (succProd x339384) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d339384 : ∀ X, Inv P X 131073 131072 3 [] q339384 (succProd x339384) x339384.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c339384
  have c330346 : search []
      100000 131073 131072 3 [] q330346 (succProd x330346) x330346.prod
      (genZ 131073 q330346 (succProd x330346) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d330346 : ∀ X, Inv P X 131073 131072 3 [] q330346 (succProd x330346) x330346.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c330346
  have c315734 : search []
      100000 33554433 33554432 4 [] q315734 (succProd x315734) x315734.prod
      (genZ 33554433 q315734 (succProd x315734) 8 1 (2 * 33554432) []) = true := by
    decide +kernel
  have d315734 : ∀ X, Inv P X 33554433 33554432 4 [] q315734 (succProd x315734) x315734.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c315734
  have c315456 : search [(x315734.prod, 33554433, succProd x315734, 33554432, 4, [], q315734)]
      100000 1048577 1048576 3 [] q315456 (succProd x315456) x315456.prod
      (genZ 1048577 q315456 (succProd x315456) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d315456 : ∀ X, Inv P X 1048577 1048576 3 [] q315456 (succProd x315456) x315456.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d315734) _ _ _ _ _ _ _ _ (by norm_num) c315456
  have c309854 : search [(x315456.prod, 1048577, succProd x315456, 1048576, 3, [], q315456),
      (x330346.prod, 131073, succProd x330346, 131072, 3, [], q330346),
      (x339384.prod, 131073, succProd x339384, 131072, 3, [], q339384),
      (x347868.prod, 65537, succProd x347868, 65536, 3, [], q347868),
      (x357072.prod, 65537, succProd x357072, 65536, 3, [], q357072),
      (x457833.prod, 65537, succProd x457833, 65536, 3, [], q457833)]
      100000 4097 4096 2 [] q309854 (succProd x309854) x309854.prod
      (genZ 4097 q309854 (succProd x309854) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d309854 : ∀ X, Inv P X 4097 4096 2 [] q309854 (succProd x309854) x309854.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d315456
      · exact d330346
      · exact d339384
      · exact d347868
      · exact d357072
      · exact d457833) _ _ _ _ _ _ _ _ (by norm_num) c309854
  have c287585 : search []
      100000 2097153 2097152 3 [] q287585 (succProd x287585) x287585.prod
      (genZ 2097153 q287585 (succProd x287585) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d287585 : ∀ X, Inv P X 2097153 2097152 3 [] q287585 (succProd x287585) x287585.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c287585
  have c285806 : search [(x287585.prod, 2097153, succProd x287585, 2097152, 3, [], q287585)]
      100000 16385 16384 2 [] q285806 (succProd x285806) x285806.prod
      (genZ 16385 q285806 (succProd x285806) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d285806 : ∀ X, Inv P X 16385 16384 2 [] q285806 (succProd x285806) x285806.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d287585) _ _ _ _ _ _ _ _ (by norm_num) c285806
  have c278672 : search [(x285806.prod, 16385, succProd x285806, 16384, 2, [], q285806)]
      100000 8193 8192 2 [] q278672 (succProd x278672) x278672.prod
      (genZ 8193 q278672 (succProd x278672) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d278672 : ∀ X, Inv P X 8193 8192 2 [] q278672 (succProd x278672) x278672.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d285806) _ _ _ _ _ _ _ _ (by norm_num) c278672
  have c273922 : search [(x278672.prod, 8193, succProd x278672, 8192, 2, [], q278672),
      (x309854.prod, 4097, succProd x309854, 4096, 2, [], q309854),
      (x475986.prod, 8193, succProd x475986, 8192, 2, [], q475986),
      (x492513.prod, 8193, succProd x492513, 8192, 2, [], q492513),
      (x650379.prod, 8193, succProd x650379, 8192, 2, [], q650379),
      (x657560.prod, 2049, succProd x657560, 2048, 2, [], q657560)]
      100000 1025 1024 2 [] q273922 (succProd x273922) x273922.prod
      (genZ 1025 q273922 (succProd x273922) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d273922 : ∀ X, Inv P X 1025 1024 2 [] q273922 (succProd x273922) x273922.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d278672
      · exact d309854
      · exact d475986
      · exact d492513
      · exact d650379
      · exact d657560) _ _ _ _ _ _ _ _ (by norm_num) c273922
  have c257292 : search []
      100000 262145 262144 3 [] q257292 (succProd x257292) x257292.prod
      (genZ 262145 q257292 (succProd x257292) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d257292 : ∀ X, Inv P X 262145 262144 3 [] q257292 (succProd x257292) x257292.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c257292
  have c248080 : search [(x257292.prod, 262145, succProd x257292, 262144, 3, [], q257292)]
      100000 32769 32768 3 [] q248080 (succProd x248080) x248080.prod
      (genZ 32769 q248080 (succProd x248080) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d248080 : ∀ X, Inv P X 32769 32768 3 [] q248080 (succProd x248080) x248080.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d257292) _ _ _ _ _ _ _ _ (by norm_num) c248080
  have c234436 : search []
      100000 8193 8192 2 [] q234436 (succProd x234436) x234436.prod
      (genZ 8193 q234436 (succProd x234436) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d234436 : ∀ X, Inv P X 8193 8192 2 [] q234436 (succProd x234436) x234436.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c234436
  have c222581 : search []
      100000 8193 8192 2 [] q222581 (succProd x222581) x222581.prod
      (genZ 8193 q222581 (succProd x222581) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d222581 : ∀ X, Inv P X 8193 8192 2 [] q222581 (succProd x222581) x222581.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c222581
  have c222575 : search [(x222581.prod, 8193, succProd x222581, 8192, 2, [], q222581),
      (x234436.prod, 8193, succProd x234436, 8192, 2, [], q234436)]
      100000 2049 2048 2 [] q222575 (succProd x222575) x222575.prod
      (genZ 2049 q222575 (succProd x222575) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d222575 : ∀ X, Inv P X 2049 2048 2 [] q222575 (succProd x222575) x222575.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d222581
      · exact d234436) _ _ _ _ _ _ _ _ (by norm_num) c222575
  have c209288 : search []
      100000 4097 4096 2 [] q209288 (succProd x209288) x209288.prod
      (genZ 4097 q209288 (succProd x209288) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d209288 : ∀ X, Inv P X 4097 4096 2 [] q209288 (succProd x209288) x209288.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c209288
  have c209286 : search [(x209288.prod, 4097, succProd x209288, 4096, 2, [], q209288)]
      100000 2049 2048 2 [] q209286 (succProd x209286) x209286.prod
      (genZ 2049 q209286 (succProd x209286) 8 1 (2 * 2048) []) = true := by
    decide +kernel
  have d209286 : ∀ X, Inv P X 2049 2048 2 [] q209286 (succProd x209286) x209286.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d209288) _ _ _ _ _ _ _ _ (by norm_num) c209286
  have c202228 : search [(x209286.prod, 2049, succProd x209286, 2048, 2, [], q209286),
      (x222575.prod, 2049, succProd x222575, 2048, 2, [], q222575),
      (x248080.prod, 32769, succProd x248080, 32768, 3, [], q248080),
      (x273922.prod, 1025, succProd x273922, 1024, 2, [], q273922),
      (x693946.prod, 8193, succProd x693946, 8192, 2, [], q693946),
      (x728605.prod, 1025, succProd x728605, 1024, 2, [], q728605),
      (x782727.prod, 513, succProd x782727, 512, 2, [547], q782727)]
      100000 257 256 2 [257, 547] q202228 (succProd x202228) x202228.prod
      (genZ 257 q202228 (succProd x202228) 8 1 (2 * 256) []) = true := by
    decide +kernel
  have d202228 : ∀ X, Inv P X 257 256 2 [257, 547] q202228 (succProd x202228) x202228.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d209286
      · exact d222575
      · exact d248080
      · exact d273922
      · exact d693946
      · exact d728605
      · exact d782727) _ _ _ _ _ _ _ _ (by norm_num) c202228
  have c189146 : search []
      100000 32769 32768 3 [] q189146 (succProd x189146) x189146.prod
      (genZ 32769 q189146 (succProd x189146) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d189146 : ∀ X, Inv P X 32769 32768 3 [] q189146 (succProd x189146) x189146.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c189146
  have c182151 : search []
      100000 32769 32768 3 [] q182151 (succProd x182151) x182151.prod
      (genZ 32769 q182151 (succProd x182151) 8 1 (2 * 32768) []) = true := by
    decide +kernel
  have d182151 : ∀ X, Inv P X 32769 32768 3 [] q182151 (succProd x182151) x182151.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c182151
  have c174861 : search []
      100000 131073 131072 3 [] q174861 (succProd x174861) x174861.prod
      (genZ 131073 q174861 (succProd x174861) 8 1 (2 * 131072) []) = true := by
    decide +kernel
  have d174861 : ∀ X, Inv P X 131073 131072 3 [] q174861 (succProd x174861) x174861.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c174861
  have c160693 : search []
      100000 2097153 2097152 3 [] q160693 (succProd x160693) x160693.prod
      (genZ 2097153 q160693 (succProd x160693) 8 1 (2 * 2097152) []) = true := by
    decide +kernel
  have d160693 : ∀ X, Inv P X 2097153 2097152 3 [] q160693 (succProd x160693) x160693.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c160693
  have c150539 : search []
      100000 1048577 1048576 3 [] q150539 (succProd x150539) x150539.prod
      (genZ 1048577 q150539 (succProd x150539) 8 1 (2 * 1048576) []) = true := by
    decide +kernel
  have d150539 : ∀ X, Inv P X 1048577 1048576 3 [] q150539 (succProd x150539) x150539.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c150539
  have c128843 : search []
      100000 268435457 268435456 4 [] q128843 (succProd x128843) x128843.prod
      (genZ 268435457 q128843 (succProd x128843) 8 1 (2 * 268435456) []) = true := by
    decide +kernel
  have d128843 : ∀ X, Inv P X 268435457 268435456 4 [] q128843 (succProd x128843) x128843.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c128843
  have c118994 : search [(x128843.prod, 268435457, succProd x128843, 268435456, 4, [], q128843),
      (x150539.prod, 1048577, succProd x150539, 1048576, 3, [], q150539),
      (x160693.prod, 2097153, succProd x160693, 2097152, 3, [], q160693)]
      100000 524289 524288 3 [] q118994 (succProd x118994) x118994.prod
      (genZ 524289 q118994 (succProd x118994) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d118994 : ∀ X, Inv P X 524289 524288 3 [] q118994 (succProd x118994) x118994.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d128843
      · exact d150539
      · exact d160693) _ _ _ _ _ _ _ _ (by norm_num) c118994
  have c105031 : search []
      100000 524289 524288 3 [] q105031 (succProd x105031) x105031.prod
      (genZ 524289 q105031 (succProd x105031) 8 1 (2 * 524288) []) = true := by
    decide +kernel
  have d105031 : ∀ X, Inv P X 524289 524288 3 [] q105031 (succProd x105031) x105031.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c105031
  have c100759 : search [(x105031.prod, 524289, succProd x105031, 524288, 3, [], q105031),
      (x118994.prod, 524289, succProd x118994, 524288, 3, [], q118994)]
      100000 262145 262144 3 [] q100759 (succProd x100759) x100759.prod
      (genZ 262145 q100759 (succProd x100759) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d100759 : ∀ X, Inv P X 262145 262144 3 [] q100759 (succProd x100759) x100759.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d105031
      · exact d118994) _ _ _ _ _ _ _ _ (by norm_num) c100759
  have c93219 : search [(x100759.prod, 262145, succProd x100759, 262144, 3, [], q100759),
      (x174861.prod, 131073, succProd x174861, 131072, 3, [], q174861),
      (x182151.prod, 32769, succProd x182151, 32768, 3, [], q182151),
      (x189146.prod, 32769, succProd x189146, 32768, 3, [], q189146)]
      100000 16385 16384 2 [] q93219 (succProd x93219) x93219.prod
      (genZ 16385 q93219 (succProd x93219) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d93219 : ∀ X, Inv P X 16385 16384 2 [] q93219 (succProd x93219) x93219.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d100759
      · exact d174861
      · exact d182151
      · exact d189146) _ _ _ _ _ _ _ _ (by norm_num) c93219
  have c83803 : search []
      100000 16385 16384 2 [] q83803 (succProd x83803) x83803.prod
      (genZ 16385 q83803 (succProd x83803) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d83803 : ∀ X, Inv P X 16385 16384 2 [] q83803 (succProd x83803) x83803.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c83803
  have c68042 : search []
      100000 262145 262144 3 [] q68042 (succProd x68042) x68042.prod
      (genZ 262145 q68042 (succProd x68042) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d68042 : ∀ X, Inv P X 262145 262144 3 [] q68042 (succProd x68042) x68042.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c68042
  have c65976 : search [(x68042.prod, 262145, succProd x68042, 262144, 3, [], q68042),
      (x83803.prod, 16385, succProd x83803, 16384, 2, [], q83803),
      (x93219.prod, 16385, succProd x93219, 16384, 2, [], q93219)]
      100000 4097 4096 2 [] q65976 (succProd x65976) x65976.prod
      (genZ 4097 q65976 (succProd x65976) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d65976 : ∀ X, Inv P X 4097 4096 2 [] q65976 (succProd x65976) x65976.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d68042
      · exact d83803
      · exact d93219) _ _ _ _ _ _ _ _ (by norm_num) c65976
  have c58302 : search []
      100000 16385 16384 2 [] q58302 (succProd x58302) x58302.prod
      (genZ 16385 q58302 (succProd x58302) 8 1 (2 * 16384) []) = true := by
    decide +kernel
  have d58302 : ∀ X, Inv P X 16385 16384 2 [] q58302 (succProd x58302) x58302.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c58302
  have c52071 : search [(x58302.prod, 16385, succProd x58302, 16384, 2, [], q58302)]
      100000 4097 4096 2 [] q52071 (succProd x52071) x52071.prod
      (genZ 4097 q52071 (succProd x52071) 8 1 (2 * 4096) []) = true := by
    decide +kernel
  have d52071 : ∀ X, Inv P X 4097 4096 2 [] q52071 (succProd x52071) x52071.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d58302) _ _ _ _ _ _ _ _ (by norm_num) c52071
  have c43512 : search []
      100000 65537 65536 3 [] q43512 (succProd x43512) x43512.prod
      (genZ 65537 q43512 (succProd x43512) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d43512 : ∀ X, Inv P X 65537 65536 3 [] q43512 (succProd x43512) x43512.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c43512
  have c43154 : search [(x43512.prod, 65537, succProd x43512, 65536, 3, [], q43512),
      (x52071.prod, 4097, succProd x52071, 4096, 2, [], q52071),
      (x65976.prod, 4097, succProd x65976, 4096, 2, [], q65976),
      (x202228.prod, 257, succProd x202228, 256, 2, [257, 547], q202228),
      (x797956.prod, 2049, succProd x797956, 2048, 2, [], q797956)]
      100000 65 64 1 [257, 137, 547] q43154 (succProd x43154) x43154.prod
      (genZ 65 q43154 (succProd x43154) 8 1 (2 * 64) []) = true := by
    decide +kernel
  have d43154 : ∀ X, Inv P X 65 64 1 [257, 137, 547] q43154 (succProd x43154) x43154.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d43512
      · exact d52071
      · exact d65976
      · exact d202228
      · exact d797956) _ _ _ _ _ _ _ _ (by norm_num) c43154
  have c32335 : search []
      100000 1025 1024 2 [] q32335 (succProd x32335) x32335.prod
      (genZ 1025 q32335 (succProd x32335) 8 1 (2 * 1024) []) = true := by
    decide +kernel
  have d32335 : ∀ X, Inv P X 1025 1024 2 [] q32335 (succProd x32335) x32335.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c32335
  have c17653 : search []
      100000 262145 262144 3 [] q17653 (succProd x17653) x17653.prod
      (genZ 262145 q17653 (succProd x17653) 8 1 (2 * 262144) []) = true := by
    decide +kernel
  have d17653 : ∀ X, Inv P X 262145 262144 3 [] q17653 (succProd x17653) x17653.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c17653
  have c14970 : search [(x17653.prod, 262145, succProd x17653, 262144, 3, [], q17653)]
      100000 8193 8192 2 [] q14970 (succProd x14970) x14970.prod
      (genZ 8193 q14970 (succProd x14970) 8 1 (2 * 8192) []) = true := by
    decide +kernel
  have d14970 : ∀ X, Inv P X 8193 8192 2 [] q14970 (succProd x14970) x14970.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d17653) _ _ _ _ _ _ _ _ (by norm_num) c14970
  have c5159 : search []
      100000 65537 65536 3 [] q5159 (succProd x5159) x5159.prod
      (genZ 65537 q5159 (succProd x5159) 8 1 (2 * 65536) []) = true := by
    decide +kernel
  have d5159 : ∀ X, Inv P X 65537 65536 3 [] q5159 (succProd x5159) x5159.prod → False :=
    chunk_sound C _ (fun _ _ _ _ _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ _ _ _ _
      (by norm_num) c5159
  have c731 : search [(x5159.prod, 65537, succProd x5159, 65536, 3, [], q5159)]
      100000 513 512 2 [547] q731 (succProd x731) x731.prod
      (genZ 513 q731 (succProd x731) 8 1 (2 * 512) []) = true := by
    decide +kernel
  have d731 : ∀ X, Inv P X 513 512 2 [547] q731 (succProd x731) x731.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d5159) _ _ _ _ _ _ _ _ (by norm_num) c731
  have c11 : search [(x731.prod, 513, succProd x731, 512, 2, [547], q731),
      (x14970.prod, 8193, succProd x14970, 8192, 2, [], q14970),
      (x32335.prod, 1025, succProd x32335, 1024, 2, [], q32335)]
      100000 65 64 1 [257, 137, 547] q11 (succProd x11) x11.prod
      (genZ 65 q11 (succProd x11) 8 1 (2 * 64) []) = true := by
    decide +kernel
  have d11 : ∀ X, Inv P X 65 64 1 [257, 137, 547] q11 (succProd x11) x11.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d731
      · exact d14970
      · exact d32335) _ _ _ _ _ _ _ _ (by norm_num) c11
  have c4 : search [(x11.prod, 65, succProd x11, 64, 1, [257, 137, 547], q11),
      (x43154.prod, 65, succProd x43154, 64, 1, [257, 137, 547], q43154),
      (x817381.prod, 129, succProd x817381, 128, 2, [257, 137, 547], q817381)]
      100000 9 8 1 [61, 31, 257, 43, 11, 23, 137, 547] q4 (succProd x4) x4.prod
      (genZ 9 q4 (succProd x4) 8 1 (2 * 8) []) = true := by
    decide +kernel
  have d4 : ∀ X, Inv P X 9 8 1 [61, 31, 257, 43, 11, 23, 137, 547] q4 (succProd x4) x4.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d11
      · exact d43154
      · exact d817381) _ _ _ _ _ _ _ _ (by norm_num) c4
  have c0 : search [(x4.prod, 9, succProd x4, 8, 1, [61, 31, 257, 43, 11, 23, 137, 547], q4)]
      100000 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod
      (genZ 3 (mkOQ x0) (succProd x0) 8 1 (2 * 2 ^ Nat.log2 3) []) = true := by
    decide +kernel
  have d0 : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False :=
    chunk_sound C _ (fun Pi N S PN fu F OQ hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact d4) _ _ _ _ _ _ _ _ (by norm_num) c0
  exact d0

-- Section 9. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2.H2 := by
  refine ⟨63, fun n h hS he hcls c47 c61 => ?_⟩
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
  have h61P : 61 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, c61, h.2.ne'⟩⟩, by decide⟩
  have h47P : 47 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun hq => c47 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1))
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h61P h47P
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 257 ∣ 2 ^ m + 1 := dvd257 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h257P := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have h43P := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257P (by norm_num)
  have h11P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43 h43P (by norm_num)
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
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
      hx47 := h47P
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
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e7_even_c3b

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2.H2 :=
  OMA.P_Erdos1052_z3_e7_even_c3b.step_proof
