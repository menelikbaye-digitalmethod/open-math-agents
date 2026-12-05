import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H1_R1

/- Finite search for the 8 modulo 16 case with 47 and 103. Search definitions and soundness proof adapted from @aroth01, with closed root 257 and a new certificate. -/
namespace OMA.Bound103Residue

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

end OMA.Bound103Residue

namespace OMA.Bound103Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.Bound103Residue (dvd17 dvd257)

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

def x0 : List ℕ := [7,11,13,23,43,47,103,137,257,547]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  let c0 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (125783421452932705674426172382651738997548853892336235, 262145, 251450514144378651100544211855555192068474358139453440, 262144, 3, [], [(262111,131072),(131071,65536),(29023,16384),(6007,4096),(61,32),(103,64)])
  let c1 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (479886084341873121213631523982784923172048688885, 131073, 959324693811724190806007400865108015155637125120, 131072, 3, [], [(131071,65536),(29023,16384),(8191,4096),(6007,4096),(61,32),(103,64)])
  let c2 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (126150577154685985862364490141504293845, 16385, 252172911130796901132465697140548567040, 16384, 2, [], [(8191,4096),(6007,4096),(907,512),(61,32),(103,64)])
  let c3 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (3763981323767614161917705, 513, 7503689854425884566487040, 512, 2, [547], [(227,128),(61,32),(47,32),(103,64)])
  let c4 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (15746374890270015103049612479805, 8193, 31472756371177905340754857820160, 8192, 2, [], [(8191,4096),(607,512),(191,128),(61,32),(47,32),(103,64)])
  let c5 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (3167050364932221607604765, 513, 6318896719516534371778560, 512, 2, [547], [(191,128),(61,32),(19,16),(47,32),(103,64)])
  let c6 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (205704736789425026530793582338489799487049818794174269115, 262145, 411219203013793543368591239844711814284072627663525642240, 262144, 3, [], [(154591,131072),(262111,131072),(131071,65536),(79087,65536),(61,32),(47,32)])
  let c7 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (5076622128868534013135997712432316433438085115, 131073, 10148444172729573393314968475324252523394498560, 131072, 3, [], [(131071,65536),(79087,65536),(8191,4096),(4831,4096),(61,32),(47,32)])
  let c8 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (489737233777564953089674314052497995, 16385, 978991559681859923529520607353896960, 16384, 2, [], [(8191,4096),(4831,4096),(4943,4096),(61,32),(47,32)])
  let c9 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (847306905790809463646561137614167080654840913857754264945, 8388609, 1693839075227564991123730839066286845495823129477549916160, 8388608, 4, [], [(4194271,2097152),(154591,131072),(16381,8192),(6143,4096),(61,32),(47,32),(103,64)])
  let c10 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (1155510686535959963310496913459269981470966047697814405364070095, 8388609, 2309964982458916196480064402404477497600991864296126111977308160, 8388608, 4, [], [(7995391,4194304),(524287,262144),(210943,131072),(131071,65536),(16381,8192),(4831,4096),(6143,4096),(47,32)])
  let c11 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (275654552966328157660730964700274069284264575907535, 262145, 551055977135050332967634790494090845411666254888960, 262144, 3, [], [(210943,131072),(131071,65536),(16381,8192),(4831,4096),(6143,4096),(61,32),(47,32)])
  let c12 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (1306772696730055785974082878788459770100285745, 262145, 2612333022674502867906339078115949471953059840, 262144, 3, [], [(131071,65536),(16381,8192),(4831,4096),(6143,4096),(61,32),(47,32),(103,64)])
  let c13 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (9969960530781452693380556177861310054095, 131073, 19930519276996634429217064499785991454720, 131072, 3, [], [(16381,8192),(4831,4096),(6143,4096),(61,32),(47,32),(103,64)])
  let c14 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (110973472991930471480021579752324141617812659098179445839183620015229480345, 33554433, 221845498666891587058041331367639538848875469999954405713288209541355274240, 33554432, 4, [], [(7995391,4194304),(1048573,524288),(262111,131072),(131071,65536),(49141,32768),(4831,4096),(47,32),(103,64)])
  let c15 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (698024533062192805165972752648526847014416148162686089171682417324480037783461965, 8388609, 1395410850532832000830733372900669097468182487434040301398948201947621973704048640, 8388608, 4, [], [(7995391,4194304),(4194271,2097152),(1572511,1048576),(524287,262144),(262111,131072),(4831,4096),(47,32),(103,64)])
  let c16 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (13236732735776173997630548255947296089483134935898446194052915, 1048577, 26461336457841274329837768587214138797694593175830106766049280, 1048576, 3, [], [(524287,262144),(262111,131072),(131071,65536),(49141,32768),(4831,4096),(61,32),(47,32),(103,64)])
  let c17 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (25247112241532164630499227056835847712194151172732580045, 262145, 50470993915255116138148820089748647303952394820842946560, 262144, 3, [], [(262111,131072),(131071,65536),(49141,32768),(4831,4096),(61,32),(47,32),(103,64)])
  let c18 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (14890547624978344527293803045058431480082125603060925645, 2097153, 29767473031937183013477835411253292043144185005431848960, 2097152, 3, [], [(154591,131072),(131071,65536),(49141,32768),(8191,4096),(61,32),(47,32),(103,64)])
  let c19 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (20318497115975748456384502951231059451733696147165623085, 524289, 40618336209176135463640217559714696987871344971187486720, 524288, 3, [], [(210943,131072),(131071,65536),(49141,32768),(8191,4096),(4831,4096),(61,32),(47,32)])
  let c20 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (103132748656433569816293397857562295126418853613225616378770355663223816511911896579126726014855, 67108865, 206171224043039479915785736356242964786305930853423585756124459032067171409487334254260539883520, 67108864, 4, [], [(63963007,33554432),(50320351,33554432),(770047,524288),(1048573,524288),(131071,65536),(8191,4096),(4831,4096),(103,64)])
  let c21 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (32038477438604196388979216251188019625258356547180631224915553148066392284467085, 33554433, 64047666354918458827640683075359349439377023478902170985313855718785191184957440, 33554432, 4, [], [(1572511,1048576),(770047,524288),(1048447,524288),(524287,262144),(499711,262144),(131071,65536),(4831,4096),(103,64)])
  let c22 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (25235648073249301572730480214594882611457385771496611916616915, 524289, 50448080835752574769228005647410083196776799784368568826593280, 524288, 3, [], [(524287,262144),(499711,262144),(131071,65536),(49141,32768),(8191,4096),(4831,4096),(47,32),(103,64)])
  let c23 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (50500485427075452757154595785553815328174456378780158765, 524289, 100954311354845540569824230051329732319369556433242685440, 524288, 3, [], [(524287,262144),(131071,65536),(49141,32768),(8191,4096),(4831,4096),(61,32),(47,32),(103,64)])
  let c24 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (96322215555746094709871875109536981325446666384595, 262145, 192555067739192086352966747381839241636981118074880, 262144, 3, [], [(131071,65536),(49141,32768),(8191,4096),(4831,4096),(61,32),(47,32),(103,64)])
  let c25 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (96322215555746094709871875109536981325446666384595, 131073, 192555067739192086352966747381839241636981118074880, 131072, 3, [], [(131071,65536),(49141,32768),(8191,4096),(4831,4096),(61,32),(47,32),(103,64)])
  let c26 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (29777573441346284551071602489820864521334284654453710445, 262145, 59527678614403678238134020960345633575535649262571356160, 262144, 3, [], [(154591,131072),(262111,131072),(49141,32768),(61,32),(47,32),(103,64)])
  let c27 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (23964544313050231779882176039961247809988203501052718285, 262145, 47907026910773903912315891364985766881935172743116881920, 262144, 3, [], [(210943,131072),(154591,131072),(49141,32768),(8191,4096),(61,32),(47,32)])
  let c28 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (113606729367887210193664525677368994515050053810995, 262145, 227107795958993400676558192529703461022523384135680, 262144, 3, [], [(154591,131072),(49141,32768),(8191,4096),(61,32),(47,32),(103,64)])
  let c29 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (734885791332530420229279360877211445136198445, 131073, 1469078580773865404914602259688104565711831040, 131072, 3, [], [(49141,32768),(8191,4096),(4831,4096),(61,32),(47,32),(103,64)])
  let c30 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (1960119158253720817848067298376853977848368295, 131073, 3918340070391764404236025139022409377660272640, 131072, 3, [], [(131071,65536),(24571,16384),(8191,4096),(4831,4096),(61,32),(47,32),(103,64)])
  let c31 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (14954636481401078940788330739651440653145, 131073, 29894562304624667390716744529895091077120, 131072, 3, [], [(24571,16384),(8191,4096),(4831,4096),(61,32),(47,32),(103,64)])
  let c32 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (608629542200198565007054281048855995, 16385, 1216610870284253108852219783896104960, 16384, 2, [], [(8191,4096),(4831,4096),(6143,4096),(61,32),(47,32),(103,64)])
  let c33 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (12618532411666356508304824194636976977295, 16385, 25224043865723014883045941622008939806720, 16384, 2, [], [(13183,8192),(9661,8192),(8191,4096),(61,32),(47,32)])
  let c34 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (99076923685528009931149972496965, 8193, 198016092168660987768915980451840, 8192, 2, [], [(8191,4096),(4831,4096),(61,32),(47,32),(103,64)])
  let c35 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (2503793744004007658368165, 4097, 5002459902950589710991360, 4096, 2, [], [(151,128),(61,32),(47,32),(103,64)])
  let c36 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (2503793744004007658368165, 2049, 5002459902950589710991360, 2048, 2, [], [(151,128),(61,32),(47,32),(103,64)])
  let c37 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (2503793744004007658368165, 1025, 5002459902950589710991360, 1024, 2, [], [(151,128),(61,32),(47,32),(103,64)])
  let c38 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (17972873622844962587367220858331734661447493065, 262145, 35929193722649739460472978407539228754166415360, 262144, 3, [], [(48991,32768),(15583,8192),(8191,4096),(607,512),(47,32),(103,64)])
  let c39 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (2469880950978286768072538342270931227053973245462402959305, 262145, 4937467992489941275489595983846138093089360425957625692160, 262144, 3, [], [(195967,131072),(262111,131072),(131071,65536),(15583,8192),(607,512),(47,32),(103,64)])
  let c40 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (48084801670100877534420791678520519969189940265, 131073, 96124087190054430326647498077910307627084021760, 131072, 3, [], [(131071,65536),(15583,8192),(8191,4096),(1531,1024),(607,512),(47,32),(103,64)])
  let c41 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (21327507324351931775349741433476915829252504930312055, 524289, 42635405821306147747113169919046885048167791727738880, 524288, 3, [], [(524287,262144),(131071,65536),(13183,8192),(8191,4096),(1531,1024),(607,512),(487,256),(47,32)])
  let c42 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (2936225276208339379394374466180603976909643848597815, 131073, 5869716523052143771851766601808254511906617944965120, 131072, 3, [], [(131071,65536),(48991,32768),(19423,16384),(8191,4096),(487,256),(47,32),(103,64)])
  let c43 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (457263415258539817420353790943683738483415, 65537, 914075423354053524076474032443813139578880, 65536, 3, [], [(19423,16384),(8191,4096),(1531,1024),(487,256),(47,32),(103,64)])
  let c44 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (23542368082095444443204128658996228105, 8193, 47059072454389081758467567568153477120, 8192, 2, [], [(8191,4096),(1531,1024),(607,512),(487,256),(47,32),(103,64)])
  let c45 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (191430769141543267372478019540380410456698456637415, 131073, 382683430477868730093836970382600539828351601213440, 131072, 3, [], [(131071,65536),(16381,8192),(3061,2048),(751,512),(487,256),(19,16),(103,64)])
  let c46 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (439009318219926964845124811271538390193391122558246772020885267307355673694846635, 2097153, 877617130600682001716931964191127676425688786821474538335936659700682684293447680, 2097152, 3, [], [(1994623,1048576),(2096893,1048576),(1048573,524288),(131071,65536),(3061,2048),(751,512),(19,16),(103,64)])
  let c47 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (95475401613332293102430183566427493571733209583263914515, 524289, 190862933276057076209096051756538734863204109276298608640, 524288, 3, [], [(524287,262144),(131071,65536),(15583,8192),(8191,4096),(3061,2048),(751,512),(19,16),(103,64)])
  let c48 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (182105224072563868839834257890101210924042002916845, 262145, 364042154838670875948135474694325895048530787041280, 262144, 3, [], [(131071,65536),(15583,8192),(8191,4096),(3061,2048),(751,512),(19,16),(103,64)])
  let c49 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (1389363200651279602962014922371090561024498195, 65537, 2777421225270621306977351949267012749088522240, 65536, 3, [], [(15583,8192),(8191,4096),(3061,2048),(751,512),(19,16),(103,64)])
  let c50 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (3556022216221500549352556281969415, 2049, 7105058867946542334780966269091840, 2048, 2, [], [(1531,1024),(751,512),(487,256),(19,16),(103,64)])
  let c51 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (11928551045501801396046082347811179995, 4097, 23838681873682853199970530082380840960, 4096, 2, [], [(3061,2048),(823,512),(487,256),(19,16),(47,32)])
  let c52 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (12938794644989493874806938154063351975675393457590863788018985, 16777217, 25865760778027229603192719735102131224249825487597676768788480, 16777216, 4, [], [(524287,262144),(131071,65536),(98047,65536),(16381,8192),(6007,4096),(823,512),(607,512),(61,32)])
  let c53 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (2276982579530983257441632844660080692182275645, 65537, 4551750213540640233738081313648329486363525120, 65536, 3, [], [(19423,16384),(8191,4096),(6007,4096),(823,512),(383,256),(61,32)])
  let c54 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (6851206773473198556027588934722263495, 4097, 13692765564328350537362528915958005760, 4096, 2, [], [(1951,1024),(1213,1024),(751,512),(383,256),(103,64)])
  let c55 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (6357218021823448914709928957648171884645945113319820153209435863940286631936988295, 16777217, 12708623888856374027226798403619907114689789457619597282590263178639649170291425280, 16777216, 4, [], [(4194271,2097152),(1048573,524288),(155383,131072),(16381,8192),(6007,4096),(1951,1024),(1531,1024),(103,64)])
  let c56 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (476837718337401186892207877478090585127251313827792442757240172935136142620416872902087545, 1073741825, 953239568919367603574036199217979016804244569115447859131864398557618858230402213037998080, 1073741824, 4, [], [(100335583,67108864),(1048573,524288),(155383,131072),(131071,65536),(16381,8192),(6007,4096),(1951,1024),(103,64)])
  let c57 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (1445479535496376686270740697631542330265414179856589209528817087220365, 524289, 2889634081090954625140161112175080963292755519102072150495592196341760, 524288, 3, [], [(524287,262144),(155383,131072),(131071,65536),(16381,8192),(6007,4096),(1951,1024),(1531,1024),(103,64)])
  let c58 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (4426454500536558596918056941939107412407108597644806759225081129079055, 524289, 8848839076566344006266183040946153744374796976704920639410032963747840, 524288, 3, [], [(524287,262144),(499423,262144),(131071,65536),(19423,16384),(8191,4096),(6007,4096),(1531,1024),(103,64)])
  let c59 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (16905124600155621290914527813007783889841398847384442027055, 131073, 33794573578095248220556797743203210199677421641932283576320, 131072, 3, [], [(131071,65536),(19423,16384),(15607,8192),(8191,4096),(6007,4096),(1531,1024),(103,64)])
  let c60 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (128976849189795006453864911483148704822892927095882705, 131073, 257832134842645631565527326532006913754863141189058560, 131072, 3, [], [(19423,16384),(15607,8192),(8191,4096),(6007,4096),(1531,1024),(103,64)])
  let c61 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (425476935618726373825088675604407852199084905, 8193, 850454569176356566440258423015994000335175680, 8192, 2, [], [(8191,4096),(6007,4096),(1951,1024),(1531,1024),(607,512),(103,64)])
  let c62 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (819335496908729014005020363676770193765790054215362866655, 131073, 1637906528064176570991317696949150085359380829222406717440, 131072, 3, [], [(12241,8192),(16381,8192),(6007,4096),(607,512),(61,32),(103,64)])
  let c63 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (95134955762034456067289152497025412194536456701066387003230355, 131073, 190181271466776883367854318099552535851266183132440483321610240, 131072, 3, [], [(97927,65536),(19423,16384),(8191,4096),(6007,4096),(61,32),(103,64)])
  let c64 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (4063335124594489882811938020899973021627073442235645814545529338623692103646365, 2097153, 8122951851172969011406962858404656088774414516075495594764079204131197199319040, 2097152, 3, [], [(524287,262144),(391711,262144),(155383,131072),(131071,65536),(8191,4096),(6007,4096),(61,32),(103,64)])
  let c65 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (7750211476909574112674809829158405647340241970973237586561424064727319395, 524289, 15493301107736528418363500325021087815808133155966750325706633003485102080, 524288, 3, [], [(391711,262144),(155383,131072),(131071,65536),(8191,4096),(6007,4096),(61,32),(103,64)])
  let c66 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (91180361018439962209657503516065522870941989508140595781535764036036733849907841459384118365, 33554433, 182277366138519773925978109927701381343054944017338183949901913028108461677204738114091745280, 33554432, 4, [], [(16777183,8388608),(1048447,524288),(499711,262144),(155383,131072),(131071,65536),(12241,8192),(6007,4096),(103,64)])
  let c67 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (5183651361453309030968842744681529031889036807475452069593044390719136824866365, 524289, 10362553394977296306031462461959571071178927953846494502723295551973921694679040, 524288, 3, [], [(524287,262144),(499711,262144),(155383,131072),(131071,65536),(12241,8192),(8191,4096),(6007,4096),(103,64)])
  let c68 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (10373298489433510631082451146125518613536697826294502361551065297180043715, 524289, 20737051331521549024300922255138101688930679979361100999622373591136337920, 524288, 3, [], [(524287,262144),(155383,131072),(131071,65536),(12241,8192),(8191,4096),(6007,4096),(61,32),(103,64)])
  let c69 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (3767710043310979629888658775149687932304892940344926803575037265273462983817278551244032765, 2097153, 7531974031336219778818864714118765938281634082039220922717227211209942302361667217035100160, 2097152, 3, [], [(1048573,524288),(391711,262144),(524221,262144),(131071,65536),(19423,16384),(6007,4096),(61,32),(103,64)])
  let c70 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (33375634495715727733030570962961450260239947040349027735900377632565, 262145, 66720254186998602326208109494749712892340445069843686919094004613120, 262144, 3, [], [(262111,131072),(131071,65536),(19423,16384),(12241,8192),(6007,4096),(61,32),(103,64)])
  let c71 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (26860209863110524759314442089954169043824162849069077443121552925845, 262145, 53695509168684505742200446562005873200623637394751505819883735613440, 262144, 3, [], [(210943,131072),(131071,65536),(19423,16384),(12241,8192),(8191,4096),(6007,4096),(61,32)])
  let c72 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (127333971087500058116716089606927791127575519685740116728791915, 262145, 254548644041473119606153512600528449259631169385009793214709760, 262144, 3, [], [(131071,65536),(19423,16384),(12241,8192),(8191,4096),(6007,4096),(61,32),(103,64)])
  let c73 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (127333971087500058116716089606927791127575519685740116728791915, 131073, 254548644041473119606153512600528449259631169385009793214709760, 131072, 3, [], [(131071,65536),(19423,16384),(12241,8192),(8191,4096),(6007,4096),(61,32),(103,64)])
  let c74 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (39566389322182610358824524173446750431345329561615864506163898785245, 262145, 79095916569462515440792243085725321869380399450169307313816092016640, 262144, 3, [], [(262111,131072),(155383,131072),(12241,8192),(6007,4096),(61,32),(103,64)])
  let c75 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (971488514526478459130670320718753890086865284355350281365, 131073, 1942052032787117916917064762882449716641473155098036142080, 131072, 3, [], [(19423,16384),(12241,8192),(8191,4096),(6007,4096),(61,32),(103,64)])
  let c76 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (50017428539694097674441143011828960000353461584479755, 16385, 99982085707738772493670961845266150980306484508753920, 16384, 2, [], [(12241,8192),(8191,4096),(6007,4096),(607,512),(61,32),(103,64)])
  let c77 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (4086057392344914441176467854899841516244870646555, 8193, 8167136555116710708517477687082678563985172725760, 8192, 2, [], [(8191,4096),(6007,4096),(6121,4096),(607,512),(61,32),(103,64)])
  let c78 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (1798118837314428931517926328342077819945798282790266134695, 16385, 3594234298601548587208643894237282743904473510730394501120, 16384, 2, [], [(13183,8192),(12241,8192),(16381,8192),(751,512),(607,512),(61,32)])
  let c79 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (13567115585912496922406328728786008715, 4097, 27105450152091405898549970859227873280, 4096, 2, [], [(3061,2048),(751,512),(607,512),(61,32),(103,64)])
  let c80 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (2895002910749977311412199436365, 1025, 5778201365020943558654212177920, 1024, 2, [], [(751,512),(607,512),(383,256),(61,32),(103,64)])
  let c81 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (48259389145765503269417327384285986696085, 8193, 96464926849864255102332812850115526000640, 8192, 2, [], [(8191,4096),(1531,1024),(1213,1024),(823,512),(61,32),(47,32)])
  let c82 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (3708182063805260257932695680362900477508563258965, 32769, 7412812388241923094250951160092639256505137233920, 32768, 3, [], [(15607,8192),(8191,4096),(3061,2048),(823,512),(607,512),(47,32)])
  let c83 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (237597364247149372584910340255199620523390995, 8193, 474936724003198558063233672481588881118986240, 8192, 2, [], [(8191,4096),(3061,2048),(1951,1024),(823,512),(607,512),(47,32)])
  let c84 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (856178320001512308859667521266638403703488130830466707825424529212002616281936395, 1073741825, 1711574025568031940235112352983573413907619965058135675630401992498107251435765760, 1073741824, 4, [], [(67108351,33554432),(1048573,524288),(16381,8192),(6007,4096),(6121,4096),(1951,1024),(823,512),(19,16)])
  let c85 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (86015160862610470321631947929446844284550589722369130791817370585872857271450745, 8388609, 171951673558030960821198766813502487868938498951036593138499588486573775713730560, 8388608, 4, [], [(4194271,2097152),(1685503,1048576),(524287,262144),(16381,8192),(6007,4096),(6121,4096),(1951,1024),(19,16)])
  let c86 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (12167153535405970879052385181944901912686274622183571862428034795865, 524289, 24323161775053579607261486562363176719930082891169573045525408645120, 524288, 3, [], [(524287,262144),(131071,65536),(16381,8192),(6007,4096),(6121,4096),(1951,1024),(823,512),(19,16)])
  let c87 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (10808685389355248443998587594696199714849176582645645, 8193, 21605944831915070897522236761238092386323722204610560, 8192, 2, [], [(8191,4096),(6007,4096),(6121,4096),(1951,1024),(823,512),(19,16)])
  let c88 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (343757017196950255358750390315194798124301498575864236445, 16385, 687136423980859767318892877447444333374267162587845099520, 16384, 2, [], [(15607,8192),(12241,8192),(8191,4096),(823,512),(751,512),(19,16)])
  let c89 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (11724453511266992713717796925952107785, 2049, 23418274028751803535438064822926704640, 2048, 2, [], [(1951,1024),(1531,1024),(823,512),(751,512),(19,16)])
  let c90 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (6350682145387648563940445, 513, 12637793439033068743557120, 512, 2, [547], [(383,256),(61,32),(19,16),(47,32),(103,64)])
  let c91 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (8075149359801004831955605, 513, 16060529162104524861603840, 512, 2, [547], [(487,256),(19,16),(47,32),(103,64)])
  let c92 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (16581415523205348730915, 257, 32910920414148616519680, 256, 2, [257,547], [(61,32),(19,16),(47,32),(103,64)])
  let c93 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (609844666340613925481326515055622015, 4097, 1218876908742977918036754133659156480, 4096, 2, [], [(823,512),(751,512),(991,512),(151,128),(191,128),(127,64)])
  let c94 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (34521963466345562111905, 129, 67945126016306821201920, 128, 2, [137,257,547], [(127,64),(31,16),(19,16),(47,32),(103,64)])
  let c95 : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ) := (461505066191804635, 17, 829408276566245376, 16, 1, [23,43,47,103,137,257,547], [(5,4),(47,32),(103,64)])
  have d0 : ∀ X, Inv P X c0.2.1 c0.2.2.2.1 c0.2.2.2.2.1 c0.2.2.2.2.2.1 c0.2.2.2.2.2.2 c0.2.2.1 c0.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X c1.2.1 c1.2.2.2.1 c1.2.2.2.2.1 c1.2.2.2.2.2.1 c1.2.2.2.2.2.2 c1.2.2.1 c1.1 → False := by
    refine chunk_sound C [c0] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d0
  have d2 : ∀ X, Inv P X c2.2.1 c2.2.2.2.1 c2.2.2.2.2.1 c2.2.2.2.2.2.1 c2.2.2.2.2.2.2 c2.2.2.1 c2.1 → False := by
    refine chunk_sound C [c1] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d1
  have d3 : ∀ X, Inv P X c3.2.1 c3.2.2.2.1 c3.2.2.2.2.1 c3.2.2.2.2.2.1 c3.2.2.2.2.2.2 c3.2.2.1 c3.1 → False := by
    refine chunk_sound C [c2] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d2
  have d4 : ∀ X, Inv P X c4.2.1 c4.2.2.2.1 c4.2.2.2.2.1 c4.2.2.2.2.2.1 c4.2.2.2.2.2.2 c4.2.2.1 c4.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d5 : ∀ X, Inv P X c5.2.1 c5.2.2.2.1 c5.2.2.2.2.1 c5.2.2.2.2.2.1 c5.2.2.2.2.2.2 c5.2.2.1 c5.1 → False := by
    refine chunk_sound C [c4] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c4, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d4
  have d6 : ∀ X, Inv P X c6.2.1 c6.2.2.2.1 c6.2.2.2.2.1 c6.2.2.2.2.2.1 c6.2.2.2.2.2.2 c6.2.2.1 c6.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d7 : ∀ X, Inv P X c7.2.1 c7.2.2.2.1 c7.2.2.2.2.1 c7.2.2.2.2.2.1 c7.2.2.2.2.2.2 c7.2.2.1 c7.1 → False := by
    refine chunk_sound C [c6] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c6, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d6
  have d8 : ∀ X, Inv P X c8.2.1 c8.2.2.2.1 c8.2.2.2.2.1 c8.2.2.2.2.2.1 c8.2.2.2.2.2.2 c8.2.2.1 c8.1 → False := by
    refine chunk_sound C [c7] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c7, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d7
  have d9 : ∀ X, Inv P X c9.2.1 c9.2.2.2.1 c9.2.2.2.2.1 c9.2.2.2.2.2.1 c9.2.2.2.2.2.2 c9.2.2.1 c9.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d10 : ∀ X, Inv P X c10.2.1 c10.2.2.2.1 c10.2.2.2.2.1 c10.2.2.2.2.2.1 c10.2.2.2.2.2.2 c10.2.2.1 c10.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X c11.2.1 c11.2.2.2.1 c11.2.2.2.2.1 c11.2.2.2.2.2.1 c11.2.2.2.2.2.2 c11.2.2.1 c11.1 → False := by
    refine chunk_sound C [c10] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c10, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d10
  have d12 : ∀ X, Inv P X c12.2.1 c12.2.2.2.1 c12.2.2.2.2.1 c12.2.2.2.2.2.1 c12.2.2.2.2.2.2 c12.2.2.1 c12.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d13 : ∀ X, Inv P X c13.2.1 c13.2.2.2.1 c13.2.2.2.2.1 c13.2.2.2.2.2.1 c13.2.2.2.2.2.2 c13.2.2.1 c13.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d14 : ∀ X, Inv P X c14.2.1 c14.2.2.2.1 c14.2.2.2.2.1 c14.2.2.2.2.2.1 c14.2.2.2.2.2.2 c14.2.2.1 c14.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d15 : ∀ X, Inv P X c15.2.1 c15.2.2.2.1 c15.2.2.2.2.1 c15.2.2.2.2.2.1 c15.2.2.2.2.2.2 c15.2.2.1 c15.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d16 : ∀ X, Inv P X c16.2.1 c16.2.2.2.1 c16.2.2.2.2.1 c16.2.2.2.2.2.1 c16.2.2.2.2.2.2 c16.2.2.1 c16.1 → False := by
    refine chunk_sound C [c15] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c15, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d15
  have d17 : ∀ X, Inv P X c17.2.1 c17.2.2.2.1 c17.2.2.2.2.1 c17.2.2.2.2.2.1 c17.2.2.2.2.2.2 c17.2.2.1 c17.1 → False := by
    refine chunk_sound C [c14, c16] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c14, c16, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d14
    · exact d16
  have d18 : ∀ X, Inv P X c18.2.1 c18.2.2.2.1 c18.2.2.2.2.1 c18.2.2.2.2.2.1 c18.2.2.2.2.2.2 c18.2.2.1 c18.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d19 : ∀ X, Inv P X c19.2.1 c19.2.2.2.1 c19.2.2.2.2.1 c19.2.2.2.2.2.1 c19.2.2.2.2.2.2 c19.2.2.1 c19.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d20 : ∀ X, Inv P X c20.2.1 c20.2.2.2.1 c20.2.2.2.2.1 c20.2.2.2.2.2.1 c20.2.2.2.2.2.2 c20.2.2.1 c20.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d21 : ∀ X, Inv P X c21.2.1 c21.2.2.2.1 c21.2.2.2.2.1 c21.2.2.2.2.2.1 c21.2.2.2.2.2.2 c21.2.2.1 c21.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d22 : ∀ X, Inv P X c22.2.1 c22.2.2.2.1 c22.2.2.2.2.1 c22.2.2.2.2.2.1 c22.2.2.2.2.2.2 c22.2.2.1 c22.1 → False := by
    refine chunk_sound C [c20, c21] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c20, c21, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d20
    · exact d21
  have d23 : ∀ X, Inv P X c23.2.1 c23.2.2.2.1 c23.2.2.2.2.1 c23.2.2.2.2.2.1 c23.2.2.2.2.2.2 c23.2.2.1 c23.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d24 : ∀ X, Inv P X c24.2.1 c24.2.2.2.1 c24.2.2.2.2.1 c24.2.2.2.2.2.1 c24.2.2.2.2.2.2 c24.2.2.1 c24.1 → False := by
    refine chunk_sound C [c22, c23] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c22, c23, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d22
    · exact d23
  have d25 : ∀ X, Inv P X c25.2.1 c25.2.2.2.1 c25.2.2.2.2.1 c25.2.2.2.2.2.1 c25.2.2.2.2.2.2 c25.2.2.1 c25.1 → False := by
    refine chunk_sound C [c17, c18, c19, c24] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c17, c18, c19, c24, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d17
    · exact d18
    · exact d19
    · exact d24
  have d26 : ∀ X, Inv P X c26.2.1 c26.2.2.2.1 c26.2.2.2.2.1 c26.2.2.2.2.2.1 c26.2.2.2.2.2.2 c26.2.2.1 c26.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d27 : ∀ X, Inv P X c27.2.1 c27.2.2.2.1 c27.2.2.2.2.1 c27.2.2.2.2.2.1 c27.2.2.2.2.2.2 c27.2.2.1 c27.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d28 : ∀ X, Inv P X c28.2.1 c28.2.2.2.1 c28.2.2.2.2.1 c28.2.2.2.2.2.1 c28.2.2.2.2.2.2 c28.2.2.1 c28.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d29 : ∀ X, Inv P X c29.2.1 c29.2.2.2.1 c29.2.2.2.2.1 c29.2.2.2.2.2.1 c29.2.2.2.2.2.2 c29.2.2.1 c29.1 → False := by
    refine chunk_sound C [c26, c27, c28] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c26, c27, c28, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d26
    · exact d27
    · exact d28
  have d30 : ∀ X, Inv P X c30.2.1 c30.2.2.2.1 c30.2.2.2.2.1 c30.2.2.2.2.2.1 c30.2.2.2.2.2.2 c30.2.2.1 c30.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d31 : ∀ X, Inv P X c31.2.1 c31.2.2.2.1 c31.2.2.2.2.1 c31.2.2.2.2.2.1 c31.2.2.2.2.2.2 c31.2.2.1 c31.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d32 : ∀ X, Inv P X c32.2.1 c32.2.2.2.1 c32.2.2.2.2.1 c32.2.2.2.2.2.1 c32.2.2.2.2.2.2 c32.2.2.1 c32.1 → False := by
    refine chunk_sound C [c25, c29, c30, c31] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c25, c29, c30, c31, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d25
    · exact d29
    · exact d30
    · exact d31
  have d33 : ∀ X, Inv P X c33.2.1 c33.2.2.2.1 c33.2.2.2.2.1 c33.2.2.2.2.2.1 c33.2.2.2.2.2.2 c33.2.2.1 c33.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d34 : ∀ X, Inv P X c34.2.1 c34.2.2.2.1 c34.2.2.2.2.1 c34.2.2.2.2.2.1 c34.2.2.2.2.2.2 c34.2.2.1 c34.1 → False := by
    refine chunk_sound C [c33] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c33, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d33
  have d35 : ∀ X, Inv P X c35.2.1 c35.2.2.2.1 c35.2.2.2.2.1 c35.2.2.2.2.2.1 c35.2.2.2.2.2.2 c35.2.2.1 c35.1 → False := by
    refine chunk_sound C [c8, c9, c11, c12, c13, c32, c34] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c8, c9, c11, c12, c13, c32, c34, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d8
    · exact d9
    · exact d11
    · exact d12
    · exact d13
    · exact d32
    · exact d34
  have d36 : ∀ X, Inv P X c36.2.1 c36.2.2.2.1 c36.2.2.2.2.1 c36.2.2.2.2.2.1 c36.2.2.2.2.2.2 c36.2.2.1 c36.1 → False := by
    refine chunk_sound C [c35] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c35, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d35
  have d37 : ∀ X, Inv P X c37.2.1 c37.2.2.2.1 c37.2.2.2.2.1 c37.2.2.2.2.2.1 c37.2.2.2.2.2.2 c37.2.2.1 c37.1 → False := by
    refine chunk_sound C [c36] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c36, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d36
  have d38 : ∀ X, Inv P X c38.2.1 c38.2.2.2.1 c38.2.2.2.2.1 c38.2.2.2.2.2.1 c38.2.2.2.2.2.2 c38.2.2.1 c38.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d39 : ∀ X, Inv P X c39.2.1 c39.2.2.2.1 c39.2.2.2.2.1 c39.2.2.2.2.2.1 c39.2.2.2.2.2.2 c39.2.2.1 c39.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d40 : ∀ X, Inv P X c40.2.1 c40.2.2.2.1 c40.2.2.2.2.1 c40.2.2.2.2.2.1 c40.2.2.2.2.2.2 c40.2.2.1 c40.1 → False := by
    refine chunk_sound C [c39] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c39, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d39
  have d41 : ∀ X, Inv P X c41.2.1 c41.2.2.2.1 c41.2.2.2.2.1 c41.2.2.2.2.2.1 c41.2.2.2.2.2.2 c41.2.2.1 c41.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d42 : ∀ X, Inv P X c42.2.1 c42.2.2.2.1 c42.2.2.2.2.1 c42.2.2.2.2.2.1 c42.2.2.2.2.2.2 c42.2.2.1 c42.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d43 : ∀ X, Inv P X c43.2.1 c43.2.2.2.1 c43.2.2.2.2.1 c43.2.2.2.2.2.1 c43.2.2.2.2.2.2 c43.2.2.1 c43.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d44 : ∀ X, Inv P X c44.2.1 c44.2.2.2.1 c44.2.2.2.2.1 c44.2.2.2.2.2.1 c44.2.2.2.2.2.2 c44.2.2.1 c44.1 → False := by
    refine chunk_sound C [c38, c40, c41, c42, c43] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c38, c40, c41, c42, c43, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d38
    · exact d40
    · exact d41
    · exact d42
    · exact d43
  have d45 : ∀ X, Inv P X c45.2.1 c45.2.2.2.1 c45.2.2.2.2.1 c45.2.2.2.2.2.1 c45.2.2.2.2.2.2 c45.2.2.1 c45.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d46 : ∀ X, Inv P X c46.2.1 c46.2.2.2.1 c46.2.2.2.2.1 c46.2.2.2.2.2.1 c46.2.2.2.2.2.2 c46.2.2.1 c46.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d47 : ∀ X, Inv P X c47.2.1 c47.2.2.2.1 c47.2.2.2.2.1 c47.2.2.2.2.2.1 c47.2.2.2.2.2.2 c47.2.2.1 c47.1 → False := by
    refine chunk_sound C [c46] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c46, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d46
  have d48 : ∀ X, Inv P X c48.2.1 c48.2.2.2.1 c48.2.2.2.2.1 c48.2.2.2.2.2.1 c48.2.2.2.2.2.2 c48.2.2.1 c48.1 → False := by
    refine chunk_sound C [c47] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c47, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d47
  have d49 : ∀ X, Inv P X c49.2.1 c49.2.2.2.1 c49.2.2.2.2.1 c49.2.2.2.2.2.1 c49.2.2.2.2.2.2 c49.2.2.1 c49.1 → False := by
    refine chunk_sound C [c48] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c48, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d48
  have d50 : ∀ X, Inv P X c50.2.1 c50.2.2.2.1 c50.2.2.2.2.1 c50.2.2.2.2.2.1 c50.2.2.2.2.2.2 c50.2.2.1 c50.1 → False := by
    refine chunk_sound C [c45, c49] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c45, c49, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d45
    · exact d49
  have d51 : ∀ X, Inv P X c51.2.1 c51.2.2.2.1 c51.2.2.2.2.1 c51.2.2.2.2.2.1 c51.2.2.2.2.2.2 c51.2.2.1 c51.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d52 : ∀ X, Inv P X c52.2.1 c52.2.2.2.1 c52.2.2.2.2.1 c52.2.2.2.2.2.1 c52.2.2.2.2.2.2 c52.2.2.1 c52.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d53 : ∀ X, Inv P X c53.2.1 c53.2.2.2.1 c53.2.2.2.2.1 c53.2.2.2.2.2.1 c53.2.2.2.2.2.2 c53.2.2.1 c53.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d54 : ∀ X, Inv P X c54.2.1 c54.2.2.2.1 c54.2.2.2.2.1 c54.2.2.2.2.2.1 c54.2.2.2.2.2.2 c54.2.2.1 c54.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d55 : ∀ X, Inv P X c55.2.1 c55.2.2.2.1 c55.2.2.2.2.1 c55.2.2.2.2.2.1 c55.2.2.2.2.2.2 c55.2.2.1 c55.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d56 : ∀ X, Inv P X c56.2.1 c56.2.2.2.1 c56.2.2.2.2.1 c56.2.2.2.2.2.1 c56.2.2.2.2.2.2 c56.2.2.1 c56.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d57 : ∀ X, Inv P X c57.2.1 c57.2.2.2.1 c57.2.2.2.2.1 c57.2.2.2.2.2.1 c57.2.2.2.2.2.2 c57.2.2.1 c57.1 → False := by
    refine chunk_sound C [c55, c56] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c55, c56, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d55
    · exact d56
  have d58 : ∀ X, Inv P X c58.2.1 c58.2.2.2.1 c58.2.2.2.2.1 c58.2.2.2.2.2.1 c58.2.2.2.2.2.2 c58.2.2.1 c58.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d59 : ∀ X, Inv P X c59.2.1 c59.2.2.2.1 c59.2.2.2.2.1 c59.2.2.2.2.2.1 c59.2.2.2.2.2.2 c59.2.2.1 c59.1 → False := by
    refine chunk_sound C [c58] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c58, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d58
  have d60 : ∀ X, Inv P X c60.2.1 c60.2.2.2.1 c60.2.2.2.2.1 c60.2.2.2.2.2.1 c60.2.2.2.2.2.2 c60.2.2.1 c60.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d61 : ∀ X, Inv P X c61.2.1 c61.2.2.2.1 c61.2.2.2.2.1 c61.2.2.2.2.2.1 c61.2.2.2.2.2.2 c61.2.2.1 c61.1 → False := by
    refine chunk_sound C [c57, c59, c60] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c57, c59, c60, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d57
    · exact d59
    · exact d60
  have d62 : ∀ X, Inv P X c62.2.1 c62.2.2.2.1 c62.2.2.2.2.1 c62.2.2.2.2.2.1 c62.2.2.2.2.2.2 c62.2.2.1 c62.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d63 : ∀ X, Inv P X c63.2.1 c63.2.2.2.1 c63.2.2.2.2.1 c63.2.2.2.2.2.1 c63.2.2.2.2.2.2 c63.2.2.1 c63.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d64 : ∀ X, Inv P X c64.2.1 c64.2.2.2.1 c64.2.2.2.2.1 c64.2.2.2.2.2.1 c64.2.2.2.2.2.2 c64.2.2.1 c64.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d65 : ∀ X, Inv P X c65.2.1 c65.2.2.2.1 c65.2.2.2.2.1 c65.2.2.2.2.2.1 c65.2.2.2.2.2.2 c65.2.2.1 c65.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d66 : ∀ X, Inv P X c66.2.1 c66.2.2.2.1 c66.2.2.2.2.1 c66.2.2.2.2.2.1 c66.2.2.2.2.2.2 c66.2.2.1 c66.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d67 : ∀ X, Inv P X c67.2.1 c67.2.2.2.1 c67.2.2.2.2.1 c67.2.2.2.2.2.1 c67.2.2.2.2.2.2 c67.2.2.1 c67.1 → False := by
    refine chunk_sound C [c66] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c66, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d66
  have d68 : ∀ X, Inv P X c68.2.1 c68.2.2.2.1 c68.2.2.2.2.1 c68.2.2.2.2.2.1 c68.2.2.2.2.2.2 c68.2.2.1 c68.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d69 : ∀ X, Inv P X c69.2.1 c69.2.2.2.1 c69.2.2.2.2.1 c69.2.2.2.2.2.1 c69.2.2.2.2.2.2 c69.2.2.1 c69.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d70 : ∀ X, Inv P X c70.2.1 c70.2.2.2.1 c70.2.2.2.2.1 c70.2.2.2.2.2.1 c70.2.2.2.2.2.2 c70.2.2.1 c70.1 → False := by
    refine chunk_sound C [c69] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c69, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d69
  have d71 : ∀ X, Inv P X c71.2.1 c71.2.2.2.1 c71.2.2.2.2.1 c71.2.2.2.2.2.1 c71.2.2.2.2.2.2 c71.2.2.1 c71.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d72 : ∀ X, Inv P X c72.2.1 c72.2.2.2.1 c72.2.2.2.2.1 c72.2.2.2.2.2.1 c72.2.2.2.2.2.2 c72.2.2.1 c72.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d73 : ∀ X, Inv P X c73.2.1 c73.2.2.2.1 c73.2.2.2.2.1 c73.2.2.2.2.2.1 c73.2.2.2.2.2.2 c73.2.2.1 c73.1 → False := by
    refine chunk_sound C [c64, c65, c67, c68, c70, c71, c72] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c64, c65, c67, c68, c70, c71, c72, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d64
    · exact d65
    · exact d67
    · exact d68
    · exact d70
    · exact d71
    · exact d72
  have d74 : ∀ X, Inv P X c74.2.1 c74.2.2.2.1 c74.2.2.2.2.1 c74.2.2.2.2.2.1 c74.2.2.2.2.2.2 c74.2.2.1 c74.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d75 : ∀ X, Inv P X c75.2.1 c75.2.2.2.1 c75.2.2.2.2.1 c75.2.2.2.2.2.1 c75.2.2.2.2.2.2 c75.2.2.1 c75.1 → False := by
    refine chunk_sound C [c74] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c74, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d74
  have d76 : ∀ X, Inv P X c76.2.1 c76.2.2.2.1 c76.2.2.2.2.1 c76.2.2.2.2.2.1 c76.2.2.2.2.2.2 c76.2.2.1 c76.1 → False := by
    refine chunk_sound C [c63, c73, c75] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c63, c73, c75, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d63
    · exact d73
    · exact d75
  have d77 : ∀ X, Inv P X c77.2.1 c77.2.2.2.1 c77.2.2.2.2.1 c77.2.2.2.2.2.1 c77.2.2.2.2.2.2 c77.2.2.1 c77.1 → False := by
    refine chunk_sound C [c62, c76] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c62, c76, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d62
    · exact d76
  have d78 : ∀ X, Inv P X c78.2.1 c78.2.2.2.1 c78.2.2.2.2.1 c78.2.2.2.2.2.1 c78.2.2.2.2.2.2 c78.2.2.1 c78.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d79 : ∀ X, Inv P X c79.2.1 c79.2.2.2.1 c79.2.2.2.2.1 c79.2.2.2.2.2.1 c79.2.2.2.2.2.2 c79.2.2.1 c79.1 → False := by
    refine chunk_sound C [c77, c78] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c77, c78, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d77
    · exact d78
  have d80 : ∀ X, Inv P X c80.2.1 c80.2.2.2.1 c80.2.2.2.2.1 c80.2.2.2.2.2.1 c80.2.2.2.2.2.2 c80.2.2.1 c80.1 → False := by
    refine chunk_sound C [c54, c61, c79] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c54, c61, c79, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d54
    · exact d61
    · exact d79
  have d81 : ∀ X, Inv P X c81.2.1 c81.2.2.2.1 c81.2.2.2.2.1 c81.2.2.2.2.2.1 c81.2.2.2.2.2.2 c81.2.2.1 c81.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d82 : ∀ X, Inv P X c82.2.1 c82.2.2.2.1 c82.2.2.2.2.1 c82.2.2.2.2.2.1 c82.2.2.2.2.2.2 c82.2.2.1 c82.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d83 : ∀ X, Inv P X c83.2.1 c83.2.2.2.1 c83.2.2.2.2.1 c83.2.2.2.2.2.1 c83.2.2.2.2.2.2 c83.2.2.1 c83.1 → False := by
    refine chunk_sound C [c82] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c82, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d82
  have d84 : ∀ X, Inv P X c84.2.1 c84.2.2.2.1 c84.2.2.2.2.1 c84.2.2.2.2.2.1 c84.2.2.2.2.2.2 c84.2.2.1 c84.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d85 : ∀ X, Inv P X c85.2.1 c85.2.2.2.1 c85.2.2.2.2.1 c85.2.2.2.2.2.1 c85.2.2.2.2.2.2 c85.2.2.1 c85.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d86 : ∀ X, Inv P X c86.2.1 c86.2.2.2.1 c86.2.2.2.2.1 c86.2.2.2.2.2.1 c86.2.2.2.2.2.2 c86.2.2.1 c86.1 → False := by
    refine chunk_sound C [c84, c85] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c84, c85, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d84
    · exact d85
  have d87 : ∀ X, Inv P X c87.2.1 c87.2.2.2.1 c87.2.2.2.2.1 c87.2.2.2.2.2.1 c87.2.2.2.2.2.2 c87.2.2.1 c87.1 → False := by
    refine chunk_sound C [c86] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c86, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d86
  have d88 : ∀ X, Inv P X c88.2.1 c88.2.2.2.1 c88.2.2.2.2.1 c88.2.2.2.2.2.1 c88.2.2.2.2.2.2 c88.2.2.1 c88.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d89 : ∀ X, Inv P X c89.2.1 c89.2.2.2.1 c89.2.2.2.2.1 c89.2.2.2.2.2.1 c89.2.2.2.2.2.2 c89.2.2.1 c89.1 → False := by
    refine chunk_sound C [c87, c88] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c87, c88, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d87
    · exact d88
  have d90 : ∀ X, Inv P X c90.2.1 c90.2.2.2.1 c90.2.2.2.2.1 c90.2.2.2.2.2.1 c90.2.2.2.2.2.2 c90.2.2.1 c90.1 → False := by
    refine chunk_sound C [c52, c53, c80, c81, c83, c89] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c52, c53, c80, c81, c83, c89, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d52
    · exact d53
    · exact d80
    · exact d81
    · exact d83
    · exact d89
  have d91 : ∀ X, Inv P X c91.2.1 c91.2.2.2.1 c91.2.2.2.2.1 c91.2.2.2.2.2.1 c91.2.2.2.2.2.2 c91.2.2.1 c91.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d92 : ∀ X, Inv P X c92.2.1 c92.2.2.2.1 c92.2.2.2.2.1 c92.2.2.2.2.2.1 c92.2.2.2.2.2.2 c92.2.2.1 c92.1 → False := by
    refine chunk_sound C [c44, c50, c51, c90, c91] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c44, c50, c51, c90, c91, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d44
    · exact d50
    · exact d51
    · exact d90
    · exact d91
  have d93 : ∀ X, Inv P X c93.2.1 c93.2.2.2.1 c93.2.2.2.2.1 c93.2.2.2.2.2.1 c93.2.2.2.2.2.2 c93.2.2.1 c93.1 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d94 : ∀ X, Inv P X c94.2.1 c94.2.2.2.1 c94.2.2.2.2.1 c94.2.2.2.2.2.1 c94.2.2.2.2.2.2 c94.2.2.1 c94.1 → False := by
    refine chunk_sound C [c93] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c93, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d93
  have d95 : ∀ X, Inv P X c95.2.1 c95.2.2.2.1 c95.2.2.2.2.1 c95.2.2.2.2.2.1 c95.2.2.2.2.2.2 c95.2.2.1 c95.1 → False := by
    refine chunk_sound C [c3, c5, c37, c92, c94] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c3, c5, c37, c92, c94, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d3
    · exact d5
    · exact d37
    · exact d92
    · exact d94
  have d96 : ∀ X, Inv P X 3 2 1 [7, 11, 13, 23, 43, 47, 103, 137, 257, 547] [(47, 32), (103, 64)] 138234712761040896 92301013238360927 → False := by
    refine chunk_sound C [c95] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [c95, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d95
  exact d96

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H1_R1.H1 := by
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
  have h103P : 103 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, hd103, hn0⟩⟩, by decide⟩
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h47P h103P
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
  have h13P := S1 13 (by norm_num) (by norm_num) (hn3 (by norm_num)) 103 h103P (by norm_num)
  have h7P := S1 7 (by norm_num) (by norm_num) (hn3 (by norm_num)) 13 h13P (by norm_num)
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
      hc257 := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.Bound103Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H1_R1.H1 := OMA.Bound103Search.step_proof
