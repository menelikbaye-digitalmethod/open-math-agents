import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-! For odd exponents with 5, 7, 11 and 17 present, the residual successor product has no factor 3. The search and soundness lemmas are adapted from @aroth01. The peeled balance and forced primes are from the parent reduction by @Raimo33. -/
namespace OMA.OddBothSearch

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)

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
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 7)) 0)))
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
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 547)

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

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (8)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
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
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc5 : ∀ p ∈ P, ¬ 547 ∣ p + 1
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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 547 := by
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

def x0 : List ℕ := [5,7,11,17,23,137,547]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 13 (2 ^ Nat.log2 13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d0 : ∀ X, Inv P X 98305 65536 3 [] [(8191, 4096), (541, 512), (103, 64), (73, 64), (11, 8)] 1860932824326928069935759360 930909847517905230499488965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X 97 64 1 [137, 547] [(73, 64), (13, 8), (11, 8), (17, 16)] 14816281570836480 7526046855982655 → False := by
    refine chunk_sound C [(930909847517905230499488965,98305,1860932824326928069935759360,65536,3,[],[(8191, 4096), (541, 512), (103, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d0
  have d2 : ∀ X, Inv P X 3073 2048 2 [] [(1663, 1024), (31, 16), (43, 32), (19, 16), (17, 16)] 12344681325637140480 6176816965330756745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d3 : ∀ X, Inv P X 97 64 1 [137, 547] [(67, 64), (43, 32), (13, 8), (19, 16)] 15764692197703680 8027597553530555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d4 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (4831, 4096), (1951, 1024), (13, 8), (11, 8), (17, 16)] 122773841501548221803381391360 61424558360214751370039075705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d5 : ∀ X, Inv P X 1537 1024 2 [] [(151, 128), (61, 32), (13, 8), (11, 8), (17, 16)] 1588946088461598720 795629376269582855 → False := by
    refine chunk_sound C [(61424558360214751370039075705,12289,122773841501548221803381391360,8192,2,[],[(8191, 4096), (4831, 4096), (1951, 1024), (13, 8), (11, 8), (17, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d4
  have d6 : ∀ X, Inv P X 25165825 16777216 4 [] [(131071, 65536), (16381, 8192), (4327, 4096), (607, 512), (61, 32), (13, 8), (11, 8)] 71333147584414286850975652441812872724480 35682884471958156877216392553469449008095 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d7 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048573, 524288), (131071, 65536), (155383, 131072), (8191, 4096), (4327, 4096), (61, 32), (13, 8), (11, 8)] 7225009712467717684710218640420273976239404750075729018880 3614157843868201964207919046363004349906976924712689829705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d8 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (155383, 131072), (4327, 4096), (61, 32), (13, 8), (11, 8)] 7224141532230775959635714134730934974394035548666472693760 3613723554707287661200412465705442369436291260393168156995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d9 : ∀ X, Inv P X 98305 65536 3 [] [(19423, 16384), (8191, 4096), (4327, 4096), (61, 32), (13, 8), (11, 8)] 645287435925223999523316562793594880 322796814938006663574629542465667435 → False := by
    refine chunk_sound C [(3614157843868201964207919046363004349906976924712689829705,3145729,7225009712467717684710218640420273976239404750075729018880,2097152,3,[],[(1048573, 524288), (131071, 65536), (155383, 131072), (8191, 4096), (4327, 4096), (61, 32), (13, 8), (11, 8)]), (3613723554707287661200412465705442369436291260393168156995,3145729,7224141532230775959635714134730934974394035548666472693760,2097152,3,[],[(1048447, 524288), (524287, 262144), (131071, 65536), (155383, 131072), (4327, 4096), (61, 32), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d7
    · exact d8
  have d10 : ∀ X, Inv P X 6145 4096 2 [] [(607, 512), (541, 512), (61, 32), (13, 8), (11, 8)] 936995152581450918789120 468909584238051032161085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (34687, 32768), (19423, 16384), (8191, 4096), (487, 256), (13, 8), (11, 8)] 610345405148634210897949463615811448995840 305314475146303694111518232448186230032295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d12 : ∀ X, Inv P X 24577 16384 2 [] [(19423, 16384), (8191, 4096), (487, 256), (271, 256), (13, 8), (11, 8)] 134241406140871639818711796285440 67154333288255041811077751991335 → False := by
    refine chunk_sound C [(305314475146303694111518232448186230032295,196609,610345405148634210897949463615811448995840,131072,3,[],[(131071, 65536), (34687, 32768), (19423, 16384), (8191, 4096), (487, 256), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d11
  have d13 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (607, 512), (487, 256), (271, 256), (13, 8), (11, 8)] 6911110283199734339925442560 3457464515690420728573225145 → False := by
    refine chunk_sound C [(67154333288255041811077751991335,24577,134241406140871639818711796285440,16384,2,[],[(19423, 16384), (8191, 4096), (487, 256), (271, 256), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d12
  have d14 : ∀ X, Inv P X 49153 32768 3 [] [(19423, 16384), (8191, 4096), (9133, 8192), (271, 256), (61, 32)] 6565227831761212287467225145923673784320 3284170215022219058154491886738944324105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d15 : ∀ X, Inv P X 385 256 2 [547] [(271, 256), (61, 32), (13, 8), (19, 16), (11, 8)] 2843377210931281920 1427917622311635455 → False := by
    refine chunk_sound C [(35682884471958156877216392553469449008095,25165825,71333147584414286850975652441812872724480,16777216,4,[],[(131071, 65536), (16381, 8192), (4327, 4096), (607, 512), (61, 32), (13, 8), (11, 8)]), (322796814938006663574629542465667435,98305,645287435925223999523316562793594880,65536,3,[],[(19423, 16384), (8191, 4096), (4327, 4096), (61, 32), (13, 8), (11, 8)]), (468909584238051032161085,6145,936995152581450918789120,4096,2,[],[(607, 512), (541, 512), (61, 32), (13, 8), (11, 8)]), (3457464515690420728573225145,12289,6911110283199734339925442560,8192,2,[],[(8191, 4096), (607, 512), (487, 256), (271, 256), (13, 8), (11, 8)]), (3284170215022219058154491886738944324105,49153,6565227831761212287467225145923673784320,32768,3,[],[(19423, 16384), (8191, 4096), (9133, 8192), (271, 256), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d6
    · exact d9
    · exact d10
    · exact d13
    · exact d14
  have d16 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (154591, 131072), (73063, 65536), (8191, 4096), (67, 64), (31, 16)] 2437399808742671664216487517403113106814170908590080 1219266491170281659761497318071184392224085789580455 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d17 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (9133, 8192), (4831, 4096), (67, 64), (31, 16)] 1646365989856152440956899009264353280 823588584561284617352543607020865185 → False := by
    refine chunk_sound C [(1219266491170281659761497318071184392224085789580455,196609,2437399808742671664216487517403113106814170908590080,131072,3,[],[(131071, 65536), (154591, 131072), (73063, 65536), (8191, 4096), (67, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d16
  have d18 : ∀ X, Inv P X 6145 4096 2 [] [(3967, 2048), (4831, 4096), (571, 512), (67, 64)] 19112654245022011219519733760 9562933234813359174349971395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d19 : ∀ X, Inv P X 3073 2048 2 [] [(571, 512), (151, 128), (67, 64), (31, 16)] 996833017045199093760 498990049966318545635 → False := by
    refine chunk_sound C [(823588584561284617352543607020865185,49153,1646365989856152440956899009264353280,32768,3,[],[(8191, 4096), (9133, 8192), (4831, 4096), (67, 64), (31, 16)]), (9562933234813359174349971395,6145,19112654245022011219519733760,4096,2,[],[(3967, 2048), (4831, 4096), (571, 512), (67, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d17
    · exact d18
  have d20 : ∀ X, Inv P X 385 256 2 [547] [(151, 128), (67, 64), (31, 16), (13, 8), (11, 8)] 1742715064764334080 873888003443640185 → False := by
    refine chunk_sound C [(498990049966318545635,3073,996833017045199093760,2048,2,[],[(571, 512), (151, 128), (67, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d19
  have d21 : ∀ X, Inv P X 12582913 8388608 4 [] [(4194271, 2097152), (2029567, 1048576), (16381, 8192), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)] 217987418739858845096693006576466827481836421120 109043563393783463452409944760734604309791484915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d22 : ∀ X, Inv P X 1572865 1048576 3 [] [(131071, 65536), (16381, 8192), (991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)] 25607738768942190684685342573854720 12809735275367429636607209437192595 → False := by
    refine chunk_sound C [(109043563393783463452409944760734604309791484915,12582913,217987418739858845096693006576466827481836421120,8388608,4,[],[(4194271, 2097152), (2029567, 1048576), (16381, 8192), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d21
  have d23 : ∀ X, Inv P X 98305 65536 3 [] [(34303, 32768), (37657, 32768), (8191, 4096), (127, 64), (13, 8), (11, 8)] 15406230728556703843647944927477760 7706744359501614157096249017629495 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d24 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)] 11925988409317919482183680 5966135760152889871895345 → False := by
    refine chunk_sound C [(7706744359501614157096249017629495,98305,15406230728556703843647944927477760,65536,3,[],[(34303, 32768), (37657, 32768), (8191, 4096), (127, 64), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d23
  have d25 : ∀ X, Inv P X 6145 4096 2 [] [(991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)] 1455809131996816343040 728376969863617369295 → False := by
    refine chunk_sound C [(12809735275367429636607209437192595,1572865,25607738768942190684685342573854720,1048576,3,[],[(131071, 65536), (16381, 8192), (991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)]), (5966135760152889871895345,24577,11925988409317919482183680,16384,2,[],[(8191, 4096), (991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d22
    · exact d24
  have d26 : ∀ X, Inv P X 3145729 2097152 3 [] [(1508671, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (127, 64), (31, 16), (19, 16)] 4446676014455975582874214317521168042431610880 2224355211679692006878429296672960533349318385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d27 : ∀ X, Inv P X 3145729 2097152 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)] 2947410712504756224596343219414934487040 1474380571827583354408236982531619241935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d28 : ∀ X, Inv P X 1572865 1048576 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)] 2947410712504756224596343219414934487040 1474380571827583354408236982531619241935 → False := by
    refine chunk_sound C [(1474380571827583354408236982531619241935,3145729,2947410712504756224596343219414934487040,2097152,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d27
  have d29 : ∀ X, Inv P X 786433 524288 3 [] [(131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)] 5621739792832863282387434424238080 2812163131696157551890924212371505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d30 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (253951, 131072), (262111, 131072), (1663, 1024), (2143, 2048), (127, 64), (19, 16), (11, 8)] 1496818951059840410611456133234119159767367680 748752285882362011954770948373148941168469585 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d31 : ∀ X, Inv P X 196609 131072 3 [] [(8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)] 42890470831549555071925616640 21455265708632401918738120655 → False := by
    refine chunk_sound C [(748752285882362011954770948373148941168469585,786433,1496818951059840410611456133234119159767367680,524288,3,[],[(524287, 262144), (253951, 131072), (262111, 131072), (1663, 1024), (2143, 2048), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d30
  have d32 : ∀ X, Inv P X 12582913 8388608 4 [] [(4194271, 2097152), (1048447, 524288), (524287, 262144), (126943, 65536), (26407, 16384), (2143, 2048), (19, 16), (11, 8)] 342126917894667121876731970734545532108244580250055974057431531520 171141710044112792183069489185909927072778207379473866620677266355 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d33 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (126943, 65536), (26407, 16384), (8191, 4096), (2143, 2048), (19, 16), (11, 8)] 77800745451209589003520005847502496130748704012369920 38918213671737161810919788916980150702327538757928915 → False := by
    refine chunk_sound C [(171141710044112792183069489185909927072778207379473866620677266355,12582913,342126917894667121876731970734545532108244580250055974057431531520,8388608,4,[],[(4194271, 2097152), (1048447, 524288), (524287, 262144), (126943, 65536), (26407, 16384), (2143, 2048), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d32
  have d34 : ∀ X, Inv P X 3073 2048 2 [] [(2143, 2048), (127, 64), (31, 16), (13, 8), (19, 16), (11, 8)] 3146426188509248225280 1575087635133937459535 → False := by
    refine chunk_sound C [(38918213671737161810919788916980150702327538757928915,786433,77800745451209589003520005847502496130748704012369920,524288,3,[],[(524287, 262144), (131071, 65536), (126943, 65536), (26407, 16384), (8191, 4096), (2143, 2048), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d33
  have d35 : ∀ X, Inv P X 12582913 8388608 4 [] [(1015423, 524288), (131071, 65536), (34303, 32768), (16381, 8192), (1663, 1024), (127, 64), (19, 16), (11, 8)] 47105208218651851348269163530121842357021771804180480 23563375483386318045983921925943462905381811271242265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d36 : ∀ X, Inv P X 393217 262144 3 [] [(274423, 262144), (16381, 8192), (7933, 4096), (1663, 1024), (127, 64), (19, 16), (11, 8)] 97125589540978447978900604830720457313185955840 48585245599804990167737173689354897340539117215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d37 : ∀ X, Inv P X 98305 65536 3 [] [(34303, 32768), (16381, 8192), (7933, 4096), (1663, 1024), (127, 64), (19, 16), (11, 8)] 353925274542235547834375290902838153052160 177045093158390478085791546952532759063705 → False := by
    refine chunk_sound C [(23563375483386318045983921925943462905381811271242265,12582913,47105208218651851348269163530121842357021771804180480,8388608,4,[],[(1015423, 524288), (131071, 65536), (34303, 32768), (16381, 8192), (1663, 1024), (127, 64), (19, 16), (11, 8)]), (48585245599804990167737173689354897340539117215,393217,97125589540978447978900604830720457313185955840,262144,3,[],[(274423, 262144), (16381, 8192), (7933, 4096), (1663, 1024), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d35
    · exact d36
  have d38 : ∀ X, Inv P X 3073 2048 2 [] [(1663, 1024), (127, 64), (67, 64), (31, 16), (19, 16), (11, 8)] 2442002414962401607680 1222291524604637421935 → False := by
    refine chunk_sound C [(177045093158390478085791546952532759063705,98305,353925274542235547834375290902838153052160,65536,3,[],[(34303, 32768), (16381, 8192), (7933, 4096), (1663, 1024), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d37
  have d39 : ∀ X, Inv P X 1537 1024 2 [] [(127, 64), (67, 64), (31, 16), (13, 8), (19, 16), (11, 8)] 1467549528222597120 734991896936041745 → False := by
    refine chunk_sound C [(2224355211679692006878429296672960533349318385,3145729,4446676014455975582874214317521168042431610880,2097152,3,[],[(1508671, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (127, 64), (31, 16), (19, 16)]), (1474380571827583354408236982531619241935,1572865,2947410712504756224596343219414934487040,1048576,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)]), (2812163131696157551890924212371505,786433,5621739792832863282387434424238080,524288,3,[],[(131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)]), (21455265708632401918738120655,196609,42890470831549555071925616640,131072,3,[],[(8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)]), (1575087635133937459535,3073,3146426188509248225280,2048,2,[],[(2143, 2048), (127, 64), (31, 16), (13, 8), (19, 16), (11, 8)]), (1222291524604637421935,3073,2442002414962401607680,2048,2,[],[(1663, 1024), (127, 64), (67, 64), (31, 16), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d26
    · exact d28
    · exact d29
    · exact d31
    · exact d34
    · exact d38
  have d40 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (9661, 8192), (7933, 4096), (823, 512), (541, 512), (11, 8)] 3898468023210097104347452470694673163894128640 1950205114088529351627036291380301844276477295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d41 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (63463, 32768), (16381, 8192), (4327, 4096), (127, 64), (19, 16), (11, 8)] 5566315562023529613503353808168802162079916735729234482047221760 2784433394442751044429114668009806701293929339444257686562182705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d42 : ∀ X, Inv P X 98305 65536 3 [] [(63463, 32768), (16381, 8192), (4327, 4096), (127, 64), (103, 64), (19, 16), (11, 8)] 383990785198467801868308965745851477013446000640 192086132916562145768374238324672473135454728655 → False := by
    refine chunk_sound C [(2784433394442751044429114668009806701293929339444257686562182705,786433,5566315562023529613503353808168802162079916735729234482047221760,524288,3,[],[(524287, 262144), (210943, 131072), (131071, 65536), (63463, 32768), (16381, 8192), (4327, 4096), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d41
  have d43 : ∀ X, Inv P X 6291457 4194304 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)] 48211951400221954293736853349890996670861511391071850053547127755243520 24117000472157611697647997946193670950410123971516989681061327404837205 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d44 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)] 45978587491414010164029294403533748377187982337032817954237972480 22999829742094839079060778740434543851892165802015681961161814585 → False := by
    refine chunk_sound C [(24117000472157611697647997946193670950410123971516989681061327404837205,6291457,48211951400221954293736853349890996670861511391071850053547127755243520,4194304,3,[],[(1048573, 524288), (524221, 262144), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d43
  have d45 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)] 167290186200499838558414666967008543395608899805511680 83683746905518145855718329992754632816507554813094355 → False := by
    refine chunk_sound C [(22999829742094839079060778740434543851892165802015681961161814585,786433,45978587491414010164029294403533748377187982337032817954237972480,524288,3,[],[(524287, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d44
  have d46 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (13183, 8192), (8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)] 638239325938910994378031783996949942755802480640 319268351597293306483582642440624898674636145805 → False := by
    refine chunk_sound C [(83683746905518145855718329992754632816507554813094355,393217,167290186200499838558414666967008543395608899805511680,262144,3,[],[(262111, 131072), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d45
  have d47 : ∀ X, Inv P X 98305 65536 3 [] [(13183, 8192), (8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)] 4869379622947013812088255187965011159941120 2435842799683326643449600921947836658563955 → False := by
    refine chunk_sound C [(319268351597293306483582642440624898674636145805,196609,638239325938910994378031783996949942755802480640,131072,3,[],[(131071, 65536), (13183, 8192), (8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d46
  have d48 : ∀ X, Inv P X 49153 32768 3 [] [(26161, 16384), (8191, 4096), (7933, 4096), (4327, 4096), (19, 16), (11, 8)] 9662675189285480533362631388618069020508160 4833807440075514550503300441407673126351485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d49 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (103, 64), (19, 16), (11, 8)] 369340080624015003950868870446375239680 184771508737262128760494646282927759885 → False := by
    refine chunk_sound C [(192086132916562145768374238324672473135454728655,98305,383990785198467801868308965745851477013446000640,65536,3,[],[(63463, 32768), (16381, 8192), (4327, 4096), (127, 64), (103, 64), (19, 16), (11, 8)]), (2435842799683326643449600921947836658563955,98305,4869379622947013812088255187965011159941120,65536,3,[],[(13183, 8192), (8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)]), (4833807440075514550503300441407673126351485,49153,9662675189285480533362631388618069020508160,32768,3,[],[(26161, 16384), (8191, 4096), (7933, 4096), (4327, 4096), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d42
    · exact d47
    · exact d48
  have d50 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (7933, 4096), (3343, 2048), (541, 512), (127, 64), (103, 64)] 285368121443323977174608480307920240640 142752751030429234214544396238462560965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d51 : ∀ X, Inv P X 50331649 33554432 4 [] [(8126431, 4194304), (524287, 262144), (308101, 262144), (131071, 65536), (16381, 8192), (271, 256), (103, 64), (11, 8)] 2642354810806122049768086688209327156946368771097994947807150080 1321781538635162152082379239120111259441847234286331384607358135 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d52 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (16381, 8192), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)] 7926384858608998621242196081043539230720 3965041206749934334927377815334361573205 → False := by
    refine chunk_sound C [(1321781538635162152082379239120111259441847234286331384607358135,50331649,2642354810806122049768086688209327156946368771097994947807150080,33554432,4,[],[(8126431, 4194304), (524287, 262144), (308101, 262144), (131071, 65536), (16381, 8192), (271, 256), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d51
  have d53 : ∀ X, Inv P X 98305 65536 3 [] [(16381, 8192), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)] 60473517292854298562944000862453760 30251094496493765477698177440733355 → False := by
    refine chunk_sound C [(3965041206749934334927377815334361573205,196609,7926384858608998621242196081043539230720,131072,3,[],[(131071, 65536), (16381, 8192), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d52
  have d54 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (26161, 16384), (34687, 32768), (8191, 4096), (1213, 1024), (31, 16), (11, 8)] 230212209542381659210206472018780602654255879290880 115158888683717410740050886383236907280880801936745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d55 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (190783, 131072), (52321, 32768), (8191, 4096), (1213, 1024), (31, 16)] 126358790878716874032173779791481996167026269224960 63208770852623388216945659670383541532390141409015 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d56 : ∀ X, Inv P X 6291457 4194304 3 [] [(4194271, 2097152), (1048573, 524288), (524221, 262144), (253951, 131072), (52321, 32768), (1213, 1024), (271, 256), (11, 8)] 53289652711618843773509130271494196606610156676620028930173677377191619833364480 26657014512989791296280069704445201488308668861568826539866920217523308579298705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d57 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (52321, 32768), (8191, 4096), (1213, 1024), (271, 256), (31, 16), (11, 8)] 662313353733630042520199701188160412650045440 331312385551246118453665471611115987967429705 → False := by
    refine chunk_sound C [(26657014512989791296280069704445201488308668861568826539866920217523308579298705,6291457,53289652711618843773509130271494196606610156676620028930173677377191619833364480,4194304,3,[],[(4194271, 2097152), (1048573, 524288), (524221, 262144), (253951, 131072), (52321, 32768), (1213, 1024), (271, 256), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d56
  have d58 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)] 3691461194778067303317299527680 1846718423569609027391378880455 → False := by
    refine chunk_sound C [(115158888683717410740050886383236907280880801936745,786433,230212209542381659210206472018780602654255879290880,524288,3,[],[(524287, 262144), (131071, 65536), (26161, 16384), (34687, 32768), (8191, 4096), (1213, 1024), (31, 16), (11, 8)]), (63208770852623388216945659670383541532390141409015,196609,126358790878716874032173779791481996167026269224960,131072,3,[],[(131071, 65536), (190783, 131072), (52321, 32768), (8191, 4096), (1213, 1024), (31, 16)]), (331312385551246118453665471611115987967429705,196609,662313353733630042520199701188160412650045440,131072,3,[],[(131071, 65536), (52321, 32768), (8191, 4096), (1213, 1024), (271, 256), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d54
    · exact d55
    · exact d57
  have d59 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)] 3691461194778067303317299527680 1846718423569609027391378880455 → False := by
    refine chunk_sound C [(30251094496493765477698177440733355,98305,60473517292854298562944000862453760,65536,3,[],[(16381, 8192), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)]), (1846718423569609027391378880455,24577,3691461194778067303317299527680,16384,2,[],[(8191, 4096), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d53
    · exact d58
  have d60 : ∀ X, Inv P X 98305 65536 3 [] [(991, 512), (607, 512), (271, 256), (127, 64), (103, 64), (11, 8)] 368214892137690764012421120 184194479408962881177354035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d61 : ∀ X, Inv P X 385 256 2 [547] [(271, 256), (127, 64), (103, 64), (31, 16), (19, 16), (11, 8)] 610500603740600401920 306206400286204973555 → False := by
    refine chunk_sound C [(184771508737262128760494646282927759885,12289,369340080624015003950868870446375239680,8192,2,[],[(8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (103, 64), (19, 16), (11, 8)]), (142752751030429234214544396238462560965,49153,285368121443323977174608480307920240640,32768,3,[],[(8191, 4096), (7933, 4096), (3343, 2048), (541, 512), (127, 64), (103, 64)]), (1846718423569609027391378880455,12289,3691461194778067303317299527680,8192,2,[],[(8191, 4096), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)]), (184194479408962881177354035,98305,368214892137690764012421120,65536,3,[],[(991, 512), (607, 512), (271, 256), (127, 64), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d49
    · exact d50
    · exact d59
    · exact d60
  have d62 : ∀ X, Inv P X 193 128 2 [547] [(127, 64), (103, 64), (31, 16), (19, 16), (11, 8), (17, 16)] 2244487513752207360 1129912916185258205 → False := by
    refine chunk_sound C [(306206400286204973555,385,610500603740600401920,256,2,[547],[(271, 256), (127, 64), (103, 64), (31, 16), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d61
  have d63 : ∀ X, Inv P X 97 64 1 [137, 547] [(31, 16), (13, 8), (19, 16), (11, 8), (17, 16)] 168606333665280 86378175688805 → False := by
    refine chunk_sound C [(1950205114088529351627036291380301844276477295,49153,3898468023210097104347452470694673163894128640,32768,3,[],[(8191, 4096), (9661, 8192), (7933, 4096), (823, 512), (541, 512), (11, 8)]), (1129912916185258205,193,2244487513752207360,128,2,[547],[(127, 64), (103, 64), (31, 16), (19, 16), (11, 8), (17, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d40
    · exact d62
  have d64 : ∀ X, Inv P X 25 16 1 [137, 547] [(13, 8), (19, 16), (11, 8), (17, 16)] 5268947927040 2786392764155 → False := by
    refine chunk_sound C [(7526046855982655,97,14816281570836480,64,1,[137, 547],[(73, 64), (13, 8), (11, 8), (17, 16)]), (6176816965330756745,3073,12344681325637140480,2048,2,[],[(1663, 1024), (31, 16), (43, 32), (19, 16), (17, 16)]), (8027597553530555,97,15764692197703680,64,1,[137, 547],[(67, 64), (43, 32), (13, 8), (19, 16)]), (795629376269582855,1537,1588946088461598720,1024,2,[],[(151, 128), (61, 32), (13, 8), (11, 8), (17, 16)]), (1427917622311635455,385,2843377210931281920,256,2,[547],[(271, 256), (61, 32), (13, 8), (19, 16), (11, 8)]), (873888003443640185,385,1742715064764334080,256,2,[547],[(151, 128), (67, 64), (31, 16), (13, 8), (11, 8)]), (728376969863617369295,6145,1455809131996816343040,4096,2,[],[(991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)]), (734991896936041745,1537,1467549528222597120,1024,2,[],[(127, 64), (67, 64), (31, 16), (13, 8), (19, 16), (11, 8)]), (86378175688805,97,168606333665280,64,1,[137, 547],[(31, 16), (13, 8), (19, 16), (11, 8), (17, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d1
    · exact d2
    · exact d3
    · exact d5
    · exact d15
    · exact d20
    · exact d25
    · exact d39
    · exact d63
  have d65 : ∀ X, Inv P X 385 256 2 [547] [(67, 64), (73, 64), (61, 32), (43, 32), (7, 4)] 6282238849180458024960 3153975770464206226385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d66 : ∀ X, Inv P X 98305 65536 3 [] [(69247, 65536), (1783, 1024), (127, 64), (73, 64), (61, 32), (43, 32)] 48242943140040572834213949386910597120 24132982404510513672169742862338415305 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d67 : ∀ X, Inv P X 24577 16384 2 [] [(1783, 1024), (541, 512), (127, 64), (73, 64), (61, 32), (43, 32)] 696669118819901987555076672061440 348505818367734539722583546757815 → False := by
    refine chunk_sound C [(24132982404510513672169742862338415305,98305,48242943140040572834213949386910597120,65536,3,[],[(69247, 65536), (1783, 1024), (127, 64), (73, 64), (61, 32), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d66
  have d68 : ∀ X, Inv P X 49153 32768 3 [] [(15607, 8192), (541, 512), (223, 128), (127, 64), (73, 64), (43, 32)] 11897583999982113785243728045733314560 5951622674971659847330148692765129385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d69 : ∀ X, Inv P X 12289 8192 2 [] [(1951, 1024), (541, 512), (223, 128), (127, 64), (73, 64), (43, 32)] 762274730906081098490756538040320 381343158516797581042490465353055 → False := by
    refine chunk_sound C [(5951622674971659847330148692765129385,49153,11897583999982113785243728045733314560,32768,3,[],[(15607, 8192), (541, 512), (223, 128), (127, 64), (73, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d68
  have d70 : ∀ X, Inv P X 196609 131072 3 [] [(18541, 16384), (8191, 4096), (5503, 4096), (4327, 4096), (223, 128), (61, 32)] 1413005680207006475311050260842951172035706880 706830331687751034716761958377566181266547355 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d71 : ∀ X, Inv P X 3073 2048 2 [] [(541, 512), (223, 128), (127, 64), (73, 64), (61, 32), (43, 32)] 390509595751066136521903964160 195460358030137150713731658305 → False := by
    refine chunk_sound C [(706830331687751034716761958377566181266547355,196609,1413005680207006475311050260842951172035706880,131072,3,[],[(18541, 16384), (8191, 4096), (5503, 4096), (4327, 4096), (223, 128), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d70
  have d72 : ∀ X, Inv P X 98305 65536 3 [] [(74167, 65536), (15583, 8192), (8191, 4096), (5503, 4096), (271, 256), (223, 128)] 18323824429832759118839539231893508876759203840 9166184781177388334029873127321848370267262155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d73 : ∀ X, Inv P X 98305 65536 3 [] [(15583, 8192), (8191, 4096), (5503, 4096), (271, 256), (223, 128), (127, 64), (73, 64)] 247058359802512662048855830437567534202880 123588452831817227797131785394068094573965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d74 : ∀ X, Inv P X 3073 2048 2 [] [(487, 256), (271, 256), (223, 128), (127, 64), (73, 64), (43, 32)] 351602735657786484543706890240 175950451683321242879089311635 → False := by
    refine chunk_sound C [(9166184781177388334029873127321848370267262155,98305,18323824429832759118839539231893508876759203840,65536,3,[],[(74167, 65536), (15583, 8192), (8191, 4096), (5503, 4096), (271, 256), (223, 128)]), (123588452831817227797131785394068094573965,98305,247058359802512662048855830437567534202880,65536,3,[],[(15583, 8192), (8191, 4096), (5503, 4096), (271, 256), (223, 128), (127, 64), (73, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d72
    · exact d73
  have d75 : ∀ X, Inv P X 25 16 1 [137, 547] [(19, 16), (7, 4), (11, 8), (17, 16)] 376353423360 214337904935 → False := by
    refine chunk_sound C [(3153975770464206226385,385,6282238849180458024960,256,2,[547],[(67, 64), (73, 64), (61, 32), (43, 32), (7, 4)]), (348505818367734539722583546757815,24577,696669118819901987555076672061440,16384,2,[],[(1783, 1024), (541, 512), (127, 64), (73, 64), (61, 32), (43, 32)]), (381343158516797581042490465353055,12289,762274730906081098490756538040320,8192,2,[],[(1951, 1024), (541, 512), (223, 128), (127, 64), (73, 64), (43, 32)]), (195460358030137150713731658305,3073,390509595751066136521903964160,2048,2,[],[(541, 512), (223, 128), (127, 64), (73, 64), (61, 32), (43, 32)]), (175950451683321242879089311635,3073,351602735657786484543706890240,2048,2,[],[(487, 256), (271, 256), (223, 128), (127, 64), (73, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d65
    · exact d67
    · exact d69
    · exact d71
    · exact d74
  have d76 : ∀ X, Inv P X 385 256 2 [547] [(157, 128), (67, 64), (61, 32), (43, 32), (13, 8)] 19767158370394271907840 9909466265006686563185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d77 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (15493, 8192), (8191, 4096), (2143, 2048), (79, 64), (43, 32), (13, 8)] 299471325358194313343623999384436793755566080 149804428481484840170007519132948718462433255 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d78 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (2143, 2048), (127, 64), (79, 64), (61, 32), (43, 32), (13, 8)] 281262510645353813067819909120 140706263073889306845433336955 → False := by
    refine chunk_sound C [(149804428481484840170007519132948718462433255,786433,299471325358194313343623999384436793755566080,524288,3,[],[(524287, 262144), (131071, 65536), (15493, 8192), (8191, 4096), (2143, 2048), (79, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d77
  have d79 : ∀ X, Inv P X 98305 65536 3 [] [(34303, 32768), (8191, 4096), (2053, 2048), (127, 64), (61, 32), (43, 32)] 9243411149848907712660833493319680 4623941284360756838428325339377415 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d80 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (68071, 65536), (1951, 1024), (79, 64), (43, 32), (13, 8)] 598869537599846098778716840565898871497031680 299572896334130646096880712940768470414158685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d81 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (524287, 262144), (249727, 131072), (131071, 65536), (68071, 65536), (79, 64), (43, 32), (13, 8)] 313638501767151598291252987372955591520992839352797102080 156891112129423579114327911900343338605464398701680419005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d82 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (249727, 131072), (131071, 65536), (68071, 65536), (8191, 4096), (79, 64), (43, 32), (13, 8)] 299145500556204597930706136473106526523960024104960 149641433595998251808940186676430318943603633470915 → False := by
    refine chunk_sound C [(156891112129423579114327911900343338605464398701680419005,1572865,313638501767151598291252987372955591520992839352797102080,1048576,3,[],[(1048447, 524288), (524287, 262144), (249727, 131072), (131071, 65536), (68071, 65536), (79, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d81
  have d83 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (80263, 65536), (8191, 4096), (1951, 1024), (67, 64), (43, 32), (13, 8)] 2694000096483071256511892740206420295680 1347629560215431659853606507987659014755 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d84 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (71551, 65536), (8191, 4096), (1951, 1024), (127, 64), (67, 64), (79, 64)] 2401588444427847036603445496701507338240 1201353583381811677786594062681746136635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d85 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (1951, 1024), (127, 64), (67, 64), (79, 64), (43, 32), (13, 8)] 256074823124874367121447976960 128099822331851627464041269435 → False := by
    refine chunk_sound C [(299572896334130646096880712940768470414158685,393217,598869537599846098778716840565898871497031680,262144,3,[],[(262111, 131072), (131071, 65536), (68071, 65536), (1951, 1024), (79, 64), (43, 32), (13, 8)]), (149641433595998251808940186676430318943603633470915,786433,299145500556204597930706136473106526523960024104960,524288,3,[],[(524287, 262144), (249727, 131072), (131071, 65536), (68071, 65536), (8191, 4096), (79, 64), (43, 32), (13, 8)]), (1347629560215431659853606507987659014755,196609,2694000096483071256511892740206420295680,131072,3,[],[(131071, 65536), (80263, 65536), (8191, 4096), (1951, 1024), (67, 64), (43, 32), (13, 8)]), (1201353583381811677786594062681746136635,196609,2401588444427847036603445496701507338240,131072,3,[],[(131071, 65536), (71551, 65536), (8191, 4096), (1951, 1024), (127, 64), (67, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d80
    · exact d82
    · exact d83
    · exact d84
  have d86 : ∀ X, Inv P X 12289 8192 2 [] [(1663, 1024), (127, 64), (67, 64), (79, 64), (61, 32), (43, 32)] 26647130352069726343004160 13330504360736797508479205 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d87 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (5503, 4096), (3301, 2048), (67, 64), (79, 64), (61, 32)] 2384199333521863074761043439779840 1192713939972570245561341705750055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d88 : ∀ X, Inv P X 24577 16384 2 [] [(16381, 8192), (10111, 8192), (3301, 2048), (67, 64), (61, 32), (43, 32)] 71757635466480411869025527367613808640 35898086776219043548932466362058237835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d89 : ∀ X, Inv P X 6145 4096 2 [] [(5503, 4096), (127, 64), (67, 64), (79, 64), (61, 32), (13, 8)] 88140508087615248673013760 44111705049389414725893605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d90 : ∀ X, Inv P X 3073 2048 2 [] [(127, 64), (67, 64), (79, 64), (61, 32), (43, 32), (13, 8)] 16013900451964979773440 8015937679336619067035 → False := by
    refine chunk_sound C [(1192713939972570245561341705750055,24577,2384199333521863074761043439779840,16384,2,[],[(8191, 4096), (5503, 4096), (3301, 2048), (67, 64), (79, 64), (61, 32)]), (35898086776219043548932466362058237835,24577,71757635466480411869025527367613808640,16384,2,[],[(16381, 8192), (10111, 8192), (3301, 2048), (67, 64), (61, 32), (43, 32)]), (44111705049389414725893605,6145,88140508087615248673013760,4096,2,[],[(5503, 4096), (127, 64), (67, 64), (79, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d87
    · exact d88
    · exact d89
  have d91 : ∀ X, Inv P X 1537 1024 2 [] [(127, 64), (67, 64), (79, 64), (61, 32), (43, 32), (13, 8)] 16013900451964979773440 8015937679336619067035 → False := by
    refine chunk_sound C [(140706263073889306845433336955,12289,281262510645353813067819909120,8192,2,[],[(8191, 4096), (2143, 2048), (127, 64), (79, 64), (61, 32), (43, 32), (13, 8)]), (4623941284360756838428325339377415,98305,9243411149848907712660833493319680,65536,3,[],[(34303, 32768), (8191, 4096), (2053, 2048), (127, 64), (61, 32), (43, 32)]), (128099822331851627464041269435,49153,256074823124874367121447976960,32768,3,[],[(8191, 4096), (1951, 1024), (127, 64), (67, 64), (79, 64), (43, 32), (13, 8)]), (13330504360736797508479205,12289,26647130352069726343004160,8192,2,[],[(1663, 1024), (127, 64), (67, 64), (79, 64), (61, 32), (43, 32)]), (8015937679336619067035,3073,16013900451964979773440,2048,2,[],[(127, 64), (67, 64), (79, 64), (61, 32), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d78
    · exact d79
    · exact d85
    · exact d86
    · exact d90
  have d92 : ∀ X, Inv P X 1537 1024 2 [] [(271, 256), (313, 256), (103, 64), (61, 32), (43, 32)] 2582065294974381373689692160 1292189815979943342655988795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d93 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (5023, 4096), (4327, 4096), (823, 512), (61, 32), (43, 32)] 22474380409760203784779300575755723587854791312670720 11242371601905878690417498124791880388013470093420295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d94 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (8191, 4096), (5023, 4096), (4327, 4096), (823, 512), (61, 32), (43, 32)] 85743424222317954861964734829980022234215874560 42891643623906965714592283898012217678821072345 → False := by
    refine chunk_sound C [(11242371601905878690417498124791880388013470093420295,393217,22474380409760203784779300575755723587854791312670720,262144,3,[],[(262111, 131072), (131071, 65536), (5023, 4096), (4327, 4096), (823, 512), (61, 32), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d93
  have d95 : ∀ X, Inv P X 3073 2048 2 [] [(823, 512), (487, 256), (271, 256), (157, 128), (43, 32)] 3306622420040568289608628961280 1654667637171173391948443977715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d96 : ∀ X, Inv P X 193 128 2 [547] [(103, 64), (157, 128), (61, 32), (43, 32), (17, 16)] 30232124566485357035520 15233955601428189791165 → False := by
    refine chunk_sound C [(1292189815979943342655988795,1537,2582065294974381373689692160,1024,2,[],[(271, 256), (313, 256), (103, 64), (61, 32), (43, 32)]), (42891643623906965714592283898012217678821072345,196609,85743424222317954861964734829980022234215874560,131072,3,[],[(131071, 65536), (8191, 4096), (5023, 4096), (4327, 4096), (823, 512), (61, 32), (43, 32)]), (1654667637171173391948443977715,3073,3306622420040568289608628961280,2048,2,[],[(823, 512), (487, 256), (271, 256), (157, 128), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d92
    · exact d94
    · exact d95
  have d97 : ∀ X, Inv P X 6291457 4194304 3 [] [(4431871, 4194304), (524287, 262144), (699007, 524288), (131071, 65536), (2503, 2048), (61, 32), (13, 8)] 918177530791443492532705623473875160615473352005134581760 459298749163368550118969910870758606118414510074121151985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d98 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (2503, 2048), (541, 512), (127, 64), (61, 32), (43, 32), (13, 8)] 296385740804010164252517874837306478438645760 148260898267702565377802394435687475113019505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d99 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (2503, 2048), (541, 512), (127, 64), (61, 32), (43, 32), (13, 8)] 565310937507648781304393529581654507520 282785760981490224586538278530056009615 → False := by
    refine chunk_sound C [(459298749163368550118969910870758606118414510074121151985,6291457,918177530791443492532705623473875160615473352005134581760,4194304,3,[],[(4431871, 4194304), (524287, 262144), (699007, 524288), (131071, 65536), (2503, 2048), (61, 32), (13, 8)]), (148260898267702565377802394435687475113019505,786433,296385740804010164252517874837306478438645760,524288,3,[],[(524287, 262144), (131071, 65536), (2503, 2048), (541, 512), (127, 64), (61, 32), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d97
    · exact d98
  have d100 : ∀ X, Inv P X 98305 65536 3 [] [(31231, 16384), (8191, 4096), (4327, 4096), (313, 256), (127, 64), (43, 32), (13, 8)] 1907304919993857373221857213518127069921280 954112941833697321282567312936702037704785 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d101 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (4327, 4096), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)] 61068933145295125935638358527091671040 30550188653379569059030044280897250735 → False := by
    refine chunk_sound C [(954112941833697321282567312936702037704785,98305,1907304919993857373221857213518127069921280,65536,3,[],[(31231, 16384), (8191, 4096), (4327, 4096), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d100
  have d102 : ∀ X, Inv P X 98305 65536 3 [] [(40063, 32768), (16381, 8192), (5503, 4096), (541, 512), (127, 64), (61, 32), (13, 8)] 50972124475489664053648475708043079438628290560 25498250970232446875103429073933312450639092245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d103 : ∀ X, Inv P X 24577 16384 2 [] [(16381, 8192), (5503, 4096), (541, 512), (313, 256), (127, 64), (61, 32), (13, 8)] 1272267483912980832009995899262257374167040 636453859427213310912897912635931219595115 → False := by
    refine chunk_sound C [(25498250970232446875103429073933312450639092245,98305,50972124475489664053648475708043079438628290560,65536,3,[],[(40063, 32768), (16381, 8192), (5503, 4096), (541, 512), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d102
  have d104 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (40063, 32768), (15493, 8192), (8191, 4096), (5503, 4096), (541, 512), (13, 8)] 6318868119191850875261632446955415769853447309885440 3160909886544123608349490097518613512545087669206435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d105 : ∀ X, Inv P X 3073 2048 2 [] [(541, 512), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)] 1722436172155218097895154647040 861965880451786089746262350855 → False := by
    refine chunk_sound C [(30550188653379569059030044280897250735,24577,61068933145295125935638358527091671040,16384,2,[],[(8191, 4096), (4327, 4096), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)]), (636453859427213310912897912635931219595115,24577,1272267483912980832009995899262257374167040,16384,2,[],[(16381, 8192), (5503, 4096), (541, 512), (313, 256), (127, 64), (61, 32), (13, 8)]), (3160909886544123608349490097518613512545087669206435,196609,6318868119191850875261632446955415769853447309885440,131072,3,[],[(131071, 65536), (40063, 32768), (15493, 8192), (8191, 4096), (5503, 4096), (541, 512), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d101
    · exact d103
    · exact d104
  have d106 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (15583, 8192), (8191, 4096), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 25950305937259734828553424506890417560616960 12981246024851402614546785732049217372582555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d107 : ∀ X, Inv P X 49153 32768 3 [] [(15583, 8192), (8191, 4096), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 197985122201993826511790653281329479680 99039803044543816821011403987527503205 → False := by
    refine chunk_sound C [(12981246024851402614546785732049217372582555,196609,25950305937259734828553424506890417560616960,131072,3,[],[(131071, 65536), (15583, 8192), (8191, 4096), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d106
  have d108 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (487, 256), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 12704384124871267101629277032939520 6355631331870873183662414425176635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d109 : ∀ X, Inv P X 385 256 2 [547] [(271, 256), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)] 3177926516891546306079621120 1593282588635464121527287155 → False := by
    refine chunk_sound C [(282785760981490224586538278530056009615,393217,565310937507648781304393529581654507520,262144,3,[],[(131071, 65536), (2503, 2048), (541, 512), (127, 64), (61, 32), (43, 32), (13, 8)]), (861965880451786089746262350855,3073,1722436172155218097895154647040,2048,2,[],[(541, 512), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)]), (99039803044543816821011403987527503205,49153,197985122201993826511790653281329479680,32768,3,[],[(15583, 8192), (8191, 4096), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (6355631331870873183662414425176635,24577,12704384124871267101629277032939520,16384,2,[],[(8191, 4096), (487, 256), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d99
    · exact d105
    · exact d107
    · exact d108
  have d110 : ∀ X, Inv P X 6145 4096 2 [] [(5503, 4096), (541, 512), (127, 64), (103, 64), (79, 64), (61, 32)] 19873216639530785348801758494720 9942207499501361831118398421395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d111 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (8191, 4096), (6793, 4096), (541, 512), (127, 64), (103, 64), (61, 32)] 26339962605919967831272113032214431662080 13176147972284328159034186322702998783445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d112 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (6793, 4096), (541, 512), (127, 64), (103, 64), (61, 32)] 200957966658935301447083381898608640 100526798241291576008683738757642795 → False := by
    refine chunk_sound C [(13176147972284328159034186322702998783445,196609,26339962605919967831272113032214431662080,131072,3,[],[(131071, 65536), (8191, 4096), (6793, 4096), (541, 512), (127, 64), (103, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d111
  have d113 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (52321, 32768), (8191, 4096), (10111, 8192), (541, 512), (61, 32), (43, 32)] 53663865232286070320782725519698154619448076533760 26844253788375175211042308965641214472188738523715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d114 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (69247, 65536), (26161, 16384), (10111, 8192), (61, 32), (43, 32)] 18616230723111433005114512619591594529639107647326126080 9312397606211246151697222676451465717941188329801431555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d115 : ∀ X, Inv P X 49153 32768 3 [] [(26161, 16384), (8191, 4096), (10111, 8192), (541, 512), (61, 32), (43, 32)] 7825060202762515879380235069367663984640 3914431406159285560098287259463687110365 → False := by
    refine chunk_sound C [(26844253788375175211042308965641214472188738523715,393217,53663865232286070320782725519698154619448076533760,262144,3,[],[(131071, 65536), (52321, 32768), (8191, 4096), (10111, 8192), (541, 512), (61, 32), (43, 32)]), (9312397606211246151697222676451465717941188329801431555,393217,18616230723111433005114512619591594529639107647326126080,262144,3,[],[(262111, 131072), (131071, 65536), (69247, 65536), (26161, 16384), (10111, 8192), (61, 32), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d113
    · exact d114
  have d116 : ∀ X, Inv P X 98305 65536 3 [] [(69247, 65536), (31231, 16384), (8191, 4096), (10111, 8192), (127, 64), (103, 64), (43, 32)] 646880078852438964390557024875243504580689920 323594550932578553781679529151916788720705005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d117 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (10111, 8192), (541, 512), (127, 64), (103, 64), (61, 32), (43, 32)] 299100229445857192851472940500254720 149628508319991038572619061177465965 → False := by
    refine chunk_sound C [(3914431406159285560098287259463687110365,49153,7825060202762515879380235069367663984640,32768,3,[],[(26161, 16384), (8191, 4096), (10111, 8192), (541, 512), (61, 32), (43, 32)]), (323594550932578553781679529151916788720705005,98305,646880078852438964390557024875243504580689920,65536,3,[],[(69247, 65536), (31231, 16384), (8191, 4096), (10111, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d115
    · exact d116
  have d118 : ∀ X, Inv P X 98305 65536 3 [] [(69247, 65536), (13183, 8192), (16381, 8192), (127, 64), (79, 64), (61, 32), (43, 32)] 442385655061405486748640162027562864151101440 221297170719954117643071890408309230701059015 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d119 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (69247, 65536), (13183, 8192), (15493, 8192), (8191, 4096), (79, 64), (43, 32)] 28752625642245380186811345364119479347029597970791137280 14382907062868472207968000952749784315738396862432885215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d120 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (541, 512), (127, 64), (103, 64), (79, 64), (61, 32), (43, 32)] 29578741044883029356356105666560 14798586521609241279064292471315 → False := by
    refine chunk_sound C [(221297170719954117643071890408309230701059015,98305,442385655061405486748640162027562864151101440,65536,3,[],[(69247, 65536), (13183, 8192), (16381, 8192), (127, 64), (79, 64), (61, 32), (43, 32)]), (14382907062868472207968000952749784315738396862432885215,786433,28752625642245380186811345364119479347029597970791137280,524288,3,[],[(524287, 262144), (131071, 65536), (69247, 65536), (13183, 8192), (15493, 8192), (8191, 4096), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d118
    · exact d119
  have d121 : ∀ X, Inv P X 3145729 2097152 3 [] [(524287, 262144), (131071, 65536), (34687, 32768), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 19590541981364805901247479289382605506561966080 9799752695043419360722688600351839074275004935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d122 : ∀ X, Inv P X 1572865 1048576 3 [] [(524287, 262144), (249727, 131072), (131071, 65536), (34687, 32768), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 4711499116666764405840021708657120861643002772816345343648071680 2356828281848009292206883933910804839542800742351093290465995605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d123 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (34687, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (79, 64)] 17975137027937539699975665778968993642576466444940885360640 8991692805547963613668687113854348393105424028447406667905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d124 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (34687, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (79, 64)] 34284853034854010963393527563035952839997227563745280 17150325690982159797341317091315154472846788168402815 → False := by
    refine chunk_sound C [(8991692805547963613668687113854348393105424028447406667905,786433,17975137027937539699975665778968993642576466444940885360640,524288,3,[],[(524287, 262144), (131071, 65536), (34687, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d123
  have d125 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (823, 512), (271, 256), (127, 64), (79, 64)] 483132050343883290566708762031748546560 241701635046142420745566238943015926585 → False := by
    refine chunk_sound C [(2356828281848009292206883933910804839542800742351093290465995605,1572865,4711499116666764405840021708657120861643002772816345343648071680,1048576,3,[],[(524287, 262144), (249727, 131072), (131071, 65536), (34687, 32768), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)]), (17150325690982159797341317091315154472846788168402815,393217,34284853034854010963393527563035952839997227563745280,262144,3,[],[(131071, 65536), (34687, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d122
    · exact d124
  have d126 : ∀ X, Inv P X 3073 2048 2 [] [(1951, 1024), (823, 512), (271, 256), (127, 64), (79, 64), (43, 32)] 10715130880131461799238088785920 5362201743880535051946920617145 → False := by
    refine chunk_sound C [(241701635046142420745566238943015926585,12289,483132050343883290566708762031748546560,8192,2,[],[(8191, 4096), (5503, 4096), (1951, 1024), (823, 512), (271, 256), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d125
  have d127 : ∀ X, Inv P X 385 256 2 [547] [(271, 256), (127, 64), (103, 64), (79, 64), (61, 32), (43, 32)] 6661782588017431585751040 3339535349900344000270865 → False := by
    refine chunk_sound C [(9942207499501361831118398421395,6145,19873216639530785348801758494720,4096,2,[],[(5503, 4096), (541, 512), (127, 64), (103, 64), (79, 64), (61, 32)]), (100526798241291576008683738757642795,49153,200957966658935301447083381898608640,32768,3,[],[(8191, 4096), (6793, 4096), (541, 512), (127, 64), (103, 64), (61, 32)]), (149628508319991038572619061177465965,12289,299100229445857192851472940500254720,8192,2,[],[(8191, 4096), (10111, 8192), (541, 512), (127, 64), (103, 64), (61, 32), (43, 32)]), (14798586521609241279064292471315,12289,29578741044883029356356105666560,8192,2,[],[(8191, 4096), (541, 512), (127, 64), (103, 64), (79, 64), (61, 32), (43, 32)]), (9799752695043419360722688600351839074275004935,3145729,19590541981364805901247479289382605506561966080,2097152,3,[],[(524287, 262144), (131071, 65536), (34687, 32768), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)]), (5362201743880535051946920617145,3073,10715130880131461799238088785920,2048,2,[],[(1951, 1024), (823, 512), (271, 256), (127, 64), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d110
    · exact d112
    · exact d117
    · exact d120
    · exact d121
    · exact d126
  have d128 : ∀ X, Inv P X 402653185 268435456 4 [] [(4194271, 2097152), (2096893, 1048576), (1048573, 524288), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)] 250792631230224145121358095423521900361243958234364461350756084499873792 125453653198843685101756136240746343280849235304718012063191386003984235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d129 : ∀ X, Inv P X 1572865 1048576 3 [] [(1397761, 1048576), (1048573, 524288), (131071, 65536), (8191, 4096), (823, 512), (487, 256), (67, 64), (5, 4)] 38016141685886179913421731817997597867420364768274636865536 19016780437161308985821050741691058390390506780668708944935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d130 : ∀ X, Inv P X 1572865 1048576 3 [] [(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (823, 512), (487, 256), (67, 64), (5, 4)] 38011573544913371452913373668540270394746719450003534774272 19014495317922989550805831531971322069354976394272755341965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d131 : ∀ X, Inv P X 1572865 1048576 3 [] [(1310719, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64)] 35644501479356896403509765707487471552240238407903944376320 17830416135957937688233302188109354382775657143477884709235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d132 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)] 25937954448455053582810992991037581514634166272 12974941331736374664519932516884293259858833395 → False := by
    refine chunk_sound C [(125453653198843685101756136240746343280849235304718012063191386003984235,402653185,250792631230224145121358095423521900361243958234364461350756084499873792,268435456,4,[],[(4194271, 2097152), (2096893, 1048576), (1048573, 524288), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)]), (19016780437161308985821050741691058390390506780668708944935,1572865,38016141685886179913421731817997597867420364768274636865536,1048576,3,[],[(1397761, 1048576), (1048573, 524288), (131071, 65536), (8191, 4096), (823, 512), (487, 256), (67, 64), (5, 4)]), (19014495317922989550805831531971322069354976394272755341965,1572865,38011573544913371452913373668540270394746719450003534774272,1048576,3,[],[(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (823, 512), (487, 256), (67, 64), (5, 4)]), (17830416135957937688233302188109354382775657143477884709235,1572865,35644501479356896403509765707487471552240238407903944376320,1048576,3,[],[(1310719, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d128
    · exact d129
    · exact d130
    · exact d131
  have d133 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)] 49472721955213648954030977232051051167744 24747783812561392261337650021618489987085 → False := by
    refine chunk_sound C [(12974941331736374664519932516884293259858833395,786433,25937954448455053582810992991037581514634166272,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d132
  have d134 : ∀ X, Inv P X 196609 131072 3 [] [(8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)] 377446914331158820755241220337303552 188812047001711990152952598375067635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d135 : ∀ X, Inv P X 6145 4096 2 [] [(5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)] 46075062784565285736723781779456 23051159443500426096075277545485 → False := by
    refine chunk_sound C [(24747783812561392261337650021618489987085,196609,49472721955213648954030977232051051167744,131072,3,[],[(131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)]), (188812047001711990152952598375067635,196609,377446914331158820755241220337303552,131072,3,[],[(8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d133
    · exact d134
  have d136 : ∀ X, Inv P X 98305 65536 3 [] [(38953, 32768), (8191, 4096), (823, 512), (127, 64), (67, 64), (43, 32)] 506795596156831613589042313452379839072829440 253517257918551276505921893199287208409271155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d137 : ∀ X, Inv P X 98305 65536 3 [] [(34303, 32768), (19477, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32)] 446298611967036804244968617360744416479805440 223253728811133017687537255215648322595518405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d138 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (43, 32), (5, 4)] 68576837632841355515123768229888 34310748137690712366518734940045 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d139 : ∀ X, Inv P X 6145 4096 2 [] [(823, 512), (487, 256), (127, 64), (67, 64), (43, 32), (5, 4)] 8371196000102704530654756864 4188835079683886261325690995 → False := by
    refine chunk_sound C [(253517257918551276505921893199287208409271155,98305,506795596156831613589042313452379839072829440,65536,3,[],[(38953, 32768), (8191, 4096), (823, 512), (127, 64), (67, 64), (43, 32)]), (223253728811133017687537255215648322595518405,98305,446298611967036804244968617360744416479805440,65536,3,[],[(34303, 32768), (19477, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32)]), (34310748137690712366518734940045,12289,68576837632841355515123768229888,8192,2,[],[(8191, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (43, 32), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d136
    · exact d137
    · exact d138
  have d140 : ∀ X, Inv P X 49153 32768 3 [] [(15583, 8192), (8191, 4096), (6871, 4096), (127, 64), (103, 64), (67, 64)] 7664975728781391405970986671231320719360 3834374569745659121994799596444469739105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d141 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (6871, 4096), (487, 256), (127, 64), (103, 64), (67, 64)] 491849058571701193914976044098519040 246061385467859790925675389619743935 → False := by
    refine chunk_sound C [(3834374569745659121994799596444469739105,49153,7664975728781391405970986671231320719360,32768,3,[],[(15583, 8192), (8191, 4096), (6871, 4096), (127, 64), (103, 64), (67, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d140
  have d142 : ∀ X, Inv P X 1572865 1048576 3 [] [(524287, 262144), (274423, 262144), (131071, 65536), (13183, 8192), (15583, 8192), (16381, 8192), (859, 512), (127, 64)] 155843411652832502085341294309310107634237645657466441678077296640 77957438851484460116815990759197853251580311557860386116224845245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d143 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (859, 512), (487, 256), (127, 64), (103, 64), (67, 64)] 71572913063402385610444709560320 35811582807140123843061474256985 → False := by
    refine chunk_sound C [(77957438851484460116815990759197853251580311557860386116224845245,1572865,155843411652832502085341294309310107634237645657466441678077296640,1048576,3,[],[(524287, 262144), (274423, 262144), (131071, 65536), (13183, 8192), (15583, 8192), (16381, 8192), (859, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d142
  have d144 : ∀ X, Inv P X 6291457 4194304 3 [] [(4194271, 2097152), (524287, 262144), (524221, 262144), (40903, 32768), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 2257490014308898762591405970052761443651643073475401976239650496986480640 1129261265378217742644698552311822104586447789218350990920107443118895235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d145 : ∀ X, Inv P X 3145729 2097152 3 [] [(1605151, 1048576), (1048573, 524288), (262111, 131072), (131071, 65536), (40903, 32768), (127, 64), (67, 64), (43, 32)] 1728101522873551293824411119325620764831409841447643464536949707065262080 864446447651298768219656878455976646282207738642857713924008564456557955 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d146 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (40903, 32768), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 1958321924606793722998832561755710977832457160538193920 979612775443229224544960862905514805695362142461487455 → False := by
    refine chunk_sound C [(1129261265378217742644698552311822104586447789218350990920107443118895235,6291457,2257490014308898762591405970052761443651643073475401976239650496986480640,4194304,3,[],[(4194271, 2097152), (524287, 262144), (524221, 262144), (40903, 32768), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]), (864446447651298768219656878455976646282207738642857713924008564456557955,3145729,1728101522873551293824411119325620764831409841447643464536949707065262080,2097152,3,[],[(1605151, 1048576), (1048573, 524288), (262111, 131072), (131071, 65536), (40903, 32768), (127, 64), (67, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d144
    · exact d145
  have d147 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (40903, 32768), (8191, 4096), (487, 256), (127, 64), (67, 64), (43, 32)] 826293386020359178584823564534273455693476644143299580395520 413336159928753008337972190481102624649317649840993361727105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d148 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (40903, 32768), (8191, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 7471317317050702459249605366239283122605821788160 3737396658069402751296057254008854285761994507905 → False := by
    refine chunk_sound C [(979612775443229224544960862905514805695362142461487455,393217,1958321924606793722998832561755710977832457160538193920,262144,3,[],[(262111, 131072), (131071, 65536), (40903, 32768), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]), (413336159928753008337972190481102624649317649840993361727105,786433,826293386020359178584823564534273455693476644143299580395520,524288,3,[],[(524287, 262144), (210943, 131072), (131071, 65536), (40903, 32768), (8191, 4096), (487, 256), (127, 64), (67, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d146
    · exact d147
  have d149 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048573, 524288), (131071, 65536), (34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)] 3444650532898550469154510166830563966346741777215178848337920 1723113536031574277645189334692169769929829883006970482784155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d150 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)] 3285081008015219211190159365796371039475270011668398080 1643293825066613652692935384271929345815532044985871735 → False := by
    refine chunk_sound C [(1723113536031574277645189334692169769929829883006970482784155,3145729,3444650532898550469154510166830563966346741777215178848337920,2097152,3,[],[(1048573, 524288), (131071, 65536), (34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d149
  have d151 : ∀ X, Inv P X 196609 131072 3 [] [(34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)] 47804220346955396397827416742749789256417280 23913300492325084667654272831110831899848055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d152 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 1393546535300705352082189154114674360320 697119799793752286029043314902802434185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d153 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 1393546535300705352082189154114674360320 697119799793752286029043314902802434185 → False := by
    refine chunk_sound C [(3737396658069402751296057254008854285761994507905,196609,7471317317050702459249605366239283122605821788160,131072,3,[],[(131071, 65536), (40903, 32768), (8191, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]), (1643293825066613652692935384271929345815532044985871735,786433,3285081008015219211190159365796371039475270011668398080,524288,3,[],[(524287, 262144), (131071, 65536), (34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)]), (23913300492325084667654272831110831899848055,196609,47804220346955396397827416742749789256417280,131072,3,[],[(34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)]), (697119799793752286029043314902802434185,49153,1393546535300705352082189154114674360320,32768,3,[],[(8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d148
    · exact d150
    · exact d151
    · exact d152
  have d154 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (34303, 32768), (8191, 4096), (5503, 4096), (2557, 2048), (487, 256), (127, 64), (103, 64)] 6743632070847872896455771912563663448827504885760 3373415640365531991418940916866544640571337619055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d155 : ∀ X, Inv P X 6145 4096 2 [] [(5503, 4096), (2557, 2048), (487, 256), (127, 64), (103, 64), (67, 64)] 183083511616183302391517567055298560 91599733897329433786005924557213585 → False := by
    refine chunk_sound C [(3373415640365531991418940916866544640571337619055,196609,6743632070847872896455771912563663448827504885760,131072,3,[],[(131071, 65536), (34303, 32768), (8191, 4096), (5503, 4096), (2557, 2048), (487, 256), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d154
  have d156 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (2143, 2048), (1279, 1024), (487, 256), (127, 64), (103, 64), (43, 32)] 228394159044367947533087936442531840 114267590083052321328376793488413755 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d157 : ∀ X, Inv P X 1537 1024 2 [] [(1279, 1024), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 13003799611810026455386030080 6509744917273014007576620635 → False := by
    refine chunk_sound C [(697119799793752286029043314902802434185,24577,1393546535300705352082189154114674360320,16384,2,[],[(8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]), (91599733897329433786005924557213585,6145,183083511616183302391517567055298560,4096,2,[],[(5503, 4096), (2557, 2048), (487, 256), (127, 64), (103, 64), (67, 64)]), (114267590083052321328376793488413755,12289,228394159044367947533087936442531840,8192,2,[],[(8191, 4096), (2143, 2048), (1279, 1024), (487, 256), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d153
    · exact d155
    · exact d156
  have d158 : ∀ X, Inv P X 769 512 2 [] [(127, 64), (103, 64), (67, 64), (61, 32), (43, 32), (5, 4)] 20818070587554473705472 10451159252805971694995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d159 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (5503, 4096), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128)] 26048376304009414681848436504182537584640 13030223691794650474471373904945180509405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d160 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (16381, 8192), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128), (43, 32)] 635124838120606111729177431533422631756759040 317709129633419116070904394421080365757604585 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d161 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (52321, 32768), (8191, 4096), (3967, 2048), (2143, 2048), (157, 128), (43, 32)] 53069800303515375815386606787007769143956031406080 26547257433558557502208276743375883762493117095085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d162 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128), (43, 32)] 295789156795165046805146671786229760 147973065710260924797001514514172835 → False := by
    refine chunk_sound C [(317709129633419116070904394421080365757604585,393217,635124838120606111729177431533422631756759040,262144,3,[],[(131071, 65536), (16381, 8192), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128), (43, 32)]), (26547257433558557502208276743375883762493117095085,196609,53069800303515375815386606787007769143956031406080,131072,3,[],[(131071, 65536), (52321, 32768), (8191, 4096), (3967, 2048), (2143, 2048), (157, 128), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d160
    · exact d161
  have d163 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (8191, 4096), (7873, 4096), (5503, 4096), (2143, 2048), (103, 64), (157, 128)] 423442405197977045068128183811991330975907840 211819943702789167777297207269728063972553245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d164 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (5503, 4096), (2143, 2048), (127, 64), (103, 64), (157, 128), (31, 16)] 410288185232003129439396996348641280 205267401210881237498840265785604515 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d165 : ∀ X, Inv P X 3073 2048 2 [] [(2143, 2048), (127, 64), (103, 64), (157, 128), (31, 16), (43, 32)] 9099565222806778163452968960 4553900582942621912089643555 → False := by
    refine chunk_sound C [(13030223691794650474471373904945180509405,393217,26048376304009414681848436504182537584640,262144,3,[],[(131071, 65536), (5503, 4096), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128)]), (147973065710260924797001514514172835,12289,295789156795165046805146671786229760,8192,2,[],[(8191, 4096), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128), (43, 32)]), (211819943702789167777297207269728063972553245,196609,423442405197977045068128183811991330975907840,131072,3,[],[(131071, 65536), (8191, 4096), (7873, 4096), (5503, 4096), (2143, 2048), (103, 64), (157, 128)]), (205267401210881237498840265785604515,12289,410288185232003129439396996348641280,8192,2,[],[(8191, 4096), (5503, 4096), (2143, 2048), (127, 64), (103, 64), (157, 128), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d159
    · exact d162
    · exact d163
    · exact d164
  have d166 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (34303, 32768), (8191, 4096), (7933, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64)] 544367766720928933287027711937767899429279162821509120 272308901632059823773619950097544011742030678203271465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d167 : ∀ X, Inv P X 98305 65536 3 [] [(63463, 32768), (8191, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64), (67, 64)] 1920901791994753714713583614756061401906507939840 960906749459873169669406721874994489474492452095 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d168 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (7933, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64), (67, 64)] 30267581494938133661817465252049372902850560 15141212193874748588459523216283416943329065 → False := by
    refine chunk_sound C [(960906749459873169669406721874994489474492452095,98305,1920901791994753714713583614756061401906507939840,65536,3,[],[(63463, 32768), (8191, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64), (67, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d167
  have d169 : ∀ X, Inv P X 3073 2048 2 [] [(127, 64), (103, 64), (157, 128), (67, 64), (31, 16), (43, 32)] 4244200197204653994147840 2125011937910696179229885 → False := by
    refine chunk_sound C [(272308901632059823773619950097544011742030678203271465,786433,544367766720928933287027711937767899429279162821509120,524288,3,[],[(524287, 262144), (34303, 32768), (8191, 4096), (7933, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64)]), (15141212193874748588459523216283416943329065,49153,30267581494938133661817465252049372902850560,32768,3,[],[(8191, 4096), (7933, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64), (67, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d166
    · exact d168
  have d170 : ∀ X, Inv P X 49 32 1 [137, 547] [(31, 16), (43, 32), (13, 8), (5, 4), (17, 16)] 370933934063616 195487450243085 → False := by
    refine chunk_sound C [(9909466265006686563185,385,19767158370394271907840,256,2,[547],[(157, 128), (67, 64), (61, 32), (43, 32), (13, 8)]), (8015937679336619067035,1537,16013900451964979773440,1024,2,[],[(127, 64), (67, 64), (79, 64), (61, 32), (43, 32), (13, 8)]), (15233955601428189791165,193,30232124566485357035520,128,2,[547],[(103, 64), (157, 128), (61, 32), (43, 32), (17, 16)]), (1593282588635464121527287155,385,3177926516891546306079621120,256,2,[547],[(271, 256), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)]), (3339535349900344000270865,385,6661782588017431585751040,256,2,[547],[(271, 256), (127, 64), (103, 64), (79, 64), (61, 32), (43, 32)]), (23051159443500426096075277545485,6145,46075062784565285736723781779456,4096,2,[],[(5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)]), (4188835079683886261325690995,6145,8371196000102704530654756864,4096,2,[],[(823, 512), (487, 256), (127, 64), (67, 64), (43, 32), (5, 4)]), (246061385467859790925675389619743935,12289,491849058571701193914976044098519040,8192,2,[],[(8191, 4096), (6871, 4096), (487, 256), (127, 64), (103, 64), (67, 64)]), (35811582807140123843061474256985,12289,71572913063402385610444709560320,8192,2,[],[(8191, 4096), (859, 512), (487, 256), (127, 64), (103, 64), (67, 64)]), (6509744917273014007576620635,1537,13003799611810026455386030080,1024,2,[],[(1279, 1024), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]), (10451159252805971694995,769,20818070587554473705472,512,2,[],[(127, 64), (103, 64), (67, 64), (61, 32), (43, 32), (5, 4)]), (4553900582942621912089643555,3073,9099565222806778163452968960,2048,2,[],[(2143, 2048), (127, 64), (103, 64), (157, 128), (31, 16), (43, 32)]), (2125011937910696179229885,3073,4244200197204653994147840,2048,2,[],[(127, 64), (103, 64), (157, 128), (67, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d76
    · exact d91
    · exact d96
    · exact d109
    · exact d127
    · exact d135
    · exact d139
    · exact d141
    · exact d143
    · exact d157
    · exact d158
    · exact d165
    · exact d169
  have d171 : ∀ X, Inv P X 98305 65536 3 [] [(15583, 8192), (20023, 16384), (16381, 8192), (2143, 2048), (823, 512), (127, 64), (11, 8)] 169768574850079825720504352833960492477493074231075799040 84925177355544160958716962511950006500618160631320918185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d172 : ∀ X, Inv P X 13 8 1 [17, 23, 137, 547] [(5, 4), (7, 4), (11, 8), (17, 16)] 18817671168 11280942365 → False := by
    refine chunk_sound C [(2786392764155,25,5268947927040,16,1,[137, 547],[(13, 8), (19, 16), (11, 8), (17, 16)]), (214337904935,25,376353423360,16,1,[137, 547],[(19, 16), (7, 4), (11, 8), (17, 16)]), (195487450243085,49,370933934063616,32,1,[137, 547],[(31, 16), (43, 32), (13, 8), (5, 4), (17, 16)]), (84925177355544160958716962511950006500618160631320918185,98305,169768574850079825720504352833960492477493074231075799040,65536,3,[],[(15583, 8192), (20023, 16384), (16381, 8192), (2143, 2048), (823, 512), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d64
    · exact d75
    · exact d170
    · exact d171
  exact d172

set_option maxRecDepth 100000 in
theorem result : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  refine ⟨255, ?_⟩
  intro R hR ho hv hw he
  let b := ∑ x ∈ R, (x+1).factorization 2
  change Odd (b+14) at ho
  change (2^(b+14)+1)*(∏ x ∈ R, (x+1)) = 2^b*19635*(∏ x ∈ R, x) at he
  change b+14 ≤ 255
  by_contra! hbig
  let D : Finset ℕ := {5,7,11,17,23,137,547}
  let P := D ∪ R
  have dis : Disjoint D R := by
    refine Finset.disjoint_left.mpr (fun x hx h => (hR x h).2 ?_)
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p h
    rcases Finset.mem_union.mp h with hd | hr
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    · exact ⟨(hR p hr).1, fun e => (hR p hr).2 (e.symm ▸ (Finset.mem_insert_self 2 _))⟩
  have h3P : 3 ∉ P := fun h => (Finset.mem_union.mp h).elim (by decide) (fun hr => (hR 3 hr).2 (by decide))
  have hw0 : (∑ x ∈ R, (x+1).factorization 3) = 0 := Finset.sum_eq_zero (fun x hx => Nat.factorization_eq_zero_of_not_dvd (hw x hx))
  have E : (2^(b+14)+1)*(1+3^7)*(∏ p ∈ P, (p+1)) = 2^(b+14+1)*3^7*(∏ p ∈ P,p) := by
    simp only [P, Finset.prod_union dis]
    calc
      _ = ((2^(b+14)+1)*(∏ p ∈ R,(p+1)))*((1+3^7)*∏ p ∈ D,(p+1)) := by ring
      _ = _ := by
        rw [he]
        simp only [show (∏ p ∈ D,(p+1)) = 18817671168 from by dsimp [D]; decide +kernel,
          show (∏ p ∈ D,p) = 11280942365 from by dsimp [D]; decide +kernel, pow_add]
        ring
  have hled : ¬ 3^7 ∣ ∏ p ∈ P,(p+1) := by
    have hpos : (∏ p ∈ P,(p+1)) ≠ 0 := (Finset.prod_pos (fun x _ => Nat.succ_pos x)).ne'
    intro h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization hpos).mp h
    rw [Nat.factorization_prod_apply (fun x _ => Nat.succ_ne_zero x)] at hh
    change 7 ≤ ∑ x ∈ D ∪ R, (x+1).factorization 3 at hh
    rw [Finset.sum_union dis, hw0] at hh
    exact (by dsimp [D]; decide +kernel : ¬ 7 ≤ (∑ x ∈ D, (x+1).factorization 3) + 0) hh
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, _, S8⟩ := facts hp (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have h547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have C : Ctx P (b+14) := {
    hP := hp, hz := h3P, E := E
    s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz)
    s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz)
    s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz)
    hc547 := h547, hc5 := h547, led := hled, hm := by omega }
  apply root_false C x0
  apply inv_root C _ (by decide +kernel) _ (by decide) (by decide)
  · intro x hx
    exact Finset.mem_union_left _ (by simpa [x0, D, or_assoc] using hx)
  · intro p hpP hlt
    have hpr := (hp p hpP).1
    have hn2 := (hp p hpP).2
    interval_cases p <;> first | decide | exact absurd hpr (by decide) | exact h3P.elim hpP | exact False.elim (h3P hpP) | exact False.elim (hn2 rfl)
end OMA.OddBothSearch
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := OMA.OddBothSearch.result
