import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# A corollary of the three verified bounds for the exponent of two

Corollary integration by @minchaowu. The search certificates and the bounds
used below are @Saevarl's, adapted from @aroth01's finite-search method.
This file specializes their results to the
current step by splitting on divisibility by 19 and 47. The common proofs are
shared so that all three certificates can be replayed in a single submission.

Saevarl's three case proofs are upstream PRs 55491, 55864 and 56502.
aroth01's original search is upstream PR 46524 in lefttosolve2/open-math-agents.
See the upstream Apache-2.0 LICENSE and NOTICE.
This step omits the two additional residue exclusions in descendant PR
#104430. The search and list traversal use primitive recursion to reduce
the cost of replay. Each case keeps its intermediate results local.
-/


namespace OMA.Corollary1052.Residue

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

end OMA.Corollary1052.Residue

namespace OMA.Corollary1052.Core

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.Corollary1052.Residue (dvd17 dvd257)

variable {excluded : ℕ → Bool}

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
noncomputable def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun w pw acc =>
    cond (and (Nat.blt N (Nat.mul pw w)) (Nat.blt (Nat.mul pw w) (Nat.mul 2 N))) (Nat.sub (Nat.mul pw w) 1 :: acc) acc)
    (fun e _ prev w pw acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (prev (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (prev w pw acc))
      (prev w pw acc))
/-- The same for `w`, `3 * w`, `3 ^ 2 * w`, ... as long as the ledger allows the power of `3`. -/
noncomputable def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ) (fun _ _ acc => acc)
    (fun _ prev w pw acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 8)) 0)))
      (prev (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc)
/-- The open members that do not divide `y1`. -/
def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

/-- The primes known to divide no `p + 1`. -/
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 17)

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
structure Ctx (excluded : ℕ → Bool) (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc17 : ∀ p ∈ P, ¬ 17 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m
  excludes : ∀ p ∈ P, excluded p = false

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

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 17 := by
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
theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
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
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc17 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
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

-- Section 6. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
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

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) :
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

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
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
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc17 q hqP (e ▸ (hg q).1)⟩,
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
theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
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

/-- The open members of a list with their powers of two, for the root of the search. -/
def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

/-- The root: the state made from a list of simple primes that contains all those below `N`. -/
theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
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

end OMA.Corollary1052.Core

/- Saevarl’s certificate for the case where 19 divides n. -/

namespace OMA.Corollary1052.With19

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.Corollary1052.Residue (dvd17 dvd257)

open OMA.Corollary1052.Core

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := Nat.beq v 3

abbrev Ctx (P : Finset ℕ) (m : ℕ) := OMA.Corollary1052.Core.Ctx isBad P m

/-- A candidate that needs no attention: certainly not prime, known not to be a simple prime, or one of the listed
members. -/
def dead (fu : ℕ) (F : List ℕ) (v : ℕ) : Bool := or (comp fu v) (or (isBad v) (memB v F))

/-- The first member of the list that is not dead, with the members after it. -/
noncomputable def firstLive (fu : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ) :=
  List.rec (motive := fun _ => Option (ℕ × List ℕ)) none
    (fun v r prev => cond (dead fu F v) prev (some (v, r)))
/-- The search with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
noncomputable def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool)
    (fun _ _ _ _ _ _ _ _ => false) (fun _ prev N PN fu F OQ S Pi l =>
    or (upOkA Pi S) (or (lowOkA OQ S Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (prev (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (prev N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (prev N PN fu F OQ S Pi r))))
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl

theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl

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

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false :=
  C.excludes p hp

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

def x0 : List ℕ := [5,17,19,23,137,547]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d0 : ∀ X, Inv P X 4097 4096 2 [] [(991, 512), (751, 512), (13, 8), (11, 8), (19, 16)] 6037326106222091304960 3021450453082160334235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (63127, 32768), (8191, 4096), (991, 512), (47, 32), (11, 8)] 173469126454154624619132750795909617418240 86774477994748883976173234823807584057155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d2 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (607, 512), (991, 512), (47, 32), (13, 8), (11, 8)] 39987137607713024146145280 20003277365307532630779445 → False := by
    refine chunk_sound C [(86774477994748883976173234823807584057155,524289,173469126454154624619132750795909617418240,524288,3,[],[(524287, 262144), (131071, 65536), (63127, 32768), (8191, 4096), (991, 512), (47, 32), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d1
  have d3 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4567, 4096), (3967, 2048), (3571, 2048)] 2455332449806108853575110811975680 1228451406450990059626871162344765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d4 : ∀ X, Inv P X 2049 2048 2 [] [(1213, 1024), (47, 32), (31, 16), (13, 8), (11, 8)] 5973617191408663265280 2989175247736038345985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d5 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (19423, 16384), (8191, 4096), (1033, 1024), (31, 16), (13, 8)] 106115244608419930583598456561991680 53082424043849938469035917695237155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d6 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1033, 1024), (607, 512), (31, 16), (13, 8)] 41680141417717002991042560 20851044922666681339652035 → False := by
    refine chunk_sound C [(53082424043849938469035917695237155,131073,106115244608419930583598456561991680,131072,3,[],[(131071, 65536), (19423, 16384), (8191, 4096), (1033, 1024), (31, 16), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d5
  have d7 : ∀ X, Inv P X 262145 262144 3 [] [(19423, 16384), (8191, 4096), (7933, 4096), (1663, 1024), (47, 32), (11, 8)] 41017056980349504701143480682812538880 20518032650560801682342713229652023905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d8 : ∀ X, Inv P X 1025 1024 2 [] [(607, 512), (47, 32), (31, 16), (13, 8), (11, 8)] 4920607241687531520 2464282974225917845 → False := by
    refine chunk_sound C [(2989175247736038345985,2049,5973617191408663265280,2048,2,[],[(1213, 1024), (47, 32), (31, 16), (13, 8), (11, 8)]), (20851044922666681339652035,8193,41680141417717002991042560,8192,2,[],[(8191, 4096), (1033, 1024), (607, 512), (31, 16), (13, 8)]), (20518032650560801682342713229652023905,262145,41017056980349504701143480682812538880,262144,3,[],[(19423, 16384), (8191, 4096), (7933, 4096), (1663, 1024), (47, 32), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d4
    · exact d6
    · exact d7
  have d9 : ∀ X, Inv P X 513 512 2 [547] [(47, 32), (31, 16), (13, 8), (11, 8), (19, 16)] 8093104015933440 4059774257373835 → False := by
    refine chunk_sound C [(3021450453082160334235,4097,6037326106222091304960,4096,2,[],[(991, 512), (751, 512), (13, 8), (11, 8), (19, 16)]), (20003277365307532630779445,32769,39987137607713024146145280,32768,3,[],[(8191, 4096), (607, 512), (991, 512), (47, 32), (13, 8), (11, 8)]), (1228451406450990059626871162344765,8193,2455332449806108853575110811975680,8192,2,[],[(8191, 4096), (4567, 4096), (3967, 2048), (3571, 2048)]), (2464282974225917845,1025,4920607241687531520,1024,2,[],[(607, 512), (47, 32), (31, 16), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d0
    · exact d2
    · exact d3
    · exact d8
  have d10 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (227, 128), (13, 8), (11, 8)] 1163108536753890263040 582490277597523940645 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (487, 256), (191, 128), (13, 8), (11, 8), (19, 16)] 8023734848916100239851520 4014515295092739436934935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d12 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (67231, 65536), (15607, 8192), (607, 512), (13, 8)] 703493771802170560191077398439746201919957237760 351909489267162163132125704283564022636693369945 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d13 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (67231, 65536), (15607, 8192), (8191, 4096), (607, 512), (13, 8)] 2683943397487221341224657392411435576852480 1342597179313963027618549791056323552375495 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d14 : ∀ X, Inv P X 65537 65536 3 [] [(15607, 8192), (8191, 4096), (607, 512), (191, 128), (13, 8), (11, 8)] 304570190965218221866041338757120 152359502722958449287895578547495 → False := by
    refine chunk_sound C [(351909489267162163132125704283564022636693369945,262145,703493771802170560191077398439746201919957237760,262144,3,[],[(262111, 131072), (131071, 65536), (67231, 65536), (15607, 8192), (607, 512), (13, 8)]), (1342597179313963027618549791056323552375495,262145,2683943397487221341224657392411435576852480,262144,3,[],[(131071, 65536), (67231, 65536), (15607, 8192), (8191, 4096), (607, 512), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d12
    · exact d13
  have d15 : ∀ X, Inv P X 32769 32768 3 [] [(15607, 8192), (8191, 4096), (607, 512), (191, 128), (13, 8), (11, 8)] 304570190965218221866041338757120 152359502722958449287895578547495 → False := by
    refine chunk_sound C [(152359502722958449287895578547495,65537,304570190965218221866041338757120,65536,3,[],[(15607, 8192), (8191, 4096), (607, 512), (191, 128), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d14
  have d16 : ∀ X, Inv P X 65537 65536 3 [] [(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (13, 8), (11, 8)] 379034558515402277135186248335360 189612265098226562473172026791055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d17 : ∀ X, Inv P X 32769 32768 3 [] [(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (13, 8), (11, 8)] 379034558515402277135186248335360 189612265098226562473172026791055 → False := by
    refine chunk_sound C [(189612265098226562473172026791055,65537,379034558515402277135186248335360,65536,3,[],[(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d16
  have d18 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (607, 512), (191, 128), (13, 8), (11, 8)] 2382046283271967258705920 1191826918717228411753135 → False := by
    refine chunk_sound C [(152359502722958449287895578547495,32769,304570190965218221866041338757120,32768,3,[],[(15607, 8192), (8191, 4096), (607, 512), (191, 128), (13, 8), (11, 8)]), (189612265098226562473172026791055,32769,379034558515402277135186248335360,32768,3,[],[(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d15
    · exact d17
  have d19 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (262111, 131072), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)] 2285969700476827201939797997595268218880 1143508593216887766562538969536234007185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d20 : ∀ X, Inv P X 262145 262144 3 [] [(8191, 4096), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)] 16634649244808618044796436480 8321183437358747412646894705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d21 : ∀ X, Inv P X 1025 1024 2 [] [(607, 512), (191, 128), (61, 32), (13, 8), (11, 8)] 1220310595938507816960 610880019844812102385 → False := by
    refine chunk_sound C [(1191826918717228411753135,4097,2382046283271967258705920,4096,2,[],[(1951, 1024), (607, 512), (191, 128), (13, 8), (11, 8)]), (1143508593216887766562538969536234007185,524289,2285969700476827201939797997595268218880,524288,3,[],[(524287, 262144), (262111, 131072), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)]), (8321183437358747412646894705,262145,16634649244808618044796436480,262144,3,[],[(8191, 4096), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d18
    · exact d19
    · exact d20
  have d22 : ∀ X, Inv P X 4097 4096 2 [] [(1811, 1024), (61, 32), (13, 8), (11, 8)] 2879170312292416880640 1440884800424214550405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d23 : ∀ X, Inv P X 262145 262144 3 [] [(231871, 131072), (262111, 131072), (131071, 65536), (15607, 8192), (13, 8), (11, 8)] 11448787726711353369687449000375632851111279329280 5727051187219737346137345781241849775666073078105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d24 : ∀ X, Inv P X 65537 65536 3 [] [(15607, 8192), (8191, 4096), (3623, 2048), (13, 8), (11, 8)] 1437190588617123484430382567260160 718940202292253963163415457038855 → False := by
    refine chunk_sound C [(5727051187219737346137345781241849775666073078105,262145,11448787726711353369687449000375632851111279329280,262144,3,[],[(231871, 131072), (262111, 131072), (131071, 65536), (15607, 8192), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d23
  have d25 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (9661, 8192), (6143, 4096), (1951, 1024), (13, 8), (11, 8)] 116612221166022713579694096710400737280 58333001973988574591563112909285599915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d26 : ∀ X, Inv P X 8193 8192 2 [] [(4831, 4096), (6143, 4096), (1951, 1024), (13, 8), (11, 8)] 92080381126161166352536043520 46066544012550264639989017465 → False := by
    refine chunk_sound C [(58333001973988574591563112909285599915,262145,116612221166022713579694096710400737280,262144,3,[],[(131071, 65536), (9661, 8192), (6143, 4096), (1951, 1024), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d25
  have d27 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499423, 262144), (131071, 65536), (49141, 32768), (16381, 8192), (151, 128), (13, 8), (11, 8)] 1654195713204355775554171033878847197310023159098687897909329920 827477939321323287092817074418492096322890438520302333494499355 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d28 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (49141, 32768), (15607, 8192), (16381, 8192), (151, 128), (13, 8), (11, 8)] 6317533662748739231440792254678607396826884771676160 3160230759496417235973720946777331478064249711527355 → False := by
    refine chunk_sound C [(827477939321323287092817074418492096322890438520302333494499355,524289,1654195713204355775554171033878847197310023159098687897909329920,524288,3,[],[(524287, 262144), (499423, 262144), (131071, 65536), (49141, 32768), (16381, 8192), (151, 128), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d27
  have d29 : ∀ X, Inv P X 65537 65536 3 [] [(49141, 32768), (15607, 8192), (16381, 8192), (151, 128), (13, 8), (11, 8)] 48198956777563012935186708486012324499716833280 24110831225033891829418566630126660192294632005 → False := by
    refine chunk_sound C [(3160230759496417235973720946777331478064249711527355,262145,6317533662748739231440792254678607396826884771676160,262144,3,[],[(131071, 65536), (49141, 32768), (15607, 8192), (16381, 8192), (151, 128), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d28
  have d30 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6143, 4096), (1951, 1024), (151, 128), (13, 8), (11, 8)] 156109785220511646266551173120 78106202029972928517108267865 → False := by
    refine chunk_sound C [(24110831225033891829418566630126660192294632005,65537,48198956777563012935186708486012324499716833280,65536,3,[],[(49141, 32768), (15607, 8192), (16381, 8192), (151, 128), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d29
  have d31 : ∀ X, Inv P X 32769 32768 3 [] [(9661, 8192), (8191, 4096), (1951, 1024), (13, 8), (11, 8)] 1186240856587958919064271003320320 593422658318034712985947510386005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d32 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4831, 4096), (1951, 1024), (13, 8), (11, 8)] 122773841501548221803381391360 61424558360214751370039075705 → False := by
    refine chunk_sound C [(593422658318034712985947510386005,32769,1186240856587958919064271003320320,32768,3,[],[(9661, 8192), (8191, 4096), (1951, 1024), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d31
  have d33 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (151, 128), (13, 8), (11, 8)] 3101622764677040701440 1552272913101956150105 → False := by
    refine chunk_sound C [(46066544012550264639989017465,8193,92080381126161166352536043520,8192,2,[],[(4831, 4096), (6143, 4096), (1951, 1024), (13, 8), (11, 8)]), (78106202029972928517108267865,8193,156109785220511646266551173120,8192,2,[],[(8191, 4096), (6143, 4096), (1951, 1024), (151, 128), (13, 8), (11, 8)]), (61424558360214751370039075705,8193,122773841501548221803381391360,8192,2,[],[(8191, 4096), (4831, 4096), (1951, 1024), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d26
    · exact d30
    · exact d32
  have d34 : ∀ X, Inv P X 2049 2048 2 [] [(1951, 1024), (151, 128), (13, 8), (11, 8)] 3101622764677040701440 1552272913101956150105 → False := by
    refine chunk_sound C [(718940202292253963163415457038855,65537,1437190588617123484430382567260160,65536,3,[],[(15607, 8192), (8191, 4096), (3623, 2048), (13, 8), (11, 8)]), (1552272913101956150105,4097,3101622764677040701440,4096,2,[],[(1951, 1024), (151, 128), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d24
    · exact d33
  have d35 : ∀ X, Inv P X 2097153 2097152 3 [] [(786271, 524288), (131071, 65536), (16381, 8192), (1663, 1024), (151, 128), (61, 32), (11, 8)] 5520695573735779718428064586353993910394803978240 2761611695416739731566170713611137775883092210295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d36 : ∀ X, Inv P X 16385 16384 2 [] [(16381, 8192), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)] 2180070591427638246478841779322880 1090588491818716873096074905789845 → False := by
    refine chunk_sound C [(2761611695416739731566170713611137775883092210295,2097153,5520695573735779718428064586353993910394803978240,2097152,3,[],[(786271, 524288), (131071, 65536), (16381, 8192), (1663, 1024), (151, 128), (61, 32), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d35
  have d37 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)] 133077193958468944358371491840 66576429510940533123501306745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d38 : ∀ X, Inv P X 65537 65536 3 [] [(16381, 8192), (4831, 4096), (1663, 1024), (61, 32), (11, 8)] 1714534683883194662595339107696640 857664496821784342166227880493365 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d39 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (4831, 4096), (1663, 1024), (61, 32), (11, 8)] 104659668165254221865177579520 52357273476697658394861600665 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d40 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4831, 4096), (2111, 2048), (61, 32), (13, 8)] 132837271132822666213494620160 66461938851057580800693228505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d41 : ∀ X, Inv P X 65537 65536 3 [] [(49141, 32768), (16381, 8192), (4831, 4096), (2683, 2048), (13, 8)] 20517290417102041128996699845019597896983511040 10263445804735275360614293443408182515869628945 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d42 : ∀ X, Inv P X 32769 32768 3 [] [(24571, 16384), (8191, 4096), (4831, 4096), (2287, 2048), (61, 32)] 21725699349291182696741820152540037120 10868116497534314916057335995299485005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d43 : ∀ X, Inv P X 2049 2048 2 [] [(151, 128), (61, 32), (13, 8), (11, 8)] 1588946088461598720 795629376269582855 → False := by
    refine chunk_sound C [(66461938851057580800693228505,8193,132837271132822666213494620160,8192,2,[],[(8191, 4096), (4831, 4096), (2111, 2048), (61, 32), (13, 8)]), (10263445804735275360614293443408182515869628945,65537,20517290417102041128996699845019597896983511040,65536,3,[],[(49141, 32768), (16381, 8192), (4831, 4096), (2683, 2048), (13, 8)]), (10868116497534314916057335995299485005,32769,21725699349291182696741820152540037120,32768,3,[],[(24571, 16384), (8191, 4096), (4831, 4096), (2287, 2048), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d40
    · exact d41
    · exact d42
  have d44 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1663, 1024), (1051, 1024), (487, 256), (19, 16)] 19312937211704679290916852203520 9661631369866421931346744297915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d45 : ∀ X, Inv P X 65537 65536 3 [] [(15583, 8192), (9133, 8192), (8191, 4096), (1531, 1024), (19, 16)] 9143814362046577467377332449147471821537280 4574096918936505374689616893079597203649515 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d46 : ∀ X, Inv P X 2049 2048 2 [] [(1531, 1024), (571, 512), (487, 256), (19, 16)] 1716609116954241773579796480 859157719614936780285952705 → False := by
    refine chunk_sound C [(4574096918936505374689616893079597203649515,65537,9143814362046577467377332449147471821537280,65536,3,[],[(15583, 8192), (9133, 8192), (8191, 4096), (1531, 1024), (19, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d45
  have d47 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (6121, 4096), (607, 512), (487, 256), (13, 8), (11, 8)] 280199541615756758277700874180870799360 140167754023844639645467371051608948935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d48 : ∀ X, Inv P X 262145 262144 3 [] [(155383, 131072), (131071, 65536), (12241, 8192), (487, 256), (13, 8), (11, 8)] 165647446251430170895113275586701992059342466811166720 82861828331564113617057814070495103009415899256115215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d49 : ∀ X, Inv P X 16385 16384 2 [] [(12241, 8192), (607, 512), (487, 256), (13, 8), (11, 8)] 418725926325695097025831799526638223360 209473016360137008167521192655688578185 → False := by
    refine chunk_sound C [(82861828331564113617057814070495103009415899256115215,262145,165647446251430170895113275586701992059342466811166720,262144,3,[],[(155383, 131072), (131071, 65536), (12241, 8192), (487, 256), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d48
  have d50 : ∀ X, Inv P X 65537 65536 3 [] [(19423, 16384), (15583, 8192), (16381, 8192), (3061, 2048), (13, 8), (11, 8)] 226964861727783452675086445515334518816961986560 113535983441273626792138432473941845137108811315 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d51 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (607, 512), (487, 256), (13, 8), (11, 8)] 5587070501044133029556665712640 2795688687045502874018157349585 → False := by
    refine chunk_sound C [(140167754023844639645467371051608948935,65537,280199541615756758277700874180870799360,65536,3,[],[(8191, 4096), (6121, 4096), (607, 512), (487, 256), (13, 8), (11, 8)]), (209473016360137008167521192655688578185,16385,418725926325695097025831799526638223360,16384,2,[],[(12241, 8192), (607, 512), (487, 256), (13, 8), (11, 8)]), (113535983441273626792138432473941845137108811315,65537,226964861727783452675086445515334518816961986560,65536,3,[],[(19423, 16384), (15583, 8192), (16381, 8192), (3061, 2048), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d47
    · exact d49
    · exact d50
  have d52 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (2287, 2048), (1531, 1024), (607, 512), (487, 256)] 34199907306968809417490964802437120 17109155362101821630825284647821245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d53 : ∀ X, Inv P X 32769 32768 3 [] [(19423, 16384), (8191, 4096), (4567, 4096), (1951, 1024), (1531, 1024)] 3034517829855607920044573677473356411043840 1518008291028996002267788386917525887553905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d54 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (1531, 1024), (607, 512), (571, 512)] 4174793372432715993346065039360 2089247522706419274355444543255 → False := by
    refine chunk_sound C [(1518008291028996002267788386917525887553905,32769,3034517829855607920044573677473356411043840,32768,3,[],[(19423, 16384), (8191, 4096), (4567, 4096), (1951, 1024), (1531, 1024)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d53
  have d55 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4567, 4096), (6121, 4096), (607, 512), (61, 32)] 1500271027642713874337646523245288090501120 750561481991702312008100729222650098250285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d56 : ∀ X, Inv P X 1025 1024 2 [] [(607, 512), (571, 512), (383, 256), (61, 32)] 1396035321753652942602240 699451226072887398465355 → False := by
    refine chunk_sound C [(2089247522706419274355444543255,4097,4174793372432715993346065039360,4096,2,[],[(1951, 1024), (1531, 1024), (607, 512), (571, 512)]), (750561481991702312008100729222650098250285,8193,1500271027642713874337646523245288090501120,8192,2,[],[(8191, 4096), (4567, 4096), (6121, 4096), (607, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d54
    · exact d55
  have d57 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (1663, 1024), (1951, 1024), (1213, 1024), (11, 8)] 2264119892879295057479001700517121513215754240 1132738007053069102946758885702687233383366845 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d58 : ∀ X, Inv P X 257 256 2 [547] [(61, 32), (13, 8), (11, 8), (19, 16)] 10453592687247360 5269068717017105 → False := by
    refine chunk_sound C [(9661631369866421931346744297915,8193,19312937211704679290916852203520,8192,2,[],[(8191, 4096), (1663, 1024), (1051, 1024), (487, 256), (19, 16)]), (859157719614936780285952705,2049,1716609116954241773579796480,2048,2,[],[(1531, 1024), (571, 512), (487, 256), (19, 16)]), (2795688687045502874018157349585,4097,5587070501044133029556665712640,4096,2,[],[(3061, 2048), (607, 512), (487, 256), (13, 8), (11, 8)]), (17109155362101821630825284647821245,8193,34199907306968809417490964802437120,8192,2,[],[(8191, 4096), (2287, 2048), (1531, 1024), (607, 512), (487, 256)]), (699451226072887398465355,1025,1396035321753652942602240,1024,2,[],[(607, 512), (571, 512), (383, 256), (61, 32)]), (1132738007053069102946758885702687233383366845,8193,2264119892879295057479001700517121513215754240,8192,2,[],[(8191, 4096), (6121, 4096), (1663, 1024), (1951, 1024), (1213, 1024), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d44
    · exact d46
    · exact d51
    · exact d52
    · exact d56
    · exact d57
  have d59 : ∀ X, Inv P X 129 128 2 [137, 547] [(61, 32), (13, 8), (11, 8), (19, 16)] 10453592687247360 5269068717017105 → False := by
    refine chunk_sound C [(582490277597523940645,513,1163108536753890263040,512,2,[547],[(487, 256), (227, 128), (13, 8), (11, 8)]), (4014515295092739436934935,8193,8023734848916100239851520,8192,2,[],[(8191, 4096), (487, 256), (191, 128), (13, 8), (11, 8), (19, 16)]), (610880019844812102385,1025,1220310595938507816960,1024,2,[],[(607, 512), (191, 128), (61, 32), (13, 8), (11, 8)]), (1440884800424214550405,4097,2879170312292416880640,4096,2,[],[(1811, 1024), (61, 32), (13, 8), (11, 8)]), (1552272913101956150105,2049,3101622764677040701440,2048,2,[],[(1951, 1024), (151, 128), (13, 8), (11, 8)]), (1090588491818716873096074905789845,16385,2180070591427638246478841779322880,16384,2,[],[(16381, 8192), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)]), (66576429510940533123501306745,16385,133077193958468944358371491840,16384,2,[],[(8191, 4096), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)]), (857664496821784342166227880493365,65537,1714534683883194662595339107696640,65536,3,[],[(16381, 8192), (4831, 4096), (1663, 1024), (61, 32), (11, 8)]), (52357273476697658394861600665,16385,104659668165254221865177579520,16384,2,[],[(8191, 4096), (4831, 4096), (1663, 1024), (61, 32), (11, 8)]), (795629376269582855,2049,1588946088461598720,2048,2,[],[(151, 128), (61, 32), (13, 8), (11, 8)]), (5269068717017105,257,10453592687247360,256,2,[547],[(61, 32), (13, 8), (11, 8), (19, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d10
    · exact d11
    · exact d21
    · exact d22
    · exact d34
    · exact d36
    · exact d37
    · exact d38
    · exact d39
    · exact d43
    · exact d58
  have d60 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (1823, 1024), (31, 16), (13, 8)] 5761051470001366408548745375861065380606729256960 2881847229044432785685143718906797441383035474395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d61 : ∀ X, Inv P X 33554433 33554432 4 [] [(8126431, 4194304), (4194271, 2097152), (1866751, 1048576), (2096893, 1048576), (1048573, 524288), (5503, 4096), (13, 8)] 1561769097098517884303994349658257884054990796580580103169384227248958445054853120 781241624515494806815555801788939241857433093655452686073760614205005356349390735 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d62 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (253951, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (13, 8)] 10647588181006551862061359284438019898081280 5326245986089832782589126167971230855238295 → False := by
    refine chunk_sound C [(781241624515494806815555801788939241857433093655452686073760614205005356349390735,33554433,1561769097098517884303994349658257884054990796580580103169384227248958445054853120,33554432,4,[],[(8126431, 4194304), (4194271, 2097152), (1866751, 1048576), (2096893, 1048576), (1048573, 524288), (5503, 4096), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d61
  have d63 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (31, 16), (13, 8)] 79970477727260980319932938977280 40003888058714025654903176016535 → False := by
    refine chunk_sound C [(2881847229044432785685143718906797441383035474395,524289,5761051470001366408548745375861065380606729256960,524288,3,[],[(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (1823, 1024), (31, 16), (13, 8)]), (5326245986089832782589126167971230855238295,524289,10647588181006551862061359284438019898081280,524288,3,[],[(524287, 262144), (253951, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d60
    · exact d62
  have d64 : ∀ X, Inv P X 65537 65536 3 [] [(3967, 2048), (1663, 1024), (43, 32), (19, 16)] 48983695500128173424640 24503432901467112007415 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d65 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1663, 1024), (43, 32), (31, 16), (19, 16)] 101127629419619454812160 50594307763024228498295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d66 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (3967, 2048), (2063, 2048), (13, 8), (19, 16)] 65239073935397115524155818639360 32634536606458706915033415191815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d67 : ∀ X, Inv P X 65537 65536 3 [] [(63463, 32768), (8191, 4096), (5503, 4096), (6143, 4096), (13, 8), (19, 16)] 4106174844383095188673118418916784209920 2054043751702276582404146087482901120605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d68 : ∀ X, Inv P X 32769 32768 3 [] [(24571, 16384), (16381, 8192), (5503, 4096), (3967, 2048), (13, 8), (19, 16)] 3282654903037518441126107387247911239680 1642157771132762605631387323354030266745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d69 : ∀ X, Inv P X 4097 4096 2 [] [(3967, 2048), (43, 32), (13, 8), (19, 16)] 29437317007288565760 14734475587172045705 → False := by
    refine chunk_sound C [(2054043751702276582404146087482901120605,65537,4106174844383095188673118418916784209920,65536,3,[],[(63463, 32768), (8191, 4096), (5503, 4096), (6143, 4096), (13, 8), (19, 16)]), (1642157771132762605631387323354030266745,32769,3282654903037518441126107387247911239680,32768,3,[],[(24571, 16384), (16381, 8192), (5503, 4096), (3967, 2048), (13, 8), (19, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d67
    · exact d68
  have d70 : ∀ X, Inv P X 2049 2048 2 [] [(43, 32), (31, 16), (13, 8), (19, 16)] 7418678681272320 3714261554618615 → False := by
    refine chunk_sound C [(32634536606458706915033415191815,262145,65239073935397115524155818639360,262144,3,[],[(131071, 65536), (8191, 4096), (3967, 2048), (2063, 2048), (13, 8), (19, 16)]), (14734475587172045705,4097,29437317007288565760,4096,2,[],[(3967, 2048), (43, 32), (13, 8), (19, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d66
    · exact d69
  have d71 : ∀ X, Inv P X 1025 1024 2 [] [(43, 32), (31, 16), (13, 8), (19, 16)] 7418678681272320 3714261554618615 → False := by
    refine chunk_sound C [(40003888058714025654903176016535,131073,79970477727260980319932938977280,131072,3,[],[(131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (31, 16), (13, 8)]), (24503432901467112007415,65537,48983695500128173424640,65536,3,[],[(3967, 2048), (1663, 1024), (43, 32), (19, 16)]), (50594307763024228498295,8193,101127629419619454812160,8192,2,[],[(8191, 4096), (1663, 1024), (43, 32), (31, 16), (19, 16)]), (3714261554618615,2049,7418678681272320,2048,2,[],[(43, 32), (31, 16), (13, 8), (19, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d63
    · exact d64
    · exact d65
    · exact d70
  have d72 : ∀ X, Inv P X 4097 4096 2 [] [(3967, 2048), (3631, 2048), (823, 512), (127, 64), (11, 8)] 6077105218638598414146648145920 3040598766203144649731048805985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d73 : ∀ X, Inv P X 4097 4096 2 [] [(991, 512), (191, 128), (127, 64), (103, 64), (11, 8), (19, 16)] 427494069819300422615040 213871046688461858300605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d74 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (1051, 1024), (823, 512), (127, 64), (19, 16)] 145652419043035096548121090005080777287414767943680 72859612820759247514935044931897699519889437741265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d75 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)] 573617655055481678153110793705634045131489280 286942091486500407132715625483985170177408815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d76 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)] 16696509127810786345668706849259520 8352229116397004687418174447457615 → False := by
    refine chunk_sound C [(72859612820759247514935044931897699519889437741265,524289,145652419043035096548121090005080777287414767943680,524288,3,[],[(524287, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (1051, 1024), (823, 512), (127, 64), (19, 16)]), (286942091486500407132715625483985170177408815,262145,573617655055481678153110793705634045131489280,262144,3,[],[(262111, 131072), (131071, 65536), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d74
    · exact d75
  have d77 : ∀ X, Inv P X 8193 8192 2 [] [(1213, 1024), (263, 256), (127, 64), (103, 64), (31, 16)] 437364356286176689630740480 218801458985362466591643265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d78 : ∀ X, Inv P X 513 512 2 [547] [(263, 256), (127, 64), (103, 64), (31, 16), (19, 16)] 592544703630582743040 297167096956722907915 → False := by
    refine chunk_sound C [(8352229116397004687418174447457615,65537,16696509127810786345668706849259520,65536,3,[],[(8191, 4096), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)]), (218801458985362466591643265,8193,437364356286176689630740480,8192,2,[],[(1213, 1024), (263, 256), (127, 64), (103, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d76
    · exact d77
  have d79 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (131071, 65536), (24481, 16384), (7927, 4096), (823, 512), (127, 64), (11, 8), (19, 16)] 54119559694632691827816379105913198654753104573505095889835786240 27072169892240259726931326743079787153388327101978646474112636205 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d80 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (24481, 16384), (7927, 4096), (823, 512), (127, 64), (11, 8), (19, 16)] 103224868191972144752152212344957730588442048213014785556480 51636312434884582358694007614367039508091323159696934792115 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d81 : ∀ X, Inv P X 65537 65536 3 [] [(24481, 16384), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (11, 8), (19, 16)] 393819696129792396960658849442061907079576853455831040 197001699413166873418872186265998143946996971358305965 → False := by
    refine chunk_sound C [(27072169892240259726931326743079787153388327101978646474112636205,1048577,54119559694632691827816379105913198654753104573505095889835786240,1048576,3,[],[(1048447, 524288), (131071, 65536), (24481, 16384), (7927, 4096), (823, 512), (127, 64), (11, 8), (19, 16)]), (51636312434884582358694007614367039508091323159696934792115,262145,103224868191972144752152212344957730588442048213014785556480,262144,3,[],[(262111, 131072), (24481, 16384), (7927, 4096), (823, 512), (127, 64), (11, 8), (19, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d79
    · exact d80
  have d82 : ∀ X, Inv P X 32769 32768 3 [] [(12241, 8192), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (11, 8), (19, 16)] 16086091664479715585354907664490724086250177822720 8047126318907188163019165322740008330827865338765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d83 : ∀ X, Inv P X 32769 32768 3 [] [(16381, 8192), (1531, 1024), (607, 512), (823, 512), (127, 64), (31, 16), (11, 8)] 88775850076107252836483952880008560640 44410411812734306351201163072174991915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d84 : ∀ X, Inv P X 16777217 16777216 4 [] [(1048573, 524288), (524221, 262144), (155383, 131072), (131071, 65536), (63487, 32768), (48991, 32768), (823, 512), (127, 64), (11, 8)] 503698637156461987456056579643268857061587609499296499874095123651866741828485120 251964494719564262766046839127616164588523522365990120092522286271055709849263145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d85 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (63487, 32768), (48991, 32768), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (11, 8)] 42913439927865782269070774410003827669900170373365760 21466855004647059386756648834922956186173907560852615 → False := by
    refine chunk_sound C [(251964494719564262766046839127616164588523522365990120092522286271055709849263145,16777217,503698637156461987456056579643268857061587609499296499874095123651866741828485120,16777216,4,[],[(1048573, 524288), (524221, 262144), (155383, 131072), (131071, 65536), (63487, 32768), (48991, 32768), (823, 512), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d84
  have d86 : ∀ X, Inv P X 32769 32768 3 [] [(19423, 16384), (8191, 4096), (1531, 1024), (823, 512), (127, 64), (31, 16), (11, 8)] 105260780849609771645456250808282644480 52657556232143241087807837760262185945 → False := by
    refine chunk_sound C [(21466855004647059386756648834922956186173907560852615,131073,42913439927865782269070774410003827669900170373365760,131072,3,[],[(131071, 65536), (63487, 32768), (48991, 32768), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d85
  have d87 : ∀ X, Inv P X 1025 1024 2 [] [(607, 512), (823, 512), (383, 256), (127, 64), (31, 16), (11, 8)] 431796590780062413965230080 216188343281488305498685915 → False := by
    refine chunk_sound C [(44410411812734306351201163072174991915,32769,88775850076107252836483952880008560640,32768,3,[],[(16381, 8192), (1531, 1024), (607, 512), (823, 512), (127, 64), (31, 16), (11, 8)]), (52657556232143241087807837760262185945,32769,105260780849609771645456250808282644480,32768,3,[],[(19423, 16384), (8191, 4096), (1531, 1024), (823, 512), (127, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d83
    · exact d86
  have d88 : ∀ X, Inv P X 16777217 16777216 4 [] [(1048447, 524288), (131071, 65536), (98047, 65536), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 552244631294835986636795997244028397379964432264724480 276248597461520767061143907117123679638401735720624945 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d89 : ∀ X, Inv P X 131073 131072 3 [] [(98047, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 4018599081607284560428814267751457703854080 2010235728316050302038378724273243950647985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d90 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (210943, 131072), (262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (11, 8)] 155729133289752573814458211382333929617604802105015198023680 77900230971224099269978394483978704430183781308366060791855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d91 : ∀ X, Inv P X 8388609 8388608 4 [] [(4194271, 2097152), (524287, 262144), (308101, 262144), (524221, 262144), (7927, 4096), (383, 256), (103, 64), (11, 8)] 500114033425288986789488885182509549496812981062439835858695007198248960 250171387504832426799574020748164662749427566927088492587629283278247135 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d92 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)] 1408097644252906705483018514513372015186348605440 704375980424437587896765050690256642180097732655 → False := by
    refine chunk_sound C [(250171387504832426799574020748164662749427566927088492587629283278247135,8388609,500114033425288986789488885182509549496812981062439835858695007198248960,8388608,4,[],[(4194271, 2097152), (524287, 262144), (308101, 262144), (524221, 262144), (7927, 4096), (383, 256), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d91
  have d93 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (308101, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (7927, 4096), (383, 256), (11, 8)] 183053265111247663202685126370863784882200260721216092897280 91568606668415733064158365421170125685850854046144159138805 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d94 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)] 5372122009877101031173767376210825964421120 2687319419728426460151481817589710627101105 → False := by
    refine chunk_sound C [(77900230971224099269978394483978704430183781308366060791855,1048577,155729133289752573814458211382333929617604802105015198023680,1048576,3,[],[(524287, 262144), (210943, 131072), (262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (11, 8)]), (704375980424437587896765050690256642180097732655,262145,1408097644252906705483018514513372015186348605440,262144,3,[],[(262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)]), (91568606668415733064158365421170125685850854046144159138805,524289,183053265111247663202685126370863784882200260721216092897280,524288,3,[],[(524287, 262144), (308101, 262144), (210943, 131072), (131071, 65536), (8191, 4096), (7927, 4096), (383, 256), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d90
    · exact d92
    · exact d93
  have d95 : ∀ X, Inv P X 2097153 2097152 3 [] [(131071, 65536), (13183, 8192), (16381, 8192), (1213, 1024), (991, 512), (383, 256), (127, 64), (11, 8)] 146351218322955994616297585262237454656098795520 73209104531637966156432848243957629277566168645 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d96 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1213, 1024), (991, 512), (383, 256), (127, 64), (103, 64), (11, 8)] 5169782830898601550434015715000320 2586448405243969797688118185289065 → False := by
    refine chunk_sound C [(73209104531637966156432848243957629277566168645,2097153,146351218322955994616297585262237454656098795520,2097152,3,[],[(131071, 65536), (13183, 8192), (16381, 8192), (1213, 1024), (991, 512), (383, 256), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d95
  have d97 : ∀ X, Inv P X 4097 4096 2 [] [(1213, 1024), (991, 512), (383, 256), (127, 64), (103, 64), (11, 8)] 631077005724926947074464808960 315767110883160761529498008215 → False := by
    refine chunk_sound C [(276248597461520767061143907117123679638401735720624945,16777217,552244631294835986636795997244028397379964432264724480,16777216,4,[],[(1048447, 524288), (131071, 65536), (98047, 65536), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)]), (2010235728316050302038378724273243950647985,131073,4018599081607284560428814267751457703854080,131072,3,[],[(98047, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)]), (2687319419728426460151481817589710627101105,131073,5372122009877101031173767376210825964421120,131072,3,[],[(131071, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)]), (2586448405243969797688118185289065,8193,5169782830898601550434015715000320,8192,2,[],[(8191, 4096), (1213, 1024), (991, 512), (383, 256), (127, 64), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d88
    · exact d89
    · exact d94
    · exact d96
  have d98 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (7927, 4096), (1531, 1024), (607, 512), (127, 64), (103, 64), (11, 8)] 51722084555283213555766246238563860480 25877783045600049699575477642768348185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d99 : ∀ X, Inv P X 33554433 33554432 4 [] [(8126401, 4194304), (1048573, 524288), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 87638540398296103937740217879241998426505471237800269046863626240 43839307633971635862355813339647828980881090241744018601809686165 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d100 : ∀ X, Inv P X 536870913 536870912 4 [] [(6749383, 4194304), (1048573, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)] 72788198559167187542496768275882718613708896444560499357599662080 36410740458968045211105711680458825857900213821480501577849538195 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d101 : ∀ X, Inv P X 33554433 33554432 4 [] [(18563071, 16777216), (12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (31, 16)] 2509568268742695887934143737154545548649491585123218038487193706687365120 1255357901868200846368386278180890335902958740713275869340938458906754005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d102 : ∀ X, Inv P X 33554433 33554432 4 [] [(12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 135191431070390498293285924719493925824857630521673246674213928960 67626628259311233920744378889726292373872768181152561951680218155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d103 : ∀ X, Inv P X 8388609 8388608 4 [] [(1048573, 524288), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10784421001852493137521404660911680030904879088900631429120 5394676885126839773517921813069257717023943347337156830165 → False := by
    refine chunk_sound C [(1255357901868200846368386278180890335902958740713275869340938458906754005,33554433,2509568268742695887934143737154545548649491585123218038487193706687365120,33554432,4,[],[(18563071, 16777216), (12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (31, 16)]), (67626628259311233920744378889726292373872768181152561951680218155,33554433,135191431070390498293285924719493925824857630521673246674213928960,33554432,4,[],[(12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d101
    · exact d102
  have d104 : ∀ X, Inv P X 67108865 67108864 4 [] [(12535807, 8388608), (16777183, 8388608), (1048447, 524288), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 2267858968366220434473584659204863480691525328082996354065379926244065280 1134447982574971663936443142042415625440412531072751866004488258553357735 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d105 : ∀ X, Inv P X 268435457 268435456 4 [] [(67108351, 33554432), (13663231, 8388608), (16777183, 8388608), (1048447, 524288), (6121, 4096), (127, 64), (103, 64), (31, 16)] 165879886006622454703447456892532282946858764249448661674704640647793125611274240 82977867270148408603980138981866441396455581032417028914835830162358767083452505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d106 : ∀ X, Inv P X 33554433 33554432 4 [] [(18563071, 16777216), (16777183, 8388608), (1048447, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16)] 3358254156064600885160688016832687892335890471123064687673354623668715520 1679894915927308215629064290252430199871438997393083592785354932649516455 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d107 : ∀ X, Inv P X 16777217 16777216 4 [] [(12535807, 8388608), (1048447, 524288), (524287, 262144), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 135175186036358690139750786496998750248642759600359413955606609920 67618502019973893348868111055498150401078210273605042396240671545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d108 : ∀ X, Inv P X 8388609 8388608 4 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10783125111389604095703347282999129393864580536041985802240 5394028642908581262368518521025263902122791956960173556935 → False := by
    refine chunk_sound C [(1134447982574971663936443142042415625440412531072751866004488258553357735,67108865,2267858968366220434473584659204863480691525328082996354065379926244065280,67108864,4,[],[(12535807, 8388608), (16777183, 8388608), (1048447, 524288), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]), (82977867270148408603980138981866441396455581032417028914835830162358767083452505,268435457,165879886006622454703447456892532282946858764249448661674704640647793125611274240,268435456,4,[],[(67108351, 33554432), (13663231, 8388608), (16777183, 8388608), (1048447, 524288), (6121, 4096), (127, 64), (103, 64), (31, 16)]), (1679894915927308215629064290252430199871438997393083592785354932649516455,33554433,3358254156064600885160688016832687892335890471123064687673354623668715520,33554432,4,[],[(18563071, 16777216), (16777183, 8388608), (1048447, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16)]), (67618502019973893348868111055498150401078210273605042396240671545,16777217,135175186036358690139750786496998750248642759600359413955606609920,16777216,4,[],[(12535807, 8388608), (1048447, 524288), (524287, 262144), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d104
    · exact d105
    · exact d106
    · exact d107
  have d109 : ∀ X, Inv P X 4194305 4194304 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10783125111389604095703347282999129393864580536041985802240 5394028642908581262368518521025263902122791956960173556935 → False := by
    refine chunk_sound C [(5394028642908581262368518521025263902122791956960173556935,8388609,10783125111389604095703347282999129393864580536041985802240,8388608,4,[],[(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d108
  have d110 : ∀ X, Inv P X 4194305 4194304 3 [] [(4194271, 2097152), (1554733, 1048576), (524287, 262144), (8191, 4096), (1213, 1024), (103, 64), (31, 16), (11, 8)] 67067240242821692580486346479284489002365329612034168922035978240 33548960736647507974767548998719519260010027414839663010908567515 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d111 : ∀ X, Inv P X 2097153 2097152 3 [] [(1518007, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 15612476903089433270997175637104503430710520855928021975040 7809811309618632812478120204975547433746973428517838460735 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d112 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10284844943563823952836332639290770161099625862266880 5144779509988183725422952730109642072630082357010105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d113 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 10284844943563823952836332639290770161099625862266880 5144779509988183725422952730109642072630082357010105 → False := by
    refine chunk_sound C [(33548960736647507974767548998719519260010027414839663010908567515,4194305,67067240242821692580486346479284489002365329612034168922035978240,4194304,3,[],[(4194271, 2097152), (1554733, 1048576), (524287, 262144), (8191, 4096), (1213, 1024), (103, 64), (31, 16), (11, 8)]), (7809811309618632812478120204975547433746973428517838460735,2097153,15612476903089433270997175637104503430710520855928021975040,2097152,3,[],[(1518007, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)]), (5144779509988183725422952730109642072630082357010105,2097153,10284844943563823952836332639290770161099625862266880,2097152,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d110
    · exact d111
    · exact d112
  have d114 : ∀ X, Inv P X 33554433 33554432 4 [] [(33554167, 16777216), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 4755395237746439238971940523324497706142406363412257758644966880252541020405760 2378784900360549539424301249406509337359373811749381684453359257494241278590435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d115 : ∀ X, Inv P X 16777217 16777216 4 [] [(4194271, 2097152), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 141722937005812191170168204537942878099150196882016498178258119237304320 70893874384083191200195828118948962057659598932954636735680526877458805 → False := by
    refine chunk_sound C [(2378784900360549539424301249406509337359373811749381684453359257494241278590435,33554433,4755395237746439238971940523324497706142406363412257758644966880252541020405760,33554432,4,[],[(33554167, 16777216), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d114
  have d116 : ∀ X, Inv P X 524289 524288 3 [] [(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 19616784941795013337776818541127720186423541760 9812906881132249560685183363519679245585113415 → False := by
    refine chunk_sound C [(70893874384083191200195828118948962057659598932954636735680526877458805,16777217,141722937005812191170168204537942878099150196882016498178258119237304320,16777216,4,[],[(4194271, 2097152), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d115
  have d117 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 19616784941795013337776818541127720186423541760 9812906881132249560685183363519679245585113415 → False := by
    refine chunk_sound C [(43839307633971635862355813339647828980881090241744018601809686165,33554433,87638540398296103937740217879241998426505471237800269046863626240,33554432,4,[],[(8126401, 4194304), (1048573, 524288), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)]), (36410740458968045211105711680458825857900213821480501577849538195,536870913,72788198559167187542496768275882718613708896444560499357599662080,536870912,4,[],[(6749383, 4194304), (1048573, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)]), (5394676885126839773517921813069257717023943347337156830165,8388609,10784421001852493137521404660911680030904879088900631429120,8388608,4,[],[(1048573, 524288), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]), (5394028642908581262368518521025263902122791956960173556935,4194305,10783125111389604095703347282999129393864580536041985802240,4194304,3,[],[(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]), (5144779509988183725422952730109642072630082357010105,1048577,10284844943563823952836332639290770161099625862266880,1048576,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]), (9812906881132249560685183363519679245585113415,524289,19616784941795013337776818541127720186423541760,524288,3,[],[(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d99
    · exact d100
    · exact d103
    · exact d109
    · exact d113
    · exact d116
  have d118 : ∀ X, Inv P X 262145 262144 3 [] [(253951, 131072), (262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 9962227298411063163483255081563383674913704294481920 4983405640845458447028145841448722512578357652002265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d119 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 39228780629453846252375468913666297863035944960 19623492881876655130431247923610155158193343015 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d120 : ∀ X, Inv P X 262145 262144 3 [] [(210943, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)] 31570763265701349590484567339627424675025387520 15792692633966934860339927476336731230412986695 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d121 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (308101, 262144), (253951, 131072), (8191, 4096), (6121, 4096), (103, 64), (11, 8)] 6139513762553683744563760782734606932089289046868791132160 3071165279314770540182611699693142459834357748374481695005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d122 : ∀ X, Inv P X 262145 262144 3 [] [(253951, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)] 38007520824727838341942585923434957861195612160 19012577270108688483230943537084374606858764615 → False := by
    refine chunk_sound C [(3071165279314770540182611699693142459834357748374481695005,524289,6139513762553683744563760782734606932089289046868791132160,524288,3,[],[(524287, 262144), (308101, 262144), (253951, 131072), (8191, 4096), (6121, 4096), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d121
  have d123 : ∀ X, Inv P X 262145 262144 3 [] [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 149664191755638224317755268410703431598080 74867109285290030294154949329139773447865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d124 : ∀ X, Inv P X 131073 131072 3 [] [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 149664191755638224317755268410703431598080 74867109285290030294154949329139773447865 → False := by
    refine chunk_sound C [(4983405640845458447028145841448722512578357652002265,262145,9962227298411063163483255081563383674913704294481920,262144,3,[],[(253951, 131072), (262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)]), (19623492881876655130431247923610155158193343015,262145,39228780629453846252375468913666297863035944960,262144,3,[],[(262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]), (15792692633966934860339927476336731230412986695,262145,31570763265701349590484567339627424675025387520,262144,3,[],[(210943, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)]), (19012577270108688483230943537084374606858764615,262145,38007520824727838341942585923434957861195612160,262144,3,[],[(253951, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)]), (74867109285290030294154949329139773447865,262145,149664191755638224317755268410703431598080,262144,3,[],[(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d118
    · exact d119
    · exact d120
    · exact d122
    · exact d123
  have d125 : ∀ X, Inv P X 4194305 4194304 3 [] [(4194271, 2097152), (524287, 262144), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 1578205908226924556467099392633722606033837505730403892744683520 789464090428017231449821995301262954126232077465808265895452105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d126 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 717690431463012985037476105907647369126516956856320 359010213119645938334993892660625515911161238685865 → False := by
    refine chunk_sound C [(789464090428017231449821995301262954126232077465808265895452105,4194305,1578205908226924556467099392633722606033837505730403892744683520,4194304,3,[],[(4194271, 2097152), (524287, 262144), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d125
  have d127 : ∀ X, Inv P X 131073 131072 3 [] [(24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 5475543452934364204692658278714350655567298560 2739051453942107242143524445992061675818153815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d128 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (26161, 16384), (12241, 8192), (1213, 1024), (31, 16), (11, 8)] 766939672736514407097069270597004757417201888133120 383647162510643249572393906535461138096968635483065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d129 : ∀ X, Inv P X 16385 16384 2 [] [(12241, 8192), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 223655888119204485119379882310038013870080 111884786321723264660084328499328527258615 → False := by
    refine chunk_sound C [(359010213119645938334993892660625515911161238685865,262145,717690431463012985037476105907647369126516956856320,262144,3,[],[(131071, 65536), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]), (2739051453942107242143524445992061675818153815,131073,5475543452934364204692658278714350655567298560,131072,3,[],[(24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]), (383647162510643249572393906535461138096968635483065,262145,766939672736514407097069270597004757417201888133120,262144,3,[],[(131071, 65536), (26161, 16384), (12241, 8192), (1213, 1024), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d126
    · exact d127
    · exact d128
  have d130 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)] 2984246105467278941426573817937920 1493247372894900751145293340279215 → False := by
    refine chunk_sound C [(9812906881132249560685183363519679245585113415,262145,19616784941795013337776818541127720186423541760,262144,3,[],[(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]), (74867109285290030294154949329139773447865,131073,149664191755638224317755268410703431598080,131072,3,[],[(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]), (111884786321723264660084328499328527258615,16385,223655888119204485119379882310038013870080,16384,2,[],[(12241, 8192), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d117
    · exact d124
    · exact d129
  have d131 : ∀ X, Inv P X 32769 32768 3 [] [(26161, 16384), (16381, 8192), (7933, 4096), (1531, 1024), (1213, 1024), (11, 8)] 107726144198008965884777028889028670847532673269760 53888954952817319515199477530693298029124419561915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d132 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (48991, 32768), (63463, 32768), (13183, 8192), (8191, 4096), (1213, 1024), (127, 64), (11, 8)] 1350495009265760947687716044616220967579396710585769247375360 675558212327357513096520327566121445781660761306803782278735 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d133 : ∀ X, Inv P X 32769 32768 3 [] [(13183, 8192), (8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (11, 8)] 3313831691914869987236677979046444741175541760 1657750862457085112352439312053456333878601145 → False := by
    refine chunk_sound C [(675558212327357513096520327566121445781660761306803782278735,262145,1350495009265760947687716044616220967579396710585769247375360,262144,3,[],[(131071, 65536), (48991, 32768), (63463, 32768), (13183, 8192), (8191, 4096), (1213, 1024), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d132
  have d134 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (103, 64), (11, 8)] 251352525175581764808607249624275238256640 125749136194878640093487014492411160879815 → False := by
    refine chunk_sound C [(53888954952817319515199477530693298029124419561915,32769,107726144198008965884777028889028670847532673269760,32768,3,[],[(26161, 16384), (16381, 8192), (7933, 4096), (1531, 1024), (1213, 1024), (11, 8)]), (1657750862457085112352439312053456333878601145,32769,3313831691914869987236677979046444741175541760,32768,3,[],[(13183, 8192), (8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d131
    · exact d133
  have d135 : ∀ X, Inv P X 1025 1024 2 [] [(607, 512), (383, 256), (127, 64), (103, 64), (31, 16), (11, 8)] 524024988810755356753920 262683284667665012756605 → False := by
    refine chunk_sound C [(1493247372894900751145293340279215,4097,2984246105467278941426573817937920,4096,2,[],[(3061, 2048), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)]), (125749136194878640093487014492411160879815,8193,251352525175581764808607249624275238256640,8192,2,[],[(8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d130
    · exact d134
  have d136 : ∀ X, Inv P X 513 512 2 [547] [(383, 256), (127, 64), (103, 64), (31, 16), (11, 8), (19, 16)] 861883205280847626240 432756646898953892515 → False := by
    refine chunk_sound C [(197001699413166873418872186265998143946996971358305965,65537,393819696129792396960658849442061907079576853455831040,65536,3,[],[(24481, 16384), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (11, 8), (19, 16)]), (8047126318907188163019165322740008330827865338765,32769,16086091664479715585354907664490724086250177822720,32768,3,[],[(12241, 8192), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (11, 8), (19, 16)]), (216188343281488305498685915,1025,431796590780062413965230080,1024,2,[],[(607, 512), (823, 512), (383, 256), (127, 64), (31, 16), (11, 8)]), (315767110883160761529498008215,4097,631077005724926947074464808960,4096,2,[],[(1213, 1024), (991, 512), (383, 256), (127, 64), (103, 64), (11, 8)]), (25877783045600049699575477642768348185,8193,51722084555283213555766246238563860480,8192,2,[],[(8191, 4096), (7927, 4096), (1531, 1024), (607, 512), (127, 64), (103, 64), (11, 8)]), (262683284667665012756605,1025,524024988810755356753920,1024,2,[],[(607, 512), (383, 256), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d81
    · exact d82
    · exact d87
    · exact d97
    · exact d98
    · exact d135
  have d137 : ∀ X, Inv P X 129 128 2 [137, 547] [(127, 64), (103, 64), (31, 16), (11, 8), (19, 16)] 2244487513752207360 1129912916185258205 → False := by
    refine chunk_sound C [(3040598766203144649731048805985,4097,6077105218638598414146648145920,4096,2,[],[(3967, 2048), (3631, 2048), (823, 512), (127, 64), (11, 8)]), (213871046688461858300605,4097,427494069819300422615040,4096,2,[],[(991, 512), (191, 128), (127, 64), (103, 64), (11, 8), (19, 16)]), (297167096956722907915,513,592544703630582743040,512,2,[547],[(263, 256), (127, 64), (103, 64), (31, 16), (19, 16)]), (432756646898953892515,513,861883205280847626240,512,2,[547],[(383, 256), (127, 64), (103, 64), (31, 16), (11, 8), (19, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d72
    · exact d73
    · exact d78
    · exact d136
  have d138 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (67231, 65536), (8191, 4096), (991, 512), (823, 512), (151, 128)] 15832035056420026931222852183928715993688309760 7919673098769909216619728904221266092911633715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d139 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (991, 512), (823, 512), (151, 128), (191, 128), (11, 8)] 3426737744430575317228065914880 1714201940383297411428327390445 → False := by
    refine chunk_sound C [(7919673098769909216619728904221266092911633715,524289,15832035056420026931222852183928715993688309760,524288,3,[],[(524287, 262144), (131071, 65536), (67231, 65536), (8191, 4096), (991, 512), (823, 512), (151, 128)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d138
  have d140 : ∀ X, Inv P X 129 128 2 [137, 547] [(103, 64), (31, 16), (11, 8), (19, 16)] 17535058701189120 8896952095946915 → False := by
    refine chunk_sound C [(1714201940383297411428327390445,65537,3426737744430575317228065914880,65536,3,[],[(8191, 4096), (991, 512), (823, 512), (151, 128), (191, 128), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d139
  have d141 : ∀ X, Inv P X 513 512 2 [547] [(151, 128), (131, 128), (127, 64), (31, 16), (13, 8)] 433013437268502773760 216998130049131966535 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d142 : ∀ X, Inv P X 513 512 2 [547] [(103, 64), (43, 32), (47, 32), (19, 16)] 1157313874278481920 580023876964797265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d143 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (1663, 1024), (607, 512), (751, 512), (127, 64), (43, 32)] 1163596487831372418392802844936765440 582072101523556896943292487744994135 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d144 : ∀ X, Inv P X 1025 1024 2 [] [(607, 512), (751, 512), (127, 64), (43, 32), (13, 8)] 651252209651828171735040 326017562613162927451945 → False := by
    refine chunk_sound C [(582072101523556896943292487744994135,131073,1163596487831372418392802844936765440,131072,3,[],[(131071, 65536), (8191, 4096), (1663, 1024), (607, 512), (751, 512), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d143
  have d145 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4567, 4096), (191, 128), (127, 64), (73, 64)] 7794037460777799209186607759360 3899492162776768396468870885645 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d146 : ∀ X, Inv P X 33 32 1 [137, 547] [(13, 8), (11, 8), (19, 16)] 5268947927040 2786392764155 → False := by
    refine chunk_sound C [(580023876964797265,513,1157313874278481920,512,2,[547],[(103, 64), (43, 32), (47, 32), (19, 16)]), (326017562613162927451945,1025,651252209651828171735040,1024,2,[],[(607, 512), (751, 512), (127, 64), (43, 32), (13, 8)]), (3899492162776768396468870885645,8193,7794037460777799209186607759360,8192,2,[],[(8191, 4096), (4567, 4096), (191, 128), (127, 64), (73, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d142
    · exact d144
    · exact d145
  have d147 : ∀ X, Inv P X 65 64 1 [137, 547] [(37, 32), (43, 32), (61, 32), (41, 32)] 52435220919232757760 26438970883057136635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d148 : ∀ X, Inv P X 4194305 4194304 3 [] [(524287, 262144), (131071, 65536), (37591, 32768), (8191, 4096), (751, 512), (601, 512), (61, 32)] 73485993516869999949744918188937187767217029120 36759803807191392541393092664663121136234882205 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d149 : ∀ X, Inv P X 524289 524288 3 [] [(131071, 65536), (37591, 32768), (8191, 4096), (751, 512), (601, 512), (61, 32)] 140163409265270233058442913415789008650240 70113895265744511195953919636884227791715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d150 : ∀ X, Inv P X 65537 65536 3 [] [(37591, 32768), (8191, 4096), (751, 512), (601, 512), (61, 32)] 1069361948129808296649497325254737920 534930650302084451907393089523115165 → False := by
    refine chunk_sound C [(36759803807191392541393092664663121136234882205,4194305,73485993516869999949744918188937187767217029120,4194304,3,[],[(524287, 262144), (131071, 65536), (37591, 32768), (8191, 4096), (751, 512), (601, 512), (61, 32)]), (70113895265744511195953919636884227791715,524289,140163409265270233058442913415789008650240,524288,3,[],[(131071, 65536), (37591, 32768), (8191, 4096), (751, 512), (601, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d148
    · exact d149
  have d151 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (751, 512), (601, 512), (127, 64), (37, 32), (61, 32)] 28446529797026183673374583029760 14230285182678951129456335014315 → False := by
    refine chunk_sound C [(534930650302084451907393089523115165,65537,1069361948129808296649497325254737920,65536,3,[],[(37591, 32768), (8191, 4096), (751, 512), (601, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d150
  have d152 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (1951, 1024), (1201, 1024), (127, 64), (37, 32), (47, 32)] 88755593947981014438262603272683520 44399077171876653818823889274470315 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d153 : ∀ X, Inv P X 4097 4096 2 [] [(3181, 2048), (751, 512), (853, 512), (127, 64)] 15674760193332054821974227025920 7843590394693739230856827607245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d154 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (54583, 32768), (8191, 4096), (5503, 4096), (6007, 4096), (127, 64), (37, 32)] 65149835816323555375148885866531751090218088037089280 32590024991374007637350786903077894388615446939381705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d155 : ∀ X, Inv P X 4097 4096 2 [] [(751, 512), (853, 512), (127, 64), (37, 32), (43, 32)] 4926071713806428291003842560 2465762462965652068801266145 → False := by
    refine chunk_sound C [(32590024991374007637350786903077894388615446939381705,131073,65149835816323555375148885866531751090218088037089280,131072,3,[],[(131071, 65536), (54583, 32768), (8191, 4096), (5503, 4096), (6007, 4096), (127, 64), (37, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d154
  have d156 : ∀ X, Inv P X 1025 1024 2 [] [(751, 512), (127, 64), (37, 32), (43, 32), (61, 32), (7, 4)] 5768233856916192378224640 2890694563851878158031965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d157 : ∀ X, Inv P X 513 512 2 [547] [(127, 64), (37, 32), (43, 32), (61, 32), (47, 32), (7, 4)] 7670523745899191992320 3849127248804098745715 → False := by
    refine chunk_sound C [(14230285182678951129456335014315,16385,28446529797026183673374583029760,16384,2,[],[(8191, 4096), (751, 512), (601, 512), (127, 64), (37, 32), (61, 32)]), (44399077171876653818823889274470315,65537,88755593947981014438262603272683520,65536,3,[],[(8191, 4096), (1951, 1024), (1201, 1024), (127, 64), (37, 32), (47, 32)]), (7843590394693739230856827607245,4097,15674760193332054821974227025920,4096,2,[],[(3181, 2048), (751, 512), (853, 512), (127, 64)]), (2465762462965652068801266145,4097,4926071713806428291003842560,4096,2,[],[(751, 512), (853, 512), (127, 64), (37, 32), (43, 32)]), (2890694563851878158031965,1025,5768233856916192378224640,1024,2,[],[(751, 512), (127, 64), (37, 32), (43, 32), (61, 32), (7, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d151
    · exact d152
    · exact d153
    · exact d155
    · exact d156
  have d158 : ∀ X, Inv P X 65 64 1 [137, 547] [(37, 32), (43, 32), (61, 32), (47, 32), (7, 4)] 59925966764837437440 30308088573260620045 → False := by
    refine chunk_sound C [(3849127248804098745715,513,7670523745899191992320,512,2,[547],[(127, 64), (37, 32), (43, 32), (61, 32), (47, 32), (7, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d157
  have d159 : ∀ X, Inv P X 134217729 134217728 4 [] [(149503, 131072), (131071, 65536), (16381, 8192), (7927, 4096), (223, 128), (127, 64), (43, 32), (47, 32)] 42413878198857545179679090695432057729769715793920 21216636032458838015326214375748570427562735955235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d160 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (16381, 8192), (7927, 4096), (223, 128), (127, 64), (73, 64), (43, 32), (47, 32)] 283697280332683708661166863063410060799508480 141914450094371604685700048666237937884609245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d161 : ∀ X, Inv P X 33554433 33554432 4 [] [(770047, 524288), (1048573, 524288), (262111, 131072), (131071, 65536), (50221, 32768), (7927, 4096), (223, 128), (127, 64)] 2423467842094377665635100125084076562646797923462264546665041468346859520 1212288019247818044215191552814356502305398881330388573844301046476117665 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d162 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (7927, 4096), (223, 128), (127, 64), (73, 64), (43, 32), (47, 32)] 132122969057543356580116879764357120 66096672365946080117615863574254495 → False := by
    refine chunk_sound C [(1212288019247818044215191552814356502305398881330388573844301046476117665,33554433,2423467842094377665635100125084076562646797923462264546665041468346859520,33554432,4,[],[(770047, 524288), (1048573, 524288), (262111, 131072), (131071, 65536), (50221, 32768), (7927, 4096), (223, 128), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d161
  have d163 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (5503, 4096), (991, 512), (223, 128), (127, 64), (73, 64), (47, 32)] 3151301374270617825370458959235134156691210240 1576384334389825515405310120684586356864448455 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d164 : ∀ X, Inv P X 536870913 536870912 4 [] [(47694781, 33554432), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (149503, 131072), (5503, 4096), (223, 128), (127, 64)] 123588501012255203188760424661805371150455145813915100114121956019644702925377701286966761818685440 61822505934467374624791612473205508458618326088647437274543433254362425793815969729639309921757735 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d165 : ∀ X, Inv P X 1048577 1048576 3 [] [(770047, 524288), (1048447, 524288), (524287, 262144), (149503, 131072), (131071, 65536), (5503, 4096), (991, 512), (223, 128), (127, 64)] 760834955518634212529581074657976525324949546419164400488284160 380591929138146868324466495836174149796808819650075419791272345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d166 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (149503, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (991, 512), (223, 128), (127, 64), (47, 32)] 942379357860616489514687903408688062290904261591040 471406818314814032946529936112425687238421171559705 → False := by
    refine chunk_sound C [(61822505934467374624791612473205508458618326088647437274543433254362425793815969729639309921757735,536870913,123588501012255203188760424661805371150455145813915100114121956019644702925377701286966761818685440,536870912,4,[],[(47694781, 33554432), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (149503, 131072), (5503, 4096), (223, 128), (127, 64)]), (380591929138146868324466495836174149796808819650075419791272345,1048577,760834955518634212529581074657976525324949546419164400488284160,1048576,3,[],[(770047, 524288), (1048447, 524288), (524287, 262144), (149503, 131072), (131071, 65536), (5503, 4096), (991, 512), (223, 128), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d164
    · exact d165
  have d167 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (5503, 4096), (991, 512), (223, 128), (127, 64), (73, 64), (47, 32)] 12022728353797681240730904953741660651520 6014186105847619960266109093798376858905 → False := by
    refine chunk_sound C [(1576384334389825515405310120684586356864448455,262145,3151301374270617825370458959235134156691210240,262144,3,[],[(262111, 131072), (131071, 65536), (5503, 4096), (991, 512), (223, 128), (127, 64), (73, 64), (47, 32)]), (471406818314814032946529936112425687238421171559705,524289,942379357860616489514687903408688062290904261591040,524288,3,[],[(524287, 262144), (149503, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (991, 512), (223, 128), (127, 64), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d163
    · exact d166
  have d168 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (5503, 4096), (991, 512), (223, 128), (127, 64), (73, 64), (47, 32)] 91726137953168344426963081006940160 45884948660249940568593427179150055 → False := by
    refine chunk_sound C [(6014186105847619960266109093798376858905,131073,12022728353797681240730904953741660651520,131072,3,[],[(131071, 65536), (8191, 4096), (5503, 4096), (991, 512), (223, 128), (127, 64), (73, 64), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d167
  have d169 : ∀ X, Inv P X 4097 4096 2 [] [(991, 512), (223, 128), (127, 64), (73, 64), (43, 32), (47, 32)] 2034345625792400103435141120 1017967262310366986396082535 → False := by
    refine chunk_sound C [(21216636032458838015326214375748570427562735955235,134217729,42413878198857545179679090695432057729769715793920,134217728,4,[],[(149503, 131072), (131071, 65536), (16381, 8192), (7927, 4096), (223, 128), (127, 64), (43, 32), (47, 32)]), (141914450094371604685700048666237937884609245,262145,283697280332683708661166863063410060799508480,262144,3,[],[(131071, 65536), (16381, 8192), (7927, 4096), (223, 128), (127, 64), (73, 64), (43, 32), (47, 32)]), (66096672365946080117615863574254495,16385,132122969057543356580116879764357120,16384,2,[],[(8191, 4096), (7927, 4096), (223, 128), (127, 64), (73, 64), (43, 32), (47, 32)]), (45884948660249940568593427179150055,65537,91726137953168344426963081006940160,65536,3,[],[(8191, 4096), (5503, 4096), (991, 512), (223, 128), (127, 64), (73, 64), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d159
    · exact d160
    · exact d162
    · exact d168
  have d170 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (63463, 32768), (12553, 8192), (8191, 4096), (1783, 1024), (127, 64), (47, 32)] 618589471319299728782030387148873487359456937150418780160 309438928926587042475312511200509180348101640725785042415 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d171 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (63463, 32768), (16381, 8192), (5503, 4096), (1783, 1024), (127, 64), (73, 64), (47, 32)] 371034550392699872695390111183557321431172640474909547975147520 185602706147810338454275251279295881712778022845790788661614815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d172 : ∀ X, Inv P X 65537 65536 3 [] [(63463, 32768), (16381, 8192), (5503, 4096), (1783, 1024), (127, 64), (73, 64), (47, 32)] 5399263324109777352647362730692218195052884991672320 2700900603774485753055834912785336052152383859792095 → False := by
    refine chunk_sound C [(185602706147810338454275251279295881712778022845790788661614815,524289,371034550392699872695390111183557321431172640474909547975147520,524288,3,[],[(524287, 262144), (131071, 65536), (63463, 32768), (16381, 8192), (5503, 4096), (1783, 1024), (127, 64), (73, 64), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d171
  have d173 : ∀ X, Inv P X 65537 65536 3 [] [(16381, 8192), (5503, 4096), (7933, 4096), (1783, 1024), (127, 64), (73, 64), (47, 32)] 85076000947147632557786504643454843612959866880 42558665738690035974596771548545389473431509065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d174 : ∀ X, Inv P X 262145 262144 3 [] [(228223, 131072), (131071, 65536), (13723, 8192), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64)] 2132024025126851425992304747610362685409328424628497940480 1066504469106003029190711824093004534820749185286855399535 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d175 : ∀ X, Inv P X 65537 65536 3 [] [(13723, 8192), (8191, 4096), (5503, 4096), (7933, 4096), (1783, 1024), (127, 64)] 71272313331623373777503478801536703317315420160 35653047428853144721286337583828116704956998895 → False := by
    refine chunk_sound C [(1066504469106003029190711824093004534820749185286855399535,262145,2132024025126851425992304747610362685409328424628497940480,262144,3,[],[(228223, 131072), (131071, 65536), (13723, 8192), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d174
  have d176 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (5503, 4096), (7933, 4096), (1783, 1024), (127, 64), (73, 64), (47, 32)] 5193260953921843032461635004483875205283840 2598050530412675415090456721112593216130365 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d177 : ∀ X, Inv P X 4097 4096 2 [] [(3967, 2048), (1783, 1024), (127, 64), (73, 64), (43, 32), (47, 32)] 14517090385654567138113167032320 7265637072704800871709688737985 → False := by
    refine chunk_sound C [(309438928926587042475312511200509180348101640725785042415,131073,618589471319299728782030387148873487359456937150418780160,131072,3,[],[(131071, 65536), (63463, 32768), (12553, 8192), (8191, 4096), (1783, 1024), (127, 64), (47, 32)]), (2700900603774485753055834912785336052152383859792095,65537,5399263324109777352647362730692218195052884991672320,65536,3,[],[(63463, 32768), (16381, 8192), (5503, 4096), (1783, 1024), (127, 64), (73, 64), (47, 32)]), (42558665738690035974596771548545389473431509065,65537,85076000947147632557786504643454843612959866880,65536,3,[],[(16381, 8192), (5503, 4096), (7933, 4096), (1783, 1024), (127, 64), (73, 64), (47, 32)]), (35653047428853144721286337583828116704956998895,65537,71272313331623373777503478801536703317315420160,65536,3,[],[(13723, 8192), (8191, 4096), (5503, 4096), (7933, 4096), (1783, 1024), (127, 64)]), (2598050530412675415090456721112593216130365,16385,5193260953921843032461635004483875205283840,16384,2,[],[(8191, 4096), (5503, 4096), (7933, 4096), (1783, 1024), (127, 64), (73, 64), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d170
    · exact d172
    · exact d173
    · exact d175
    · exact d176
  have d178 : ∀ X, Inv P X 129 128 2 [137, 547] [(127, 64), (73, 64), (43, 32), (47, 32), (31, 16), (7, 4)] 9155141245105487216640 4606332609224577187495 → False := by
    refine chunk_sound C [(1017967262310366986396082535,4097,2034345625792400103435141120,4096,2,[],[(991, 512), (223, 128), (127, 64), (73, 64), (43, 32), (47, 32)]), (7265637072704800871709688737985,4097,14517090385654567138113167032320,4096,2,[],[(3967, 2048), (1783, 1024), (127, 64), (73, 64), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d169
    · exact d177
  have d179 : ∀ X, Inv P X 131073 131072 3 [] [(31231, 16384), (8191, 4096), (5503, 4096), (1783, 1024), (191, 128), (127, 64), (73, 64)] 1277696670286795764981738281919904764395520 639144672779785651133349240454789547958445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d180 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (5503, 4096), (1783, 1024), (191, 128), (127, 64), (73, 64), (61, 32)] 5362136845793765833365983609368780650577920 2682377490503643337699696400872521560003245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d181 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (5503, 4096), (1783, 1024), (191, 128), (127, 64), (73, 64), (61, 32)] 40909857527113081614425534129095311360 20465072292907228431153316911235296595 → False := by
    refine chunk_sound C [(2682377490503643337699696400872521560003245,131073,5362136845793765833365983609368780650577920,131072,3,[],[(131071, 65536), (8191, 4096), (5503, 4096), (1783, 1024), (191, 128), (127, 64), (73, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d180
  have d182 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1783, 1024), (191, 128), (127, 64), (73, 64), (43, 32), (61, 32)] 7432750277455138374713941520547840 3718893747575364061630622735096365 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d183 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6277, 4096), (1951, 1024), (223, 128), (191, 128), (127, 64)] 51057061538182329716658324965488066560 25542995401255256858767763482836776185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d184 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (16381, 8192), (5503, 4096), (1951, 1024), (223, 128), (191, 128), (127, 64), (73, 64)] 96114691915253843673798998256671591779081912320 48080196346581769004761287647220193685238400465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d185 : ∀ X, Inv P X 262145 262144 3 [] [(170371, 131072), (262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (127, 64), (73, 64)] 4089359004123258872821725977389185011184228569195867013120 2045625705633611574504608524136731626596539786006168021255 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d186 : ∀ X, Inv P X 262145 262144 3 [] [(223087, 131072), (262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (223, 128), (127, 64)] 5354676364143460048717237602680009072940783597332704788480 2678580872288626029790924522507299061357521357747257487235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d187 : ∀ X, Inv P X 262145 262144 3 [] [(149503, 131072), (262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (223, 128), (191, 128), (127, 64)] 3588474212619700975056578079282938017468169112348618915840 1795065943554606307547425842332402746776519992412324501715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d188 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (223, 128), (191, 128), (127, 64), (73, 64)] 24002529782612511872970476236642083271806567799848960 12006889116302725079412626116749515038337157063151405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d189 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (388111, 262144), (499423, 262144), (149503, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (223, 128)] 1391295314613135283564502631713324285836501333403309705412034512814080 695967148659277129285637010378823638718142763785163533648338097367715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d190 : ∀ X, Inv P X 262145 262144 3 [] [(149503, 131072), (131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (223, 128), (191, 128), (127, 64)] 13690613984173563114457094979561935422522315316920320 6848495269388184042437844433588833535320989933319565 → False := by
    refine chunk_sound C [(695967148659277129285637010378823638718142763785163533648338097367715,524289,1391295314613135283564502631713324285836501333403309705412034512814080,524288,3,[],[(524287, 262144), (388111, 262144), (499423, 262144), (149503, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (223, 128)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d189
  have d191 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (223, 128), (191, 128), (127, 64), (73, 64)] 91573563143284213897000046684783921651074990080 45808413673225179711697052457735520593707082355 → False := by
    refine chunk_sound C [(2045625705633611574504608524136731626596539786006168021255,262145,4089359004123258872821725977389185011184228569195867013120,262144,3,[],[(170371, 131072), (262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (127, 64), (73, 64)]), (2678580872288626029790924522507299061357521357747257487235,262145,5354676364143460048717237602680009072940783597332704788480,262144,3,[],[(223087, 131072), (262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (223, 128), (127, 64)]), (1795065943554606307547425842332402746776519992412324501715,262145,3588474212619700975056578079282938017468169112348618915840,262144,3,[],[(149503, 131072), (262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (223, 128), (191, 128), (127, 64)]), (12006889116302725079412626116749515038337157063151405,262145,24002529782612511872970476236642083271806567799848960,262144,3,[],[(262111, 131072), (131071, 65536), (15607, 8192), (5503, 4096), (223, 128), (191, 128), (127, 64), (73, 64)]), (6848495269388184042437844433588833535320989933319565,262145,13690613984173563114457094979561935422522315316920320,262144,3,[],[(149503, 131072), (131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (223, 128), (191, 128), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d185
    · exact d186
    · exact d187
    · exact d188
    · exact d190
  have d192 : ∀ X, Inv P X 131073 131072 3 [] [(15607, 8192), (8191, 4096), (5503, 4096), (223, 128), (191, 128), (127, 64), (73, 64)] 698650841852449141670227406957885144432640 349493127184695163016205357842204000837005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d193 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (223, 128), (191, 128), (127, 64), (73, 64)] 44762355321146152080357983531386798080 22393357287415593196399395004946754715 → False := by
    refine chunk_sound C [(48080196346581769004761287647220193685238400465,131073,96114691915253843673798998256671591779081912320,131072,3,[],[(131071, 65536), (16381, 8192), (5503, 4096), (1951, 1024), (223, 128), (191, 128), (127, 64), (73, 64)]), (45808413673225179711697052457735520593707082355,131073,91573563143284213897000046684783921651074990080,131072,3,[],[(131071, 65536), (15607, 8192), (8191, 4096), (5503, 4096), (223, 128), (191, 128), (127, 64), (73, 64)]), (349493127184695163016205357842204000837005,131073,698650841852449141670227406957885144432640,131072,3,[],[(15607, 8192), (8191, 4096), (5503, 4096), (223, 128), (191, 128), (127, 64), (73, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d184
    · exact d191
    · exact d192
  have d194 : ∀ X, Inv P X 1025 1024 2 [] [(223, 128), (191, 128), (127, 64), (73, 64), (43, 32), (61, 32)] 508586406448100025858785280 254639340729932923084371205 → False := by
    refine chunk_sound C [(639144672779785651133349240454789547958445,131073,1277696670286795764981738281919904764395520,131072,3,[],[(31231, 16384), (8191, 4096), (5503, 4096), (1783, 1024), (191, 128), (127, 64), (73, 64)]), (20465072292907228431153316911235296595,65537,40909857527113081614425534129095311360,65536,3,[],[(8191, 4096), (5503, 4096), (1783, 1024), (191, 128), (127, 64), (73, 64), (61, 32)]), (3718893747575364061630622735096365,8193,7432750277455138374713941520547840,8192,2,[],[(8191, 4096), (1783, 1024), (191, 128), (127, 64), (73, 64), (43, 32), (61, 32)]), (25542995401255256858767763482836776185,8193,51057061538182329716658324965488066560,8192,2,[],[(8191, 4096), (6277, 4096), (1951, 1024), (223, 128), (191, 128), (127, 64)]), (22393357287415593196399395004946754715,8193,44762355321146152080357983531386798080,8192,2,[],[(8191, 4096), (5503, 4096), (1951, 1024), (223, 128), (191, 128), (127, 64), (73, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d179
    · exact d181
    · exact d182
    · exact d183
    · exact d193
  have d195 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (18541, 16384), (8191, 4096), (487, 256), (257, 256), (223, 128)] 6639868738917535614991981845111792079994880 3321474413144729798652971114916507245975545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d196 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (487, 256), (257, 256), (223, 128), (127, 64), (73, 64)] 2732077351144174321310912080773120 1366756488866006144681230560006595 → False := by
    refine chunk_sound C [(3321474413144729798652971114916507245975545,131073,6639868738917535614991981845111792079994880,131072,3,[],[(131071, 65536), (18541, 16384), (8191, 4096), (487, 256), (257, 256), (223, 128)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d195
  have d197 : ∀ X, Inv P X 131073 131072 3 [] [(15583, 8192), (16381, 8192), (1783, 1024), (1531, 1024), (127, 64), (73, 64), (43, 32)] 2837291688794292265583402297409184768577702461440 1419301984276009621299829769447641329540722691595 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d198 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (228223, 131072), (131071, 65536), (18541, 16384), (16381, 8192), (1531, 1024), (487, 256), (43, 32)] 52944735111751626983637088539307303559802890579051936959514542080 26484513836023840272081077377053155699412023765319141999980449615 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d199 : ∀ X, Inv P X 8388609 8388608 4 [] [(524287, 262144), (131071, 65536), (50221, 32768), (16381, 8192), (1783, 1024), (1531, 1024), (487, 256), (127, 64)] 15779026177299326734944966349775842572314379509788048301374832640 7893121819281128000585859681659680818073600248064357720561196455 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d200 : ∀ X, Inv P X 16385 16384 2 [] [(16381, 8192), (1783, 1024), (1531, 1024), (487, 256), (127, 64), (73, 64), (43, 32)] 182064405081769267555403124833751589359452160 91080150438042072855023408165798712028538965 → False := by
    refine chunk_sound C [(26484513836023840272081077377053155699412023765319141999980449615,524289,52944735111751626983637088539307303559802890579051936959514542080,524288,3,[],[(524287, 262144), (228223, 131072), (131071, 65536), (18541, 16384), (16381, 8192), (1531, 1024), (487, 256), (43, 32)]), (7893121819281128000585859681659680818073600248064357720561196455,8388609,15779026177299326734944966349775842572314379509788048301374832640,8388608,4,[],[(524287, 262144), (131071, 65536), (50221, 32768), (16381, 8192), (1783, 1024), (1531, 1024), (487, 256), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d198
    · exact d199
  have d201 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (18541, 16384), (15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (43, 32)] 220685340381720706729532068857590650272076178161686062039040 110393437188480866881216262626750269011113624812104120274715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d202 : ∀ X, Inv P X 131073 131072 3 [] [(18541, 16384), (15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (43, 32)] 3211394365378083700918535306956482967828577648640 1606451260024509760608030264045462297235488640795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d203 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (25111, 16384), (15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (127, 64)] 570070139752124599509044194311691522174701580194938880 285170778047635490017086623613805389600144762642404095 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d204 : ∀ X, Inv P X 32769 32768 3 [] [(15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (127, 64), (73, 64), (43, 32)] 173195683603607145988487504420045462616145920 86643183216898212642685414165657855414243495 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d205 : ∀ X, Inv P X 16385 16384 2 [] [(15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (127, 64), (73, 64), (43, 32)] 173195683603607145988487504420045462616145920 86643183216898212642685414165657855414243495 → False := by
    refine chunk_sound C [(110393437188480866881216262626750269011113624812104120274715,524289,220685340381720706729532068857590650272076178161686062039040,524288,3,[],[(524287, 262144), (131071, 65536), (18541, 16384), (15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (43, 32)]), (1606451260024509760608030264045462297235488640795,131073,3211394365378083700918535306956482967828577648640,131072,3,[],[(18541, 16384), (15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (43, 32)]), (285170778047635490017086623613805389600144762642404095,131073,570070139752124599509044194311691522174701580194938880,131072,3,[],[(131071, 65536), (25111, 16384), (15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (127, 64)]), (86643183216898212642685414165657855414243495,32769,173195683603607145988487504420045462616145920,32768,3,[],[(15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (127, 64), (73, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d201
    · exact d202
    · exact d203
    · exact d204
  have d206 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (48991, 32768), (9343, 8192), (8191, 4096), (1783, 1024), (487, 256), (127, 64), (43, 32)] 2667387067163563189833063671048984389893794930224005120 1334304870794721505187978664816405592420828318960226215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d207 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (9343, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (487, 256), (127, 64), (43, 32)] 13611339949193558080059314128066747580695802019840 6808889570668315419011169242992950496443809807545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d208 : ∀ X, Inv P X 4097 4096 2 [] [(1783, 1024), (1531, 1024), (487, 256), (127, 64), (73, 64), (43, 32)] 1356651130720190608190951685504368640 678807141945919035829409012725449415 → False := by
    refine chunk_sound C [(1419301984276009621299829769447641329540722691595,131073,2837291688794292265583402297409184768577702461440,131072,3,[],[(15583, 8192), (16381, 8192), (1783, 1024), (1531, 1024), (127, 64), (73, 64), (43, 32)]), (91080150438042072855023408165798712028538965,16385,182064405081769267555403124833751589359452160,16384,2,[],[(16381, 8192), (1783, 1024), (1531, 1024), (487, 256), (127, 64), (73, 64), (43, 32)]), (86643183216898212642685414165657855414243495,16385,173195683603607145988487504420045462616145920,16384,2,[],[(15583, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (127, 64), (73, 64), (43, 32)]), (1334304870794721505187978664816405592420828318960226215,524289,2667387067163563189833063671048984389893794930224005120,524288,3,[],[(524287, 262144), (48991, 32768), (9343, 8192), (8191, 4096), (1783, 1024), (487, 256), (127, 64), (43, 32)]), (6808889570668315419011169242992950496443809807545,131073,13611339949193558080059314128066747580695802019840,131072,3,[],[(131071, 65536), (9343, 8192), (8191, 4096), (1783, 1024), (1531, 1024), (487, 256), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d197
    · exact d200
    · exact d205
    · exact d206
    · exact d207
  have d209 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (217201, 131072), (262111, 131072), (131071, 65536), (5503, 4096), (6121, 4096), (127, 64), (73, 64)] 2514610818421613098041382584216534582821102706492970254140061914234880 1257882217452343661087656955531182893309407340193709619012777332767555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d210 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (5503, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64), (73, 64)] 22081930675463326450723628666184728400293069568894440570880 11046102475837867900717692505475956337354491174243681066765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d211 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (149503, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64)] 6603480016278112889705327367563236516159869192188238427041300480 3303260448175973850430729461556415133643477602259393867485050515 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d212 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64), (73, 64)] 84246164523041014721659552657584270847168651450122240 42142842062476843401145669222108024223914643697684115 → False := by
    refine chunk_sound C [(1257882217452343661087656955531182893309407340193709619012777332767555,524289,2514610818421613098041382584216534582821102706492970254140061914234880,524288,3,[],[(524287, 262144), (217201, 131072), (262111, 131072), (131071, 65536), (5503, 4096), (6121, 4096), (127, 64), (73, 64)]), (11046102475837867900717692505475956337354491174243681066765,262145,22081930675463326450723628666184728400293069568894440570880,262144,3,[],[(262111, 131072), (131071, 65536), (5503, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64), (73, 64)]), (3303260448175973850430729461556415133643477602259393867485050515,524289,6603480016278112889705327367563236516159869192188238427041300480,524288,3,[],[(524287, 262144), (149503, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d209
    · exact d210
    · exact d211
  have d213 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64), (73, 64)] 642747226890876882336880131970094839837407313920 321526821817769326556947526318621390116155699565 → False := by
    refine chunk_sound C [(42142842062476843401145669222108024223914643697684115,131073,84246164523041014721659552657584270847168651450122240,131072,3,[],[(131071, 65536), (8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64), (73, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d212
  have d214 : ∀ X, Inv P X 8388609 8388608 4 [] [(4194271, 2097152), (1048573, 524288), (149503, 131072), (24481, 16384), (16381, 8192), (487, 256), (223, 128), (127, 64), (43, 32)] 25906951325546098680914549380734013628842617309469779085729806091465178281103201402880 12959400902066060122909054620414937411035511094312136363807486483348158996156956957915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d215 : ∀ X, Inv P X 65537 65536 3 [] [(24481, 16384), (16381, 8192), (487, 256), (223, 128), (127, 64), (73, 64), (43, 32)] 573360772642728689995244454358704700230869883289432227840 286816516635790775490163087648877907598217700452212336855 → False := by
    refine chunk_sound C [(12959400902066060122909054620414937411035511094312136363807486483348158996156956957915,8388609,25906951325546098680914549380734013628842617309469779085729806091465178281103201402880,8388608,4,[],[(4194271, 2097152), (1048573, 524288), (149503, 131072), (24481, 16384), (16381, 8192), (487, 256), (223, 128), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d214
  have d216 : ∀ X, Inv P X 16385 16384 2 [] [(12241, 8192), (16381, 8192), (487, 256), (223, 128), (127, 64), (73, 64), (43, 32)] 23419686816548022628675943728400649466173918931845120 11715882383717608573594342046847674016511486477358455 → False := by
    refine chunk_sound C [(286816516635790775490163087648877907598217700452212336855,65537,573360772642728689995244454358704700230869883289432227840,65536,3,[],[(24481, 16384), (16381, 8192), (487, 256), (223, 128), (127, 64), (73, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d215
  have d217 : ∀ X, Inv P X 8388609 8388608 4 [] [(1048573, 524288), (262111, 131072), (131071, 65536), (24481, 16384), (15583, 8192), (223, 128), (127, 64), (73, 64), (43, 32)] 10301627160706862768515409309898383264459631002524021553019797135320407280189440 5153169617865331310227141406476580354635825165034133510102851981957630186168215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d218 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (24481, 16384), (15583, 8192), (223, 128), (127, 64), (73, 64), (43, 32)] 9824415978945561084401682008039855331583303612834212514347863989876162560 4914459573024797806377945461571660108200216069872229697029059476028497955 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d219 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (24481, 16384), (15583, 8192), (8191, 4096), (223, 128), (127, 64), (73, 64), (43, 32)] 71490761146468283480722947051680952034648177103266645813493760 35761969647801986765041669051467306381925265655423385586149315 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d220 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (24481, 16384), (15583, 8192), (8191, 4096), (223, 128), (127, 64), (73, 64), (43, 32)] 71490761146468283480722947051680952034648177103266645813493760 35761969647801986765041669051467306381925265655423385586149315 → False := by
    refine chunk_sound C [(5153169617865331310227141406476580354635825165034133510102851981957630186168215,8388609,10301627160706862768515409309898383264459631002524021553019797135320407280189440,8388608,4,[],[(1048573, 524288), (262111, 131072), (131071, 65536), (24481, 16384), (15583, 8192), (223, 128), (127, 64), (73, 64), (43, 32)]), (4914459573024797806377945461571660108200216069872229697029059476028497955,1048577,9824415978945561084401682008039855331583303612834212514347863989876162560,1048576,3,[],[(524287, 262144), (262111, 131072), (131071, 65536), (24481, 16384), (15583, 8192), (223, 128), (127, 64), (73, 64), (43, 32)]), (35761969647801986765041669051467306381925265655423385586149315,262145,71490761146468283480722947051680952034648177103266645813493760,262144,3,[],[(131071, 65536), (24481, 16384), (15583, 8192), (8191, 4096), (223, 128), (127, 64), (73, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d217
    · exact d218
    · exact d219
  have d221 : ∀ X, Inv P X 131073 131072 3 [] [(24481, 16384), (15583, 8192), (8191, 4096), (223, 128), (127, 64), (73, 64), (43, 32)] 545431222125765102239402367032477966572938362909444014080 272844257294153449390343165547430830480619402121166280765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d222 : ∀ X, Inv P X 33554433 33554432 4 [] [(6267367, 4194304), (1994623, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (25111, 16384), (223, 128), (127, 64)] 324254861313835465050129623198505809475394213597206008889849108869354542116242353480768670845961848750080 162201568835701755385244097301540291822220467211586217927002103209466220683149459822029068319974563449755 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d223 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (25111, 16384), (15583, 8192), (12241, 8192), (8191, 4096), (223, 128), (127, 64)] 73330446610167124204228194034875094661142268745087493246812160 36682276860665646405659954722086333505842299982571652933041765 → False := by
    refine chunk_sound C [(162201568835701755385244097301540291822220467211586217927002103209466220683149459822029068319974563449755,33554433,324254861313835465050129623198505809475394213597206008889849108869354542116242353480768670845961848750080,33554432,4,[],[(6267367, 4194304), (1994623, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (25111, 16384), (223, 128), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d222
  have d224 : ∀ X, Inv P X 16385 16384 2 [] [(15583, 8192), (12241, 8192), (8191, 4096), (223, 128), (127, 64), (73, 64), (43, 32)] 22278867009466755258532896292479289542232593861181440 11145143470207648763953399189062163738434680042529565 → False := by
    refine chunk_sound C [(35761969647801986765041669051467306381925265655423385586149315,131073,71490761146468283480722947051680952034648177103266645813493760,131072,3,[],[(131071, 65536), (24481, 16384), (15583, 8192), (8191, 4096), (223, 128), (127, 64), (73, 64), (43, 32)]), (272844257294153449390343165547430830480619402121166280765,131073,545431222125765102239402367032477966572938362909444014080,131072,3,[],[(24481, 16384), (15583, 8192), (8191, 4096), (223, 128), (127, 64), (73, 64), (43, 32)]), (36682276860665646405659954722086333505842299982571652933041765,131073,73330446610167124204228194034875094661142268745087493246812160,131072,3,[],[(131071, 65536), (25111, 16384), (15583, 8192), (12241, 8192), (8191, 4096), (223, 128), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d220
    · exact d221
    · exact d223
  have d225 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (391711, 262144), (131071, 65536), (9343, 8192), (8191, 4096), (487, 256), (223, 128), (127, 64), (43, 32)] 359578495886593593941225513246451162883277340626473897477696420577280 179871522762039949190378785929471810102375819915933217200352279349155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d226 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (9343, 8192), (12241, 8192), (8191, 4096), (487, 256), (223, 128), (127, 64), (43, 32)] 917966505714896643302287173347896318936558850958035233737277440 459194464189261851697753665149745118473506794335449393048324605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d227 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (9343, 8192), (12241, 8192), (8191, 4096), (487, 256), (223, 128), (127, 64), (43, 32)] 1750882159642976080517362925239365232346646978298254458880 875845604009372446194076269580869101224151646589462246915 → False := by
    refine chunk_sound C [(179871522762039949190378785929471810102375819915933217200352279349155,2097153,359578495886593593941225513246451162883277340626473897477696420577280,2097152,3,[],[(524287, 262144), (391711, 262144), (131071, 65536), (9343, 8192), (8191, 4096), (487, 256), (223, 128), (127, 64), (43, 32)]), (459194464189261851697753665149745118473506794335449393048324605,524289,917966505714896643302287173347896318936558850958035233737277440,524288,3,[],[(524287, 262144), (131071, 65536), (9343, 8192), (12241, 8192), (8191, 4096), (487, 256), (223, 128), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d225
    · exact d226
  have d228 : ∀ X, Inv P X 131073 131072 3 [] [(9343, 8192), (12241, 8192), (8191, 4096), (487, 256), (223, 128), (127, 64), (43, 32)] 13358170773643311161173728372492715700886894060503040 6682222642761346493076853534198023218134840251386365 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d229 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64), (73, 64), (43, 32)] 116778202560115712633880837930613161307668480 58427552574553757324540709852557039817582355 → False := by
    refine chunk_sound C [(11715882383717608573594342046847674016511486477358455,16385,23419686816548022628675943728400649466173918931845120,16384,2,[],[(12241, 8192), (16381, 8192), (487, 256), (223, 128), (127, 64), (73, 64), (43, 32)]), (11145143470207648763953399189062163738434680042529565,16385,22278867009466755258532896292479289542232593861181440,16384,2,[],[(15583, 8192), (12241, 8192), (8191, 4096), (223, 128), (127, 64), (73, 64), (43, 32)]), (875845604009372446194076269580869101224151646589462246915,131073,1750882159642976080517362925239365232346646978298254458880,131072,3,[],[(131071, 65536), (9343, 8192), (12241, 8192), (8191, 4096), (487, 256), (223, 128), (127, 64), (43, 32)]), (6682222642761346493076853534198023218134840251386365,131073,13358170773643311161173728372492715700886894060503040,131072,3,[],[(9343, 8192), (12241, 8192), (8191, 4096), (487, 256), (223, 128), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d216
    · exact d224
    · exact d227
    · exact d228
  have d230 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (9343, 8192), (15583, 8192), (5503, 4096), (3061, 2048), (223, 128), (127, 64)] 1101502266463243919553763642617183886593191471562606741766314582343680 551003593469154985062618156194534061519806577375710198410113897793915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d231 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (9343, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (3061, 2048), (223, 128), (127, 64)] 1050602668385312308816234703692680883165585199802571745824604160 525542629688629930804912557520345865379753652188150853987005445 → False := by
    refine chunk_sound C [(551003593469154985062618156194534061519806577375710198410113897793915,1048577,1101502266463243919553763642617183886593191471562606741766314582343680,1048576,3,[],[(1048447, 524288), (524287, 262144), (131071, 65536), (9343, 8192), (15583, 8192), (5503, 4096), (3061, 2048), (223, 128), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d230
  have d232 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (487, 256), (223, 128), (127, 64), (73, 64), (43, 32)] 2328512198579161234462272455725547520 1165355390631776875307807620837128805 → False := by
    refine chunk_sound C [(321526821817769326556947526318621390116155699565,65537,642747226890876882336880131970094839837407313920,65536,3,[],[(8191, 4096), (5503, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64), (73, 64)]), (58427552574553757324540709852557039817582355,8193,116778202560115712633880837930613161307668480,8192,2,[],[(8191, 4096), (6121, 4096), (487, 256), (223, 128), (127, 64), (73, 64), (43, 32)]), (525542629688629930804912557520345865379753652188150853987005445,524289,1050602668385312308816234703692680883165585199802571745824604160,524288,3,[],[(524287, 262144), (131071, 65536), (9343, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (3061, 2048), (223, 128), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d213
    · exact d229
    · exact d231
  have d233 : ∀ X, Inv P X 257 256 2 [547] [(223, 128), (127, 64), (73, 64), (43, 32), (61, 32)] 2648887533583854301347840 1333190265601743052797755 → False := by
    refine chunk_sound C [(1366756488866006144681230560006595,8193,2732077351144174321310912080773120,8192,2,[],[(8191, 4096), (487, 256), (257, 256), (223, 128), (127, 64), (73, 64)]), (678807141945919035829409012725449415,4097,1356651130720190608190951685504368640,4096,2,[],[(1783, 1024), (1531, 1024), (487, 256), (127, 64), (73, 64), (43, 32)]), (1165355390631776875307807620837128805,4097,2328512198579161234462272455725547520,4096,2,[],[(3061, 2048), (487, 256), (223, 128), (127, 64), (73, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d196
    · exact d208
    · exact d232
  have d234 : ∀ X, Inv P X 65 64 1 [137, 547] [(37, 32), (43, 32), (61, 32), (7, 4)] 1248457640934113280 644852948367247235 → False := by
    refine chunk_sound C [(254639340729932923084371205,1025,508586406448100025858785280,1024,2,[],[(223, 128), (191, 128), (127, 64), (73, 64), (43, 32), (61, 32)]), (1333190265601743052797755,257,2648887533583854301347840,256,2,[547],[(223, 128), (127, 64), (73, 64), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d194
    · exact d233
  have d235 : ∀ X, Inv P X 33 32 1 [137, 547] [(31, 16), (11, 8), (7, 4), (19, 16)] 12043309547520 6644475052985 → False := by
    refine chunk_sound C [(26438970883057136635,65,52435220919232757760,64,1,[137, 547],[(37, 32), (43, 32), (61, 32), (41, 32)]), (30308088573260620045,65,59925966764837437440,64,1,[137, 547],[(37, 32), (43, 32), (61, 32), (47, 32), (7, 4)]), (4606332609224577187495,129,9155141245105487216640,128,2,[137, 547],[(127, 64), (73, 64), (43, 32), (47, 32), (31, 16), (7, 4)]), (644852948367247235,65,1248457640934113280,64,1,[137, 547],[(37, 32), (43, 32), (61, 32), (7, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d147
    · exact d158
    · exact d178
    · exact d234
  have d236 : ∀ X, Inv P X 9 8 1 [17, 19, 23, 137, 547] [(7, 4), (19, 16)] 31362785280 19485264085 → False := by
    refine chunk_sound C [(4059774257373835,513,8093104015933440,512,2,[547],[(47, 32), (31, 16), (13, 8), (11, 8), (19, 16)]), (5269068717017105,129,10453592687247360,128,2,[137, 547],[(61, 32), (13, 8), (11, 8), (19, 16)]), (3714261554618615,1025,7418678681272320,1024,2,[],[(43, 32), (31, 16), (13, 8), (19, 16)]), (1129912916185258205,129,2244487513752207360,128,2,[137, 547],[(127, 64), (103, 64), (31, 16), (11, 8), (19, 16)]), (8896952095946915,129,17535058701189120,128,2,[137, 547],[(103, 64), (31, 16), (11, 8), (19, 16)]), (216998130049131966535,513,433013437268502773760,512,2,[547],[(151, 128), (131, 128), (127, 64), (31, 16), (13, 8)]), (2786392764155,33,5268947927040,32,1,[137, 547],[(13, 8), (11, 8), (19, 16)]), (6644475052985,33,12043309547520,32,1,[137, 547],[(31, 16), (11, 8), (7, 4), (19, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d9
    · exact d59
    · exact d71
    · exact d137
    · exact d140
    · exact d141
    · exact d146
    · exact d235
  have d237 : ∀ X, Inv P X 3 2 1 [5, 17, 19, 23, 137, 547] [(19, 16)] 3920348160 2783609155 → False := by
    refine chunk_sound C [(19485264085,9,31362785280,8,1,[17, 19, 23, 137, 547],[(7, 4), (19, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d236
  exact d237

theorem bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hcls : padicValNat 2 n % 8 = 4)
    (hd19 : 19 ∣ n) : padicValNat 2 n ≤ 63 := by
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
  have h19P : 19 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, hd19, hn0⟩⟩, by decide⟩
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h19P
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 17 ∣ 2 ^ m + 1 := dvd17 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h17P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h5P := S1 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) 19 h19P (by norm_num)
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
      excludes := by
        intro p hp
        simp only [isBad, Bool.or_eq_false_iff, beq_false_iff]
        exact (fun e => h3P (e ▸ hp))
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc17 := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.Corollary1052.With19

/- Saevarl’s certificate for the case where 19 does not divide n and 47 divides n. -/

namespace OMA.Corollary1052.With47

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.Corollary1052.Residue (dvd17 dvd257)

open OMA.Corollary1052.Core

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := or (Nat.beq v 3) (Nat.beq v 19)

abbrev Ctx (P : Finset ℕ) (m : ℕ) := OMA.Corollary1052.Core.Ctx isBad P m

/-- A candidate that needs no attention: certainly not prime, known not to be a simple prime, or one of the listed
members. -/
def dead (fu : ℕ) (F : List ℕ) (v : ℕ) : Bool := or (comp fu v) (or (isBad v) (memB v F))

/-- The first member of the list that is not dead, with the members after it. -/
noncomputable def firstLive (fu : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ) :=
  List.rec (motive := fun _ => Option (ℕ × List ℕ)) none
    (fun v r prev => cond (dead fu F v) prev (some (v, r)))
/-- The search with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
noncomputable def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool)
    (fun _ _ _ _ _ _ _ _ => false) (fun _ prev N PN fu F OQ S Pi l =>
    or (upOkA Pi S) (or (lowOkA OQ S Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (prev (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (prev N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (prev N PN fu F OQ S Pi r))))
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl

theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl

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

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false :=
  C.excludes p hp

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

def x0 : List ℕ := [17,23,47,137,547]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d0 : ∀ X, Inv P X 4097 4096 2 [] [(751, 512), (823, 512), (487, 256), (43, 32), (5, 4)] 34715842235720039377127079936 17376109038383139424845800335 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6007, 4096), (5113, 4096), (487, 256), (103, 64), (43, 32)] 34720949686947527161725903933731054750269440 17370980033251109079901589059812924508074235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d2 : ∀ X, Inv P X 1025 1024 2 [] [(751, 512), (487, 256), (103, 64), (43, 32), (5, 4)] 42130876499660241962532864 21113133703989233809047145 → False := by
    refine chunk_sound C [(17370980033251109079901589059812924508074235,8193,34720949686947527161725903933731054750269440,8192,2,[],[(8191, 4096), (6007, 4096), (5113, 4096), (487, 256), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d1
  have d3 : ∀ X, Inv P X 257 256 2 [547] [(103, 64), (43, 32), (61, 32), (5, 4), (47, 32)] 114805536328425406464 57727639544233243585 → False := by
    refine chunk_sound C [(17376109038383139424845800335,4097,34715842235720039377127079936,4096,2,[],[(751, 512), (823, 512), (487, 256), (43, 32), (5, 4)]), (21113133703989233809047145,1025,42130876499660241962532864,1024,2,[],[(751, 512), (487, 256), (103, 64), (43, 32), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d0
    · exact d2
  have d4 : ∀ X, Inv P X 65537 65536 3 [] [(15583, 8192), (8191, 4096), (79, 64), (43, 32), (13, 8), (47, 32)] 5501842890962374270065227857920 2752267388131776164018443529455 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d5 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (487, 256), (79, 64), (43, 32), (13, 8), (47, 32)] 353044333352308410553466880 176619867043045380479910385 → False := by
    refine chunk_sound C [(2752267388131776164018443529455,65537,5501842890962374270065227857920,65536,3,[],[(15583, 8192), (8191, 4096), (79, 64), (43, 32), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d4
  have d6 : ∀ X, Inv P X 33554433 33554432 4 [] [(33554167, 16777216), (1048573, 524288), (499423, 262144), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)] 8262330866002082364665088000737862823195319614599402096967009602100241388011520 4133054505392575729721577573170542647357741534263474227024923688586244843130345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d7 : ∀ X, Inv P X 16777217 16777216 4 [] [(4194271, 2097152), (1048573, 524288), (499423, 262144), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)] 246238585501571142060953143011558588584146077309960482315252447985008640 123175595609110955718900057127645059624270855368380154602703255562453535 → False := by
    refine chunk_sound C [(4133054505392575729721577573170542647357741534263474227024923688586244843130345,33554433,8262330866002082364665088000737862823195319614599402096967009602100241388011520,33554432,4,[],[(33554167, 16777216), (1048573, 524288), (499423, 262144), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d6
  have d8 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (15607, 8192), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)] 213826292223246885015366310732361891095762698240 106962583541306255343047683717655849676270934645 → False := by
    refine chunk_sound C [(123175595609110955718900057127645059624270855368380154602703255562453535,16777217,246238585501571142060953143011558588584146077309960482315252447985008640,16777216,4,[],[(4194271, 2097152), (1048573, 524288), (499423, 262144), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d7
  have d9 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (751, 512), (79, 64), (43, 32), (13, 8)] 129633466152800744500101120 64874029318836478893056905 → False := by
    refine chunk_sound C [(106962583541306255343047683717655849676270934645,262145,213826292223246885015366310732361891095762698240,262144,3,[],[(131071, 65536), (15607, 8192), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d8
  have d10 : ∀ X, Inv P X 4097 4096 2 [] [(1663, 1024), (751, 512), (79, 64), (43, 32), (61, 32)] 110507217048289159245987840 55297545236916998666916265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X 513 512 2 [547] [(79, 64), (43, 32), (61, 32), (13, 8), (47, 32)] 88311951021865697280 44276539067907050905 → False := by
    refine chunk_sound C [(64874029318836478893056905,4097,129633466152800744500101120,4096,2,[],[(1951, 1024), (751, 512), (79, 64), (43, 32), (13, 8)]), (55297545236916998666916265,4097,110507217048289159245987840,4096,2,[],[(1663, 1024), (751, 512), (79, 64), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d9
    · exact d10
  have d12 : ∀ X, Inv P X 65 64 1 [137, 547] [(43, 32), (61, 32), (13, 8), (5, 4), (47, 32)] 1103899387773321216 560462519846924695 → False := by
    refine chunk_sound C [(57727639544233243585,257,114805536328425406464,256,2,[547],[(103, 64), (43, 32), (61, 32), (5, 4), (47, 32)]), (176619867043045380479910385,8193,353044333352308410553466880,8192,2,[],[(8191, 4096), (487, 256), (79, 64), (43, 32), (13, 8), (47, 32)]), (44276539067907050905,513,88311951021865697280,512,2,[547],[(79, 64), (43, 32), (61, 32), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d3
    · exact d5
    · exact d11
  have d13 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (258421, 131072), (16381, 8192), (127, 64), (61, 32), (11, 8), (47, 32)] 63248565020767084407961958849749349376007864320 31638790465451395578975681652088281655811687745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d14 : ∀ X, Inv P X 262145 262144 3 [] [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (11, 8), (47, 32)] 466821957959123484515745672588165120 233519407631688654675059153272414435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d15 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (55261, 32768), (823, 512), (127, 64), (61, 32), (47, 32)] 1494927405179253921908363799543264505366178860892160 747807424513473349548929760101851671428529751167085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d16 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 5703391699652262856749648240230376729665863680 2853018089715705748896191919079518491892861235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d17 : ∀ X, Inv P X 65537 65536 3 [] [(27631, 16384), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)] 787402291681510201693266049624965120 393893825301946719817261428732683185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d18 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (39877, 32768), (31231, 16384), (8191, 4096), (823, 512), (11, 8), (47, 32)] 4651868671586243946159500683836900295751761920 2327006259451111842868115078913922665636602395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d19 : ∀ X, Inv P X 32769 32768 3 [] [(31231, 16384), (8191, 4096), (823, 512), (157, 128), (127, 64), (11, 8), (47, 32)] 889987998472673951190072570276741120 445213638956429300662766156879969185 → False := by
    refine chunk_sound C [(2327006259451111842868115078913922665636602395,262145,4651868671586243946159500683836900295751761920,262144,3,[],[(131071, 65536), (39877, 32768), (31231, 16384), (8191, 4096), (823, 512), (11, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d18
  have d20 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (11, 8), (47, 32)] 28496029664212152638001811292160 14255503792911828012640202263135 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d21 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (11, 8), (47, 32)] 28496029664212152638001811292160 14255503792911828012640202263135 → False := by
    refine chunk_sound C [(31638790465451395578975681652088281655811687745,524289,63248565020767084407961958849749349376007864320,524288,3,[],[(524287, 262144), (258421, 131072), (16381, 8192), (127, 64), (61, 32), (11, 8), (47, 32)]), (233519407631688654675059153272414435,262145,466821957959123484515745672588165120,262144,3,[],[(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (11, 8), (47, 32)]), (747807424513473349548929760101851671428529751167085,262145,1494927405179253921908363799543264505366178860892160,262144,3,[],[(262111, 131072), (131071, 65536), (55261, 32768), (823, 512), (127, 64), (61, 32), (47, 32)]), (2853018089715705748896191919079518491892861235,262145,5703391699652262856749648240230376729665863680,262144,3,[],[(131071, 65536), (55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)]), (393893825301946719817261428732683185,65537,787402291681510201693266049624965120,65536,3,[],[(27631, 16384), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)]), (445213638956429300662766156879969185,32769,889987998472673951190072570276741120,32768,3,[],[(31231, 16384), (8191, 4096), (823, 512), (157, 128), (127, 64), (11, 8), (47, 32)]), (14255503792911828012640202263135,32769,28496029664212152638001811292160,32768,3,[],[(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (11, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d13
    · exact d14
    · exact d15
    · exact d16
    · exact d17
    · exact d19
    · exact d20
  have d22 : ∀ X, Inv P X 65537 65536 3 [] [(52321, 32768), (751, 512), (157, 128), (61, 32), (11, 8)] 4345505633475894212008346273772994560 2173782672550359836957832776518127545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d23 : ∀ X, Inv P X 16385 16384 2 [] [(751, 512), (157, 128), (127, 64), (103, 64), (61, 32), (11, 8)] 3174570962478124938339287040 1588128888829734267731659945 → False := by
    refine chunk_sound C [(2173782672550359836957832776518127545,65537,4345505633475894212008346273772994560,65536,3,[],[(52321, 32768), (751, 512), (157, 128), (61, 32), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d22
  have d24 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1033, 1024), (157, 128), (127, 64), (103, 64), (61, 32)] 35758367321353599305453729218560 17892995647725295670786547919585 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d25 : ∀ X, Inv P X 4097 4096 2 [] [(1033, 1024), (157, 128), (127, 64), (103, 64), (61, 32)] 4365035073407421790216519680 2184470229242497334975771935 → False := by
    refine chunk_sound C [(17892995647725295670786547919585,8193,35758367321353599305453729218560,8192,2,[],[(8191, 4096), (1033, 1024), (157, 128), (127, 64), (103, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d24
  have d26 : ∀ X, Inv P X 513 512 2 [547] [(157, 128), (127, 64), (103, 64), (61, 32), (11, 8), (47, 32)] 4221503939465591673323520 2114685604300578252638695 → False := by
    refine chunk_sound C [(14255503792911828012640202263135,8193,28496029664212152638001811292160,8192,2,[],[(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (11, 8), (47, 32)]), (1588128888829734267731659945,16385,3174570962478124938339287040,16384,2,[],[(751, 512), (157, 128), (127, 64), (103, 64), (61, 32), (11, 8)]), (2184470229242497334975771935,4097,4365035073407421790216519680,4096,2,[],[(1033, 1024), (157, 128), (127, 64), (103, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d21
    · exact d23
    · exact d25
  have d27 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32), (47, 32)] 285909691499906539669676064444593370149588828160 143020378337804763866600186175304104828626982865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d28 : ∀ X, Inv P X 1048577 1048576 3 [] [(770047, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32)] 209965330172329307287377632931419466338999992320 105030754442362663354085861035649783096617710235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d29 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32), (47, 32)] 272665249662786355249773563377113460899840 136395251773414692030597951859626468380005 → False := by
    refine chunk_sound C [(143020378337804763866600186175304104828626982865,1048577,285909691499906539669676064444593370149588828160,1048576,3,[],[(1048573, 524288), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32), (47, 32)]), (105030754442362663354085861035649783096617710235,1048577,209965330172329307287377632931419466338999992320,1048576,3,[],[(770047, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d27
    · exact d28
  have d30 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (991, 512), (127, 64), (79, 64), (103, 64), (43, 32), (47, 32)] 2465430119651635179691935006720 1233289529380548311564832744805 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d31 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (991, 512), (127, 64), (79, 64), (103, 64), (43, 32), (47, 32)] 2465430119651635179691935006720 1233289529380548311564832744805 → False := by
    refine chunk_sound C [(136395251773414692030597951859626468380005,524289,272665249662786355249773563377113460899840,524288,3,[],[(524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32), (47, 32)]), (1233289529380548311564832744805,262145,2465430119651635179691935006720,262144,3,[],[(131071, 65536), (991, 512), (127, 64), (79, 64), (103, 64), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d29
    · exact d30
  have d32 : ∀ X, Inv P X 513 512 2 [547] [(127, 64), (79, 64), (103, 64), (43, 32), (31, 16), (47, 32)] 18961430516178647777280 9494777172906428408005 → False := by
    refine chunk_sound C [(1233289529380548311564832744805,131073,2465430119651635179691935006720,131072,3,[],[(131071, 65536), (991, 512), (127, 64), (79, 64), (103, 64), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d31
  have d33 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (6007, 4096), (991, 512), (157, 128), (103, 64), (43, 32)] 13749521335468315176138624329286942720 6877942563179673738570473462924652535 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d34 : ∀ X, Inv P X 513 512 2 [547] [(157, 128), (103, 64), (43, 32), (31, 16), (47, 32)] 23405515793408018350080 11737637922411883937455 → False := by
    refine chunk_sound C [(6877942563179673738570473462924652535,262145,13749521335468315176138624329286942720,262144,3,[],[(131071, 65536), (6007, 4096), (991, 512), (157, 128), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d33
  have d35 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)] 4888545392642934488898949532369132181258240 2445399150861531817562568519759369001245415 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d36 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)] 9324160371099347093389414849031700480 4664237623403845255675934211146507545 → False := by
    refine chunk_sound C [(2445399150861531817562568519759369001245415,524289,4888545392642934488898949532369132181258240,524288,3,[],[(524287, 262144), (131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d35
  have d37 : ∀ X, Inv P X 33554433 33554432 4 [] [(2069503, 1048576), (2029567, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (13, 8)] 3056870659288736675854676808218056538291476865906632515735122221329285120 1529134231296237211723099050968560198379992994850969723404569399819169785 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d38 : ∀ X, Inv P X 1048577 1048576 3 [] [(941503, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (127, 64), (43, 32), (13, 8)] 653476946522886431664438232555825922009775389856883707740160 326888163251877204838725297295405678756254242548051517039635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d39 : ∀ X, Inv P X 1048577 1048576 3 [] [(699007, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (13, 8), (47, 32)] 485165876549722357870912540002360867391120033173603688120320 242693984331653674308741293322028328417830861208924291023315 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d40 : ∀ X, Inv P X 8388609 8388608 4 [] [(2029567, 1048576), (770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (43, 32), (13, 8)] 1084749617401098280355030757640884349040489359491726111039616450560 542622893335076257611188599408386149224756638745285782337604460205 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d41 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)] 694077716635177791771928990801766027557796238631895040 347198217373579483908946968087627632366815870526224045 → False := by
    refine chunk_sound C [(1529134231296237211723099050968560198379992994850969723404569399819169785,33554433,3056870659288736675854676808218056538291476865906632515735122221329285120,33554432,4,[],[(2069503, 1048576), (2029567, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (13, 8)]), (326888163251877204838725297295405678756254242548051517039635,1048577,653476946522886431664438232555825922009775389856883707740160,1048576,3,[],[(941503, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (127, 64), (43, 32), (13, 8)]), (242693984331653674308741293322028328417830861208924291023315,1048577,485165876549722357870912540002360867391120033173603688120320,1048576,3,[],[(699007, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (13, 8), (47, 32)]), (542622893335076257611188599408386149224756638745285782337604460205,8388609,1084749617401098280355030757640884349040489359491726111039616450560,8388608,4,[],[(2029567, 1048576), (770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d37
    · exact d38
    · exact d39
    · exact d40
  have d42 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)] 1324014857512996005074050670902339137918279352320 662312683722284082302973303411400215494640372145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d43 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)] 2525357928300849924228764859966924930416640 1263263601276179043735536649604892388128335 → False := by
    refine chunk_sound C [(347198217373579483908946968087627632366815870526224045,524289,694077716635177791771928990801766027557796238631895040,524288,3,[],[(524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)]), (662312683722284082302973303411400215494640372145,524289,1324014857512996005074050670902339137918279352320,524288,3,[],[(524287, 262144), (262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d41
    · exact d42
  have d44 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (318007, 262144), (340903, 262144), (131071, 65536), (8191, 4096), (13, 8), (47, 32)] 547615959929770437596515673245734079922139353862635520 273933614350792895325418112457564766502490564621278095 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d45 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)] 5051332474335383366934938770076681486991360 2526840474922014269919893874775954521155695 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d46 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)] 9634652088804976209516408481744158720 4819574917787422289547316402611459985 → False := by
    refine chunk_sound C [(273933614350792895325418112457564766502490564621278095,524289,547615959929770437596515673245734079922139353862635520,524288,3,[],[(524287, 262144), (318007, 262144), (340903, 262144), (131071, 65536), (8191, 4096), (13, 8), (47, 32)]), (2526840474922014269919893874775954521155695,524289,5051332474335383366934938770076681486991360,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d44
    · exact d45
  have d47 : ∀ X, Inv P X 262145 262144 3 [] [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)] 73506561956825074840670841077760 36770719059039927135272611047535 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d48 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)] 73506561956825074840670841077760 36770719059039927135272611047535 → False := by
    refine chunk_sound C [(1263263601276179043735536649604892388128335,262145,2525357928300849924228764859966924930416640,262144,3,[],[(262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)]), (4819574917787422289547316402611459985,262145,9634652088804976209516408481744158720,262144,3,[],[(131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)]), (36770719059039927135272611047535,262145,73506561956825074840670841077760,262144,3,[],[(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d43
    · exact d46
    · exact d47
  have d49 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (131071, 65536), (63487, 32768), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)] 2693708227610190372323156089950808976094739342295040 1347471122821815430586251844149116149593626917976535 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d50 : ∀ X, Inv P X 131073 131072 3 [] [(63487, 32768), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)] 19601699674673724098261133056108490915840 9805423878569603964160278117639251988055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d51 : ∀ X, Inv P X 262145 262144 3 [] [(253951, 131072), (262111, 131072), (131071, 65536), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)] 2693708227610190372323156089950808976094739342295040 1347483185428248255540760756106127971606837869052215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d52 : ∀ X, Inv P X 262145 262144 3 [] [(253951, 131072), (131071, 65536), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)] 10276935919035337460029132927721008485283921920 5140887583612470501202775755714670393866865065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d53 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (31, 16), (47, 32)] 40468025134810269106087500502933658664960 20243620161418818989501028764268187145815 → False := by
    refine chunk_sound C [(1347483185428248255540760756106127971606837869052215,262145,2693708227610190372323156089950808976094739342295040,262144,3,[],[(253951, 131072), (262111, 131072), (131071, 65536), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)]), (5140887583612470501202775755714670393866865065,262145,10276935919035337460029132927721008485283921920,262144,3,[],[(253951, 131072), (131071, 65536), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d51
    · exact d52
  have d54 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (31, 16), (47, 32)] 308746529654009011124324802421063680 154447743294999038608853436414372265 → False := by
    refine chunk_sound C [(1347471122821815430586251844149116149593626917976535,1048577,2693708227610190372323156089950808976094739342295040,1048576,3,[],[(1048447, 524288), (131071, 65536), (63487, 32768), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)]), (9805423878569603964160278117639251988055,131073,19601699674673724098261133056108490915840,131072,3,[],[(63487, 32768), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)]), (20243620161418818989501028764268187145815,131073,40468025134810269106087500502933658664960,131072,3,[],[(131071, 65536), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (31, 16), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d49
    · exact d50
    · exact d53
  have d55 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (40063, 32768), (63463, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)] 5174677468888335781173134070118846178634806683678801920 2588531930483904304115004845262580758218684017090837915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d56 : ∀ X, Inv P X 65537 65536 3 [] [(63463, 32768), (8191, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32)] 246353683993855213070312536092176137385410560 123236958181919534965563229661246996747730715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d57 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (40063, 32768), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)] 5342970269464812603502980104417429604083915485442211840 2672733760279816724408515550787762078153324202178212915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d58 : ∀ X, Inv P X 65537 65536 3 [] [(40063, 32768), (8191, 4096), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)] 155519885218861326995603829667164766926274560 77797177184221394029991643476018127581493715 → False := by
    refine chunk_sound C [(2672733760279816724408515550787762078153324202178212915,262145,5342970269464812603502980104417429604083915485442211840,262144,3,[],[(262111, 131072), (131071, 65536), (40063, 32768), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d57
  have d59 : ∀ X, Inv P X 32769 32768 3 [] [(8191, 4096), (7933, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32)] 3881786272435636157038833607906468823040 1941870982807612860494512230137985861805 → False := by
    refine chunk_sound C [(2588531930483904304115004845262580758218684017090837915,524289,5174677468888335781173134070118846178634806683678801920,524288,3,[],[(524287, 262144), (40063, 32768), (63463, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)]), (123236958181919534965563229661246996747730715,65537,246353683993855213070312536092176137385410560,65536,3,[],[(63463, 32768), (8191, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32)]), (77797177184221394029991643476018127581493715,65537,155519885218861326995603829667164766926274560,65536,3,[],[(40063, 32768), (8191, 4096), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d55
    · exact d56
    · exact d58
  have d60 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5827, 4096), (5503, 4096), (1663, 1024), (313, 256), (127, 64)] 4452587820984184837287748259406995989827450038208430080 2227313558359847807668674153653319750958416940330369735 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d61 : ∀ X, Inv P X 4097 4096 2 [] [(1663, 1024), (313, 256), (127, 64), (43, 32), (31, 16), (47, 32)] 15051431852298481176422645760 7533274478878259706169880305 → False := by
    refine chunk_sound C [(2227313558359847807668674153653319750958416940330369735,2097153,4452587820984184837287748259406995989827450038208430080,2097152,3,[],[(524287, 262144), (131071, 65536), (16381, 8192), (5827, 4096), (5503, 4096), (1663, 1024), (313, 256), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d60
  have d62 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (52813, 32768), (7933, 4096), (2503, 2048), (43, 32), (47, 32)] 430421787212385144974429319730909576558280965053480960 215309943608465198339398759167112618743256807035763555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d63 : ∀ X, Inv P X 16385 16384 2 [] [(7933, 4096), (3301, 2048), (2503, 2048), (43, 32), (47, 32)] 2354505708550857130103312297788849520640 1177870570581557212809098537145200197255 → False := by
    refine chunk_sound C [(215309943608465198339398759167112618743256807035763555,262145,430421787212385144974429319730909576558280965053480960,262144,3,[],[(131071, 65536), (52813, 32768), (7933, 4096), (2503, 2048), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d62
  have d64 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)] 2736807559251953418280326587390021919712255171771760640 1369030598869622579260463858883217693067252402057178745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d65 : ∀ X, Inv P X 134217729 134217728 4 [] [(82018303, 67108864), (33554167, 16777216), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (43, 32), (47, 32)] 739199647554099935715572259229883790936975494844112235633050819911455420794235533687605166080 369768826347526638260161153447423041860171152390781515705882470341411216754308163076333919035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d66 : ∀ X, Inv P X 67108865 67108864 4 [] [(33554167, 16777216), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 9012618056014666381245487095537647193204281508236408248981237406609327361782993387520 4508369629977916493348577980788300897424946141482365414289082161836623427264865051845 → False := by
    refine chunk_sound C [(369768826347526638260161153447423041860171152390781515705882470341411216754308163076333919035,134217729,739199647554099935715572259229883790936975494844112235633050819911455420794235533687605166080,134217728,4,[],[(82018303, 67108864), (33554167, 16777216), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d65
  have d67 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 61072938417629713474165979243975840629890781486475441026765946880 30550469963506340493650333815228221477783761588116202308960494145 → False := by
    refine chunk_sound C [(4508369629977916493348577980788300897424946141482365414289082161836623427264865051845,67108865,9012618056014666381245487095537647193204281508236408248981237406609327361782993387520,67108864,4,[],[(33554167, 16777216), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d66
  have d68 : ∀ X, Inv P X 65537 65536 3 [] [(52813, 32768), (8191, 4096), (3967, 2048), (2503, 2048), (43, 32), (47, 32)] 3390643017491060191694206262059723788113506467840 1696121448008942776133666577408083153612195373535 → False := by
    refine chunk_sound C [(30550469963506340493650333815228221477783761588116202308960494145,524289,61072938417629713474165979243975840629890781486475441026765946880,524288,3,[],[(524287, 262144), (262111, 131072), (131071, 65536), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d67
  have d69 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (126943, 65536), (20023, 16384), (8191, 4096), (3301, 2048), (43, 32), (47, 32)] 809972803719280353061921439390564405662369110546186240 405173992105689486203196071503751670828541295101858315 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d70 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)] 6380552083747797084241251570697034957637770280960 3191778925231714125262488451539286694252863845205 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d71 : ∀ X, Inv P X 16385 16384 2 [] [(8191, 4096), (3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)] 2431070174495666953592933494263455416320 1216177718849556930558341877947350915885 → False := by
    refine chunk_sound C [(1696121448008942776133666577408083153612195373535,65537,3390643017491060191694206262059723788113506467840,65536,3,[],[(52813, 32768), (8191, 4096), (3967, 2048), (2503, 2048), (43, 32), (47, 32)]), (405173992105689486203196071503751670828541295101858315,131073,809972803719280353061921439390564405662369110546186240,131072,3,[],[(131071, 65536), (126943, 65536), (20023, 16384), (8191, 4096), (3301, 2048), (43, 32), (47, 32)]), (3191778925231714125262488451539286694252863845205,131073,6380552083747797084241251570697034957637770280960,131072,3,[],[(131071, 65536), (20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d68
    · exact d69
    · exact d70
  have d72 : ∀ X, Inv P X 32769 32768 3 [] [(20023, 16384), (26407, 16384), (8191, 4096), (5503, 4096), (31, 16), (47, 32)] 1783161196650181060847041904965208450793807544320 892036382328185938072867490629179166401397124365 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d73 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (3301, 2048), (2503, 2048), (31, 16), (47, 32)] 3372129596881086419499875492042857512960 1687074864338066999965353000843022961965 → False := by
    refine chunk_sound C [(892036382328185938072867490629179166401397124365,32769,1783161196650181060847041904965208450793807544320,32768,3,[],[(20023, 16384), (26407, 16384), (8191, 4096), (5503, 4096), (31, 16), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d72
  have d74 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (16381, 8192), (5503, 4096), (7933, 4096), (2503, 2048), (127, 64), (13, 8), (47, 32)] 276139088445897766767581904435035424249529285906268160 138133172053194975279791339340260430671122812646529905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d75 : ∀ X, Inv P X 67108865 67108864 4 [] [(67108351, 33554432), (1281463, 1048576), (524287, 262144), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 609430024348431316412460614474943592489961085775982801006701954787563567841280 304854350118799364230707878543497015990768912851736879530597028135009625228035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d76 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 7086648016555563098336166210080554946834802833678981563951349760 3544947093790182831086566994220716418751700347782573663839401195 → False := by
    refine chunk_sound C [(304854350118799364230707878543497015990768912851736879530597028135009625228035,67108865,609430024348431316412460614474943592489961085775982801006701954787563567841280,67108864,4,[],[(67108351, 33554432), (1281463, 1048576), (524287, 262144), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d75
  have d77 : ∀ X, Inv P X 67108865 67108864 4 [] [(1281463, 1048576), (1015423, 524288), (1048447, 524288), (131071, 65536), (5503, 4096), (127, 64), (13, 8), (47, 32)] 18440456779150073805605872089080701399671933185165424226519473817058342338560 9224444400153326500266224832141734623718373334682998852627285380087362781955 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d78 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (160183, 131072), (131071, 65536), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 14171565894435209311150277692082476945684538576822396970294312960 7089035481793437217982169890517459839917762550915044641830578795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d79 : ∀ X, Inv P X 524289 524288 3 [] [(160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 13516708405600668141052563114319906133336644809110606315520 6761462889200347960347227747818878627072005118918786206485 → False := by
    refine chunk_sound C [(9224444400153326500266224832141734623718373334682998852627285380087362781955,67108865,18440456779150073805605872089080701399671933185165424226519473817058342338560,67108864,4,[],[(1281463, 1048576), (1015423, 524288), (1048447, 524288), (131071, 65536), (5503, 4096), (127, 64), (13, 8), (47, 32)]), (7089035481793437217982169890517459839917762550915044641830578795,1048577,14171565894435209311150277692082476945684538576822396970294312960,1048576,3,[],[(1048447, 524288), (160183, 131072), (131071, 65536), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d77
    · exact d78
  have d80 : ∀ X, Inv P X 2097153 2097152 3 [] [(1015423, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (13, 8), (47, 32)] 6172644982169994857757942121615817488280162225638090193098747264394896343040 3087734803578883327354487447248907089596980807246255470048580118162171717145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d81 : ∀ X, Inv P X 268435457 268435456 4 [] [(41007103, 33554432), (67108351, 33554432), (770047, 524288), (524287, 262144), (524221, 262144), (5503, 4096), (7933, 4096), (127, 64), (13, 8)] 12881823553157015679229965833024590698903438024850192152828132926654890435372546223914352640 6443856886123996539354921349598031718629664553633790021766236954478281901902642252285901465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d82 : ∀ X, Inv P X 2097153 2097152 3 [] [(1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (7933, 4096), (13, 8), (47, 32)] 8496833436641143357227578524630074022332992043552593029597578128717795819520 4250361954363081729019665428845003139048618644759211965920186360307453447015 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d83 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 6078884271171446467444084561341683364072704826395761960618172570664960 3040835990103516787934178610538570713482933523513112732377127677984615 → False := by
    refine chunk_sound C [(4250361954363081729019665428845003139048618644759211965920186360307453447015,2097153,8496833436641143357227578524630074022332992043552593029597578128717795819520,2097152,3,[],[(1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (7933, 4096), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d82
  have d84 : ∀ X, Inv P X 524289 524288 3 [] [(524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 11594551603644268927467507479365698555131349232474826737629265920 5799945430848975442713968895926411895551355504739031737153749145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d85 : ∀ X, Inv P X 1048577 1048576 3 [] [(1015423, 524288), (1048573, 524288), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (13, 8), (47, 32)] 12346820697212097523527582593311963646996659479354614621550270332064686407680 6176241215428455607871636134424466501074880548464536592382315474278334679385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d86 : ∀ X, Inv P X 1048577 1048576 3 [] [(770047, 524288), (1015423, 524288), (524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (13, 8)] 9067213743852871875325316020437938555068582321093277422571552001733542543360 4535684229154323023265647494647637461343376705010973016999507792038903142515 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d87 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 11596011367648527660884290551220062042555834792121967335629127680 5800675650352650481255383913537555178985453698942073538406755315 → False := by
    refine chunk_sound C [(6176241215428455607871636134424466501074880548464536592382315474278334679385,1048577,12346820697212097523527582593311963646996659479354614621550270332064686407680,1048576,3,[],[(1015423, 524288), (1048573, 524288), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (13, 8), (47, 32)]), (4535684229154323023265647494647637461343376705010973016999507792038903142515,1048577,9067213743852871875325316020437938555068582321093277422571552001733542543360,1048576,3,[],[(770047, 524288), (1015423, 524288), (524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d85
    · exact d86
  have d88 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 22117636428162627527016240217628597340690297683948454543360 11063931873864220324469963805201264153002942470330322015245 → False := by
    refine chunk_sound C [(3087734803578883327354487447248907089596980807246255470048580118162171717145,2097153,6172644982169994857757942121615817488280162225638090193098747264394896343040,2097152,3,[],[(1015423, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (13, 8), (47, 32)]), (6443856886123996539354921349598031718629664553633790021766236954478281901902642252285901465,268435457,12881823553157015679229965833024590698903438024850192152828132926654890435372546223914352640,268435456,4,[],[(41007103, 33554432), (67108351, 33554432), (770047, 524288), (524287, 262144), (524221, 262144), (5503, 4096), (7933, 4096), (127, 64), (13, 8)]), (3040835990103516787934178610538570713482933523513112732377127677984615,1048577,6078884271171446467444084561341683364072704826395761960618172570664960,1048576,3,[],[(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)]), (5799945430848975442713968895926411895551355504739031737153749145,524289,11594551603644268927467507479365698555131349232474826737629265920,524288,3,[],[(524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)]), (5800675650352650481255383913537555178985453698942073538406755315,524289,11596011367648527660884290551220062042555834792121967335629127680,524288,3,[],[(524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d80
    · exact d81
    · exact d83
    · exact d84
    · exact d87
  have d89 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 44240673329143754047446475366332186403353661000343240048640 22130607453913229438121192599843406720761256486534611437165 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d90 : ∀ X, Inv P X 524289 524288 3 [] [(131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 84382387789046772093670798046745655829150506973921280 42210864381365987404076760628898688544177628830267795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d91 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 7429046616312614295509820872298860229420640181818990584561625328517120 3716231900288787219458618095321618608218726801480883924059215561356895 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d92 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 27030116833563250181484752067723230258339955476422113361920 13521326604292272159627775878787482325003016179970565352885 → False := by
    refine chunk_sound C [(3716231900288787219458618095321618608218726801480883924059215561356895,524289,7429046616312614295509820872298860229420640181818990584561625328517120,524288,3,[],[(524287, 262144), (524221, 262144), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d91
  have d93 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (160183, 131072), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 54066833622402672564210252457279624533346579236442425262080 27046006315586078011814718696131992727237148932888080993045 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d94 : ∀ X, Inv P X 131073 131072 3 [] [(20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)] 643786527931570221661917099355664488442615562240 322045794884955386043264800214377616285659137645 → False := by
    refine chunk_sound C [(13521326604292272159627775878787482325003016179970565352885,262145,27030116833563250181484752067723230258339955476422113361920,262144,3,[],[(262111, 131072), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)]), (27046006315586078011814718696131992727237148932888080993045,524289,54066833622402672564210252457279624533346579236442425262080,524288,3,[],[(524287, 262144), (160183, 131072), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d92
    · exact d93
  have d95 : ∀ X, Inv P X 2049 2048 2 [] [(313, 256), (127, 64), (43, 32), (31, 16), (13, 8), (47, 32)] 9045331642006298783907840 4529930534502862120366735 → False := by
    refine chunk_sound C [(1177870570581557212809098537145200197255,16385,2354505708550857130103312297788849520640,16384,2,[],[(7933, 4096), (3301, 2048), (2503, 2048), (43, 32), (47, 32)]), (1369030598869622579260463858883217693067252402057178745,1048577,2736807559251953418280326587390021919712255171771760640,1048576,3,[],[(524287, 262144), (131071, 65536), (16381, 8192), (3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)]), (1216177718849556930558341877947350915885,16385,2431070174495666953592933494263455416320,16384,2,[],[(8191, 4096), (3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)]), (1687074864338066999965353000843022961965,8193,3372129596881086419499875492042857512960,8192,2,[],[(8191, 4096), (5503, 4096), (3301, 2048), (2503, 2048), (31, 16), (47, 32)]), (138133172053194975279791339340260430671122812646529905,524289,276139088445897766767581904435035424249529285906268160,524288,3,[],[(524287, 262144), (16381, 8192), (5503, 4096), (7933, 4096), (2503, 2048), (127, 64), (13, 8), (47, 32)]), (3544947093790182831086566994220716418751700347782573663839401195,1048577,7086648016555563098336166210080554946834802833678981563951349760,1048576,3,[],[(524287, 262144), (160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)]), (6761462889200347960347227747818878627072005118918786206485,524289,13516708405600668141052563114319906133336644809110606315520,524288,3,[],[(160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)]), (11063931873864220324469963805201264153002942470330322015245,262145,22117636428162627527016240217628597340690297683948454543360,262144,3,[],[(262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)]), (22130607453913229438121192599843406720761256486534611437165,524289,44240673329143754047446475366332186403353661000343240048640,524288,3,[],[(524287, 262144), (131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)]), (42210864381365987404076760628898688544177628830267795,524289,84382387789046772093670798046745655829150506973921280,524288,3,[],[(131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)]), (322045794884955386043264800214377616285659137645,131073,643786527931570221661917099355664488442615562240,131072,3,[],[(20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d63
    · exact d64
    · exact d71
    · exact d73
    · exact d74
    · exact d76
    · exact d79
    · exact d88
    · exact d89
    · exact d90
    · exact d94
  have d96 : ∀ X, Inv P X 1025 1024 2 [] [(313, 256), (127, 64), (43, 32), (31, 16), (13, 8), (47, 32)] 9045331642006298783907840 4529930534502862120366735 → False := by
    refine chunk_sound C [(154447743294999038608853436414372265,32769,308746529654009011124324802421063680,32768,3,[],[(8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (31, 16), (47, 32)]), (1941870982807612860494512230137985861805,32769,3881786272435636157038833607906468823040,32768,3,[],[(8191, 4096), (7933, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32)]), (7533274478878259706169880305,4097,15051431852298481176422645760,4096,2,[],[(1663, 1024), (313, 256), (127, 64), (43, 32), (31, 16), (47, 32)]), (4529930534502862120366735,2049,9045331642006298783907840,2048,2,[],[(313, 256), (127, 64), (43, 32), (31, 16), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d54
    · exact d59
    · exact d61
    · exact d95
  have d97 : ∀ X, Inv P X 257 256 2 [547] [(157, 128), (127, 64), (43, 32), (31, 16), (13, 8), (47, 32)] 28806788668809868738560 14472621515983585049095 → False := by
    refine chunk_sound C [(4664237623403845255675934211146507545,262145,9324160371099347093389414849031700480,262144,3,[],[(131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)]), (36770719059039927135272611047535,65537,73506561956825074840670841077760,65536,3,[],[(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8), (47, 32)]), (4529930534502862120366735,1025,9045331642006298783907840,1024,2,[],[(313, 256), (127, 64), (43, 32), (31, 16), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d36
    · exact d48
    · exact d96
  have d98 : ∀ X, Inv P X 33 32 1 [47, 137, 547] [(31, 16), (13, 8), (11, 8), (5, 4), (47, 32)] 404655200796672 213672329335465 → False := by
    refine chunk_sound C [(560462519846924695,65,1103899387773321216,64,1,[137, 547],[(43, 32), (61, 32), (13, 8), (5, 4), (47, 32)]), (2114685604300578252638695,513,4221503939465591673323520,512,2,[547],[(157, 128), (127, 64), (103, 64), (61, 32), (11, 8), (47, 32)]), (9494777172906428408005,513,18961430516178647777280,512,2,[547],[(127, 64), (79, 64), (103, 64), (43, 32), (31, 16), (47, 32)]), (11737637922411883937455,513,23405515793408018350080,512,2,[547],[(157, 128), (103, 64), (43, 32), (31, 16), (47, 32)]), (14472621515983585049095,257,28806788668809868738560,256,2,[547],[(157, 128), (127, 64), (43, 32), (31, 16), (13, 8), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d12
    · exact d26
    · exact d32
    · exact d34
    · exact d97
  have d99 : ∀ X, Inv P X 3 2 1 [17, 23, 47, 137, 547] [(47, 32)] 1568139264 1377154003 → False := by
    refine chunk_sound C [(213672329335465,33,404655200796672,32,1,[47, 137, 547],[(31, 16), (13, 8), (11, 8), (5, 4), (47, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d98
  exact d99

theorem bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hcls : padicValNat 2 n % 8 = 4)
    (hno19 : ¬ 19 ∣ n) (hd47 : 47 ∣ n) : padicValNat 2 n ≤ 63 := by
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
  have hn19 : 19 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := fun h19 => hno19 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp h19).1).2)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h47P hn19
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 17 ∣ 2 ^ m + 1 := dvd17 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h17P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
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
      excludes := by
        intro p hp
        simp only [isBad, Bool.or_eq_false_iff, beq_false_iff]
        exact ⟨(fun e => h3P (e ▸ hp)), (fun e => hn19 (e ▸ hp))⟩
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc17 := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.Corollary1052.With47

/- Saevarl’s certificate for the case where neither 19 nor 47 divides n. -/

namespace OMA.Corollary1052.Neither

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.Corollary1052.Residue (dvd17 dvd257)

open OMA.Corollary1052.Core

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := or (Nat.beq v 3) (or (Nat.beq v 19) (Nat.beq v 47))

abbrev Ctx (P : Finset ℕ) (m : ℕ) := OMA.Corollary1052.Core.Ctx isBad P m

/-- A candidate that needs no attention: certainly not prime, known not to be a simple prime, or one of the listed
members. -/
def dead (fu : ℕ) (F : List ℕ) (v : ℕ) : Bool := or (comp fu v) (or (isBad v) (memB v F))

/-- The first member of the list that is not dead, with the members after it. -/
noncomputable def firstLive (fu : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ) :=
  List.rec (motive := fun _ => Option (ℕ × List ℕ)) none
    (fun v r prev => cond (dead fu F v) prev (some (v, r)))
/-- The search with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
noncomputable def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool)
    (fun _ _ _ _ _ _ _ _ => false) (fun _ prev N PN fu F OQ S Pi l =>
    or (upOkA Pi S) (or (lowOkA OQ S Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (prev (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (prev N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (prev N PN fu F OQ S Pi r))))
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl

theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl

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

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false :=
  C.excludes p hp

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

def x0 : List ℕ := [17,23,137,547]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d0 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)] 236722818618279192940415729050350307369837469368320 118415903141573955169519269668704918784754878843815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (52321, 32768), (8191, 4096), (5503, 4096), (7933, 4096), (29, 16)] 37727546394130245504458424996671126133621947105280 18872564087683871808711419260046461120508996129245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d2 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)] 210277767620147790293514982690652160 105194714476900096283004926732570995 → False := by
    refine chunk_sound C [(118415903141573955169519269668704918784754878843815,524289,236722818618279192940415729050350307369837469368320,524288,3,[],[(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)]), (18872564087683871808711419260046461120508996129245,131073,37727546394130245504458424996671126133621947105280,131072,3,[],[(131071, 65536), (52321, 32768), (8191, 4096), (5503, 4096), (7933, 4096), (29, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d0
    · exact d1
  have d3 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (4987, 4096), (3967, 2048), (127, 64), (103, 64)] 24018682493793664602155023073280 12017007170110111493299944403435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d4 : ∀ X, Inv P X 4097 4096 2 [] [(3967, 2048), (127, 64), (103, 64), (43, 32), (29, 16)] 587804346001538081095680 294184662079901492955055 → False := by
    refine chunk_sound C [(105194714476900096283004926732570995,8193,210277767620147790293514982690652160,8192,2,[],[(8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)]), (12017007170110111493299944403435,8193,24018682493793664602155023073280,8192,2,[],[(8191, 4096), (4987, 4096), (3967, 2048), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d2
    · exact d3
  have d5 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (59, 32)] 10353679312062609084737130768445478501468370426954686901780480 5179207341528743925778280505747206979434878977952293584212585 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d6 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)] 768289964635831764332707968621946107231322767360 384320951403819904054385971344074745333755415145 → False := by
    refine chunk_sound C [(5179207341528743925778280505747206979434878977952293584212585,8388609,10353679312062609084737130768445478501468370426954686901780480,8388608,4,[],[(7995391, 4194304), (1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (59, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d5
  have d7 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)] 682461874996068263178473759047680 341411344910999645071077976773085 → False := by
    refine chunk_sound C [(384320951403819904054385971344074745333755415145,1048577,768289964635831764332707968621946107231322767360,1048576,3,[],[(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d6
  have d8 : ∀ X, Inv P X 262145 262144 3 [] [(210943, 131072), (131071, 65536), (15607, 8192), (191, 128), (127, 64), (79, 64), (43, 32)] 3961201663527571646073095892465045177630720 1981520419828612669359455598306863414827465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d9 : ∀ X, Inv P X 8193 8192 2 [] [(1951, 1024), (191, 128), (127, 64), (79, 64), (103, 64), (43, 32)] 9179152667160018674390138880 4592058274251712504077252415 → False := by
    refine chunk_sound C [(1981520419828612669359455598306863414827465,262145,3961201663527571646073095892465045177630720,262144,3,[],[(210943, 131072), (131071, 65536), (15607, 8192), (191, 128), (127, 64), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d8
  have d10 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (823, 512), (257, 256), (127, 64), (79, 64)] 170331671531685580781143123375996942638120960 85205955539538103705097577579915925093724305 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1951, 1024), (823, 512), (257, 256), (127, 64), (79, 64)] 83260348749520328107773798603816960 41652771890849608453497370041269065 → False := by
    refine chunk_sound C [(85205955539538103705097577579915925093724305,131073,170331671531685580781143123375996942638120960,131072,3,[],[(131071, 65536), (15607, 8192), (8191, 4096), (823, 512), (257, 256), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d10
  have d12 : ∀ X, Inv P X 513 512 2 [547] [(257, 256), (127, 64), (79, 64), (103, 64), (61, 32)] 6318896719516534371778560 3167013228503278258559455 → False := by
    refine chunk_sound C [(41652771890849608453497370041269065,8193,83260348749520328107773798603816960,8192,2,[],[(8191, 4096), (1951, 1024), (823, 512), (257, 256), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d11
  have d13 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (6121, 4096), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)] 17275864959106734159208545013917167533424640 8641955027539964792286678027169040344313815 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d14 : ∀ X, Inv P X 65537 65536 3 [] [(6121, 4096), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)] 131804389641622422479313240157449093120 65933387458247551268294878555660980265 → False := by
    refine chunk_sound C [(8641955027539964792286678027169040344313815,262145,17275864959106734159208545013917167533424640,262144,3,[],[(131071, 65536), (6121, 4096), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d13
  have d15 : ∀ X, Inv P X 65537 65536 3 [] [(16273, 8192), (15583, 8192), (16381, 8192), (5503, 4096), (1531, 1024), (127, 64)] 1317164157882337278034728679487027346703643867873280 658893501344331179171215109227360620970315089250855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d16 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (48991, 32768), (10111, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (127, 64), (103, 64)] 320812164442734234479118895505671490514747332613352980480 160481219890473687602132069817374173633497749395451944285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d17 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64), (79, 64), (103, 64)] 317029540745358024478097297301244477440 158619332773911505401690659280602441245 → False := by
    refine chunk_sound C [(658893501344331179171215109227360620970315089250855,65537,1317164157882337278034728679487027346703643867873280,65536,3,[],[(16273, 8192), (15583, 8192), (16381, 8192), (5503, 4096), (1531, 1024), (127, 64)]), (160481219890473687602132069817374173633497749395451944285,131073,320812164442734234479118895505671490514747332613352980480,131072,3,[],[(131071, 65536), (48991, 32768), (10111, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d15
    · exact d16
  have d18 : ∀ X, Inv P X 2049 2048 2 [] [(1531, 1024), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)] 7031230943044574304582846382080 3519003347457950992152373425565 → False := by
    refine chunk_sound C [(65933387458247551268294878555660980265,65537,131804389641622422479313240157449093120,65536,3,[],[(6121, 4096), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)]), (158619332773911505401690659280602441245,8193,317029540745358024478097297301244477440,8192,2,[],[(8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64), (79, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d14
    · exact d17
  have d19 : ∀ X, Inv P X 33554433 33554432 4 [] [(33554167, 16777216), (210943, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)] 1734937089373493642583054722339130861961746981369769754442470522880 867865218203659670631821927930908599509386571187936893870758962745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d20 : ∀ X, Inv P X 2097153 2097152 3 [] [(210943, 131072), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)] 12327660502125624578932046522478392986179539860193280 6166650483639019529623469375818321262686682284688785 → False := by
    refine chunk_sound C [(867865218203659670631821927930908599509386571187936893870758962745,33554433,1734937089373493642583054722339130861961746981369769754442470522880,33554432,4,[],[(33554167, 16777216), (210943, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d19
  have d21 : ∀ X, Inv P X 1048577 1048576 3 [] [(699007, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (3061, 2048), (1951, 1024), (631, 512), (103, 64)] 22454968387063741492166035956909230199155719383388621336781783040 11232626319929253134762846464542656066187641219921474912093418385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d22 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 30639622218875338759287416599557947616135555380674560 15326864044389482619132656161331071426168266285170065 → False := by
    refine chunk_sound C [(11232626319929253134762846464542656066187641219921474912093418385,1048577,22454968387063741492166035956909230199155719383388621336781783040,1048576,3,[],[(699007, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (3061, 2048), (1951, 1024), (631, 512), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d21
  have d23 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 58440441549063375013899644087901969177504645120 29233728939282268336107239281788546018055504495 → False := by
    refine chunk_sound C [(6166650483639019529623469375818321262686682284688785,2097153,12327660502125624578932046522478392986179539860193280,2097152,3,[],[(210943, 131072), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)]), (15326864044389482619132656161331071426168266285170065,524289,30639622218875338759287416599557947616135555380674560,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d20
    · exact d22
  have d24 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 445865185158259391890713837340560677928960 223037353337368817939187457803698346835345 → False := by
    refine chunk_sound C [(29233728939282268336107239281788546018055504495,131073,58440441549063375013899644087901969177504645120,131072,3,[],[(131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d23
  have d25 : ∀ X, Inv P X 16777217 16777216 4 [] [(4534471, 4194304), (4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (631, 512), (127, 64)] 6553128988571763358563472133926286459536022498932789169040522769544316171259100528640 3278062946326540854811484158253380778600419951824147684361329225207795900529994541145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d26 : ∀ X, Inv P X 4194305 4194304 3 [] [(4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)] 1445180163990815988843568145073183043039194530020868839644510489764699433861120 722920699311240683822100562172165348196166642553044816994381312662005314518495 → False := by
    refine chunk_sound C [(3278062946326540854811484158253380778600419951824147684361329225207795900529994541145,16777217,6553128988571763358563472133926286459536022498932789169040522769544316171259100528640,16777216,4,[],[(4534471, 4194304), (4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (631, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d25
  have d27 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (48991, 32768), (15607, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)] 1315909658211576196001186105080248858791345566786854668206080 658258603402820353327556083606203270365104775428098847237345 → False := by
    refine chunk_sound C [(722920699311240683822100562172165348196166642553044816994381312662005314518495,4194305,1445180163990815988843568145073183043039194530020868839644510489764699433861120,4194304,3,[],[(4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d26
  have d28 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (13183, 8192), (16381, 8192), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64)] 22688241872946689012772791126435962005702177780683243520 11349456415234704770430511728972431742301655813716750855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d29 : ∀ X, Inv P X 1073741825 1073741824 4 [] [(82706431, 67108864), (100335583, 67108864), (63926143, 33554432), (16777183, 8388608), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (127, 64)] 21702993456065270824392427980227925631217395048520449944198689585286546723543506743434047595527633085022689464156160 10856458551544259506125927713263102261705043336694275316497608880077147094151150007102362090398117063307299131438465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d30 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 777718897388920059718093235760540437565843997509218296988251669647320772771840 389037415770971653197479078140765929992068632692248894294916102717949743740735 → False := by
    refine chunk_sound C [(10856458551544259506125927713263102261705043336694275316497608880077147094151150007102362090398117063307299131438465,1073741825,21702993456065270824392427980227925631217395048520449944198689585286546723543506743434047595527633085022689464156160,1073741824,4,[],[(82706431, 67108864), (100335583, 67108864), (63926143, 33554432), (16777183, 8388608), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d29
  have d31 : ∀ X, Inv P X 2097153 2097152 3 [] [(1397761, 1048576), (1048573, 524288), (499423, 262144), (262111, 131072), (131071, 65536), (13183, 8192), (1531, 1024), (631, 512)] 2174401420620934498668228062812212943519394857438108480830053498121583752920810127360 1087698542631174043988594831742685455445117232121655840766333508669569087549469625855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d32 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 5665889266447230753781723582422599919759993452814465037762560 2834257658303466262035201831132687902529463536669254612009035 → False := by
    refine chunk_sound C [(389037415770971653197479078140765929992068632692248894294916102717949743740735,2097153,777718897388920059718093235760540437565843997509218296988251669647320772771840,2097152,3,[],[(524287, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)]), (1087698542631174043988594831742685455445117232121655840766333508669569087549469625855,2097153,2174401420620934498668228062812212943519394857438108480830053498121583752920810127360,2097152,3,[],[(1397761, 1048576), (1048573, 524288), (499423, 262144), (262111, 131072), (131071, 65536), (13183, 8192), (1531, 1024), (631, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d30
    · exact d31
  have d33 : ∀ X, Inv P X 33554433 33554432 4 [] [(16777183, 8388608), (1048447, 524288), (499423, 262144), (195967, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)] 19510645049843657702413558451899364663940614618966318684699863875876575263251297730560 9759783346812798703173481674002596072120709188509377909137251785140991798949692372395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d34 : ∀ X, Inv P X 262145 262144 3 [] [(195967, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64)] 4236101314579763293390217948816506154146038323163934060707840 2119029611594917317366506545858737138826647416134629292748395 → False := by
    refine chunk_sound C [(9759783346812798703173481674002596072120709188509377909137251785140991798949692372395,33554433,19510645049843657702413558451899364663940614618966318684699863875876575263251297730560,33554432,4,[],[(16777183, 8388608), (1048447, 524288), (499423, 262144), (195967, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d33
  have d35 : ∀ X, Inv P X 65537 65536 3 [] [(13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (631, 512), (127, 64)] 164919212337094739766241519487601263788852028375040 82498769052734472897837186219187715478613430592235 → False := by
    refine chunk_sound C [(2834257658303466262035201831132687902529463536669254612009035,262145,5665889266447230753781723582422599919759993452814465037762560,262144,3,[],[(262111, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)]), (2119029611594917317366506545858737138826647416134629292748395,262145,4236101314579763293390217948816506154146038323163934060707840,262144,3,[],[(195967, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d32
    · exact d34
  have d36 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (48991, 32768), (52321, 32768), (15607, 8192), (5503, 4096), (631, 512)] 28820488314124537591077243868182555568314058210971606270539548506193920 14416895742775304007788741088276160086177021292203881763228537375928795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d37 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64)] 801450679004265085880629967577546038968320 400971759364763346984432727962676250452435 → False := by
    refine chunk_sound C [(658258603402820353327556083606203270365104775428098847237345,262145,1315909658211576196001186105080248858791345566786854668206080,262144,3,[],[(131071, 65536), (48991, 32768), (15607, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)]), (11349456415234704770430511728972431742301655813716750855,131073,22688241872946689012772791126435962005702177780683243520,131072,3,[],[(131071, 65536), (13183, 8192), (16381, 8192), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64)]), (82498769052734472897837186219187715478613430592235,65537,164919212337094739766241519487601263788852028375040,65536,3,[],[(13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (631, 512), (127, 64)]), (14416895742775304007788741088276160086177021292203881763228537375928795,262145,28820488314124537591077243868182555568314058210971606270539548506193920,262144,3,[],[(262111, 131072), (131071, 65536), (48991, 32768), (52321, 32768), (15607, 8192), (5503, 4096), (631, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d27
    · exact d28
    · exact d35
    · exact d36
  have d38 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (31231, 16384), (13183, 8192), (16381, 8192), (5503, 4096), (6121, 4096), (631, 512), (127, 64)] 3567707614729382102110026741216863155845247331957374337473799509770240 1784672290567784301839093380851699785442087734793739461149525710898485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d39 : ∀ X, Inv P X 2097153 2097152 3 [] [(2096893, 1048576), (1048573, 524288), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)] 19271000174836809832961131032293384344073088612239782392534904553028557961961361249402880 9639909351645756693994204184344928444173840449398568685684358326611619545084456193742935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d40 : ∀ X, Inv P X 4194305 4194304 3 [] [(2795521, 2097152), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)] 71812709703830541673846790887718013607680146890601118201660078009308065427326758393132802375680 35922781529575311859503981339107571710381205880844409403337136760466824766974359747777543220195 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d41 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)] 8764531240975553580174308634539712839114260259881660069546482267222158868480 4384277244267436705150293563798412841836873115277378667386265717872110008415 → False := by
    refine chunk_sound C [(35922781529575311859503981339107571710381205880844409403337136760466824766974359747777543220195,4194305,71812709703830541673846790887718013607680146890601118201660078009308065427326758393132802375680,4194304,3,[],[(2795521, 2097152), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d40
  have d42 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)] 15944535808850001239814284713716593478094227925617279327818219520 7975950293779820682154745049872645595101321269956701151899584735 → False := by
    refine chunk_sound C [(9639909351645756693994204184344928444173840449398568685684358326611619545084456193742935,2097153,19271000174836809832961131032293384344073088612239782392534904553028557961961361249402880,2097152,3,[],[(2096893, 1048576), (1048573, 524288), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)]), (4384277244267436705150293563798412841836873115277378667386265717872110008415,1048577,8764531240975553580174308634539712839114260259881660069546482267222158868480,1048576,3,[],[(1048447, 524288), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d39
    · exact d41
  have d43 : ∀ X, Inv P X 16777217 16777216 4 [] [(6267367, 4194304), (4194271, 2097152), (1048573, 524288), (499711, 262144), (524221, 262144), (13183, 8192), (5503, 4096), (631, 512), (127, 64)] 49579295372688038591005597319780557768300892589592083724929132281862505087528508327166041535567821816183767695360 24800983920377417380308312039231325548820481251338721744574994483158326965442108337376218705958334116901672854085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d44 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (12241, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)] 42676805100985331314539271657561512026491241218440040837892014080 21348395309290824581782985078345798498653103019490241665991524855 → False := by
    refine chunk_sound C [(24800983920377417380308312039231325548820481251338721744574994483158326965442108337376218705958334116901672854085,16777217,49579295372688038591005597319780557768300892589592083724929132281862505087528508327166041535567821816183767695360,16777216,4,[],[(6267367, 4194304), (4194271, 2097152), (1048573, 524288), (499711, 262144), (524221, 262144), (13183, 8192), (5503, 4096), (631, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d43
  have d45 : ∀ X, Inv P X 65537 65536 3 [] [(13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)] 1242210137073768429975030875341678071074172036678942720 621403043265267171445405042182728247021757069706354455 → False := by
    refine chunk_sound C [(7975950293779820682154745049872645595101321269956701151899584735,262145,15944535808850001239814284713716593478094227925617279327818219520,262144,3,[],[(131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)]), (21348395309290824581782985078345798498653103019490241665991524855,262145,42676805100985331314539271657561512026491241218440040837892014080,262144,3,[],[(262111, 131072), (131071, 65536), (13183, 8192), (12241, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d42
    · exact d44
  have d46 : ∀ X, Inv P X 16385 16384 2 [] [(12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (103, 64), (61, 32)] 94221035882415687953203191394241358546281252782080 47136694475101810774892288719011472883392025313385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d47 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (6121, 4096), (631, 512), (127, 64), (103, 64), (61, 32)] 7696539444732534549354941299970704014563082240 3850722528804984133231949082510536139481416985 → False := by
    refine chunk_sound C [(1784672290567784301839093380851699785442087734793739461149525710898485,524289,3567707614729382102110026741216863155845247331957374337473799509770240,524288,3,[],[(524287, 262144), (131071, 65536), (31231, 16384), (13183, 8192), (16381, 8192), (5503, 4096), (6121, 4096), (631, 512), (127, 64)]), (621403043265267171445405042182728247021757069706354455,65537,1242210137073768429975030875341678071074172036678942720,65536,3,[],[(13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)]), (47136694475101810774892288719011472883392025313385,16385,94221035882415687953203191394241358546281252782080,16384,2,[],[(12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (103, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d38
    · exact d45
    · exact d46
  have d48 : ∀ X, Inv P X 1025 1024 2 [] [(631, 512), (383, 256), (127, 64), (103, 64), (43, 32), (61, 32)] 5943877546767553076039516160 2978138474599504928330113495 → False := by
    refine chunk_sound C [(223037353337368817939187457803698346835345,8193,445865185158259391890713837340560677928960,8192,2,[],[(8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)]), (400971759364763346984432727962676250452435,8193,801450679004265085880629967577546038968320,8192,2,[],[(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64)]), (3850722528804984133231949082510536139481416985,8193,7696539444732534549354941299970704014563082240,8192,2,[],[(8191, 4096), (5503, 4096), (6121, 4096), (631, 512), (127, 64), (103, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d24
    · exact d37
    · exact d47
  have d49 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64)] 27219448964915329758529867105231194731485346465739245128431697920 13615957445527433714647249813517224801254470050706341093218479485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d50 : ∀ X, Inv P X 33554433 33554432 4 [] [(1685503, 1048576), (1048573, 524288), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (127, 64), (79, 64)] 27712343860024064875599621010488147501297643061551084825480087314968984056202526720 13862508179460502375978360861905726005933948995124055075345355894866635828358213715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d51 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 15679939647297998106255143517270146365042771790818899631326707916472320 7843567074911457233982049894692744793905508289028841658701962783087985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d52 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 59883208353736204402940111192015574244702091445953479311360 29955459543294409825973507273904660506700579816186260283985 → False := by
    refine chunk_sound C [(13862508179460502375978360861905726005933948995124055075345355894866635828358213715,33554433,27712343860024064875599621010488147501297643061551084825480087314968984056202526720,33554432,4,[],[(1685503, 1048576), (1048573, 524288), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (127, 64), (79, 64)]), (7843567074911457233982049894692744793905508289028841658701962783087985,1048577,15679939647297998106255143517270146365042771790818899631326707916472320,1048576,3,[],[(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d50
    · exact d51
  have d53 : ∀ X, Inv P X 8388609 8388608 4 [] [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 382316310775123058569930063032438381770613116245127760015470331665338859520 191245593900333353181955828971608674100182006421156587249666257967821049645 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d54 : ∀ X, Inv P X 524289 524288 3 [] [(499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 729210492658849827899799467148663295308328850260024566679897940951040 364772717805960005077287495153625159693416022943839132478330109210835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d55 : ∀ X, Inv P X 524289 524288 3 [] [(391711, 262144), (131071, 65536), (15607, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 571939875737616501782626082999089344388367620685138765985047138795520 286101132836273859131096008822424407623733155588257189641284372984595 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d56 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 802698595291203238164176823529057561764630609969922542429802707830723051520 401533301695865519101168687569948965560757408087035291050160479425441001895 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d57 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 765514494247619374659467833008502558488605105571874319246712876564480 382933092589515006681622250019740128308431943304887014113619632992115 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d58 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 1460103024001349210089622179047589413621149264472721708768296960 730388303714406435180773603045164439149610696631591121110421645 → False := by
    refine chunk_sound C [(191245593900333353181955828971608674100182006421156587249666257967821049645,8388609,382316310775123058569930063032438381770613116245127760015470331665338859520,8388608,4,[],[(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (364772717805960005077287495153625159693416022943839132478330109210835,524289,729210492658849827899799467148663295308328850260024566679897940951040,524288,3,[],[(499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (286101132836273859131096008822424407623733155588257189641284372984595,524289,571939875737616501782626082999089344388367620685138765985047138795520,524288,3,[],[(391711, 262144), (131071, 65536), (15607, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (401533301695865519101168687569948965560757408087035291050160479425441001895,1048577,802698595291203238164176823529057561764630609969922542429802707830723051520,1048576,3,[],[(1048573, 524288), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (382933092589515006681622250019740128308431943304887014113619632992115,1048577,765514494247619374659467833008502558488605105571874319246712876564480,1048576,3,[],[(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d53
    · exact d54
    · exact d55
    · exact d56
    · exact d57
  have d59 : ∀ X, Inv P X 262145 262144 3 [] [(15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)] 11139702026377481156079270775204387005776590457708142919680 5572463044566734328575913840934794417907933079259264986995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d60 : ∀ X, Inv P X 65537 65536 3 [] [(24481, 16384), (15607, 8192), (8191, 4096), (823, 512), (127, 64), (79, 64), (43, 32)] 16647673361602581715488506111497607293091349504676520263680 8327908417925537091622425171840834023857158275645324836495 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d61 : ∀ X, Inv P X 65537 65536 3 [] [(10111, 8192), (12241, 8192), (8191, 4096), (1951, 1024), (823, 512), (127, 64), (43, 32)] 440551269543603919933005136022339315904212175798927360 220384713175006583284987474493409228810375654171161335 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d62 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)] 70961657670497795572005298849877852160 35514945532126992840689101925375506735 → False := by
    refine chunk_sound C [(13615957445527433714647249813517224801254470050706341093218479485,1048577,27219448964915329758529867105231194731485346465739245128431697920,1048576,3,[],[(524287, 262144), (131071, 65536), (16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64)]), (29955459543294409825973507273904660506700579816186260283985,262145,59883208353736204402940111192015574244702091445953479311360,262144,3,[],[(131071, 65536), (15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)]), (730388303714406435180773603045164439149610696631591121110421645,262145,1460103024001349210089622179047589413621149264472721708768296960,262144,3,[],[(131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (5572463044566734328575913840934794417907933079259264986995,262145,11139702026377481156079270775204387005776590457708142919680,262144,3,[],[(15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)]), (8327908417925537091622425171840834023857158275645324836495,65537,16647673361602581715488506111497607293091349504676520263680,65536,3,[],[(24481, 16384), (15607, 8192), (8191, 4096), (823, 512), (127, 64), (79, 64), (43, 32)]), (220384713175006583284987474493409228810375654171161335,65537,440551269543603919933005136022339315904212175798927360,65536,3,[],[(10111, 8192), (12241, 8192), (8191, 4096), (1951, 1024), (823, 512), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d49
    · exact d52
    · exact d58
    · exact d59
    · exact d60
    · exact d61
  have d63 : ∀ X, Inv P X 513 512 2 [547] [(383, 256), (127, 64), (79, 64), (103, 64), (43, 32), (61, 32)] 9404869536024609297530880 4719712321076869933962145 → False := by
    refine chunk_sound C [(2978138474599504928330113495,1025,5943877546767553076039516160,1024,2,[],[(631, 512), (383, 256), (127, 64), (103, 64), (43, 32), (61, 32)]), (35514945532126992840689101925375506735,4097,70961657670497795572005298849877852160,4096,2,[],[(3061, 2048), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d48
    · exact d62
  have d64 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (127, 64), (79, 64), (103, 64), (43, 32)] 11952021702031274315612160 6001305222883644015246905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d65 : ∀ X, Inv P X 129 128 2 [137, 547] [(127, 64), (79, 64), (103, 64), (43, 32), (61, 32)] 24491847750064086712320 12323008671218981550815 → False := by
    refine chunk_sound C [(4592058274251712504077252415,8193,9179152667160018674390138880,8192,2,[],[(1951, 1024), (191, 128), (127, 64), (79, 64), (103, 64), (43, 32)]), (3167013228503278258559455,513,6318896719516534371778560,512,2,[547],[(257, 256), (127, 64), (79, 64), (103, 64), (61, 32)]), (3519003347457950992152373425565,2049,7031230943044574304582846382080,2048,2,[],[(1531, 1024), (487, 256), (127, 64), (79, 64), (103, 64), (43, 32)]), (4719712321076869933962145,513,9404869536024609297530880,512,2,[547],[(383, 256), (127, 64), (79, 64), (103, 64), (43, 32), (61, 32)]), (6001305222883644015246905,513,11952021702031274315612160,512,2,[547],[(487, 256), (127, 64), (79, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d9
    · exact d12
    · exact d18
    · exact d63
    · exact d64
  have d66 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (40063, 32768), (13183, 8192), (8191, 4096), (257, 256), (61, 32)] 1389054845746078784499176932888072100260085760 694850547950597204197581529753296570117355285 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d67 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (313, 256), (257, 256), (103, 64), (61, 32)] 20063558659113875408171386798080 10037534993179966757792130939115 → False := by
    refine chunk_sound C [(694850547950597204197581529753296570117355285,131073,1389054845746078784499176932888072100260085760,131072,3,[],[(131071, 65536), (40063, 32768), (13183, 8192), (8191, 4096), (257, 256), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d66
  have d68 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (40063, 32768), (8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (103, 64)] 2581075579171542832595601800346218653348148879032320 1291144280639524449523634229849260457212192915084215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d69 : ∀ X, Inv P X 4097 4096 2 [] [(1951, 1024), (1531, 1024), (313, 256), (103, 64), (43, 32)] 10901044673322731887467630459617280 5454918384508855633804215681233335 → False := by
    refine chunk_sound C [(1291144280639524449523634229849260457212192915084215,131073,2581075579171542832595601800346218653348148879032320,131072,3,[],[(131071, 65536), (40063, 32768), (8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d68
  have d70 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32)] 12045293403662024175761143512951016830436138615693828423680 6025411396812854608233236343330926128735529629910306712235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d71 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 24104470982610031729798651048906203634165556591984640 12057792197515873391286636362479365330632164650988885 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d72 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 45975629773349822482678701494038016575175393280 22998457328745273850556348645835897763309341355 → False := by
    refine chunk_sound C [(6025411396812854608233236343330926128735529629910306712235,524289,12045293403662024175761143512951016830436138615693828423680,524288,3,[],[(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32)]), (12057792197515873391286636362479365330632164650988885,524289,24104470982610031729798651048906203634165556591984640,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d70
    · exact d71
  have d73 : ∀ X, Inv P X 4097 4096 2 [] [(2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)] 42818141890084205644837302615901470720 21421760867749340112235768638256720555 → False := by
    refine chunk_sound C [(22998457328745273850556348645835897763309341355,131073,45975629773349822482678701494038016575175393280,131072,3,[],[(131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d72
  have d74 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)] 405872039339572891670069502106918832197758943491448007324168355840 203029055884063882705944714809119988819617682945779489205546792005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d75 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (6121, 4096), (313, 256), (103, 64), (61, 32)] 4720143331339874704096585094122658321431265280 2361310702771575243534836715420470649391121605 → False := by
    refine chunk_sound C [(203029055884063882705944714809119988819617682945779489205546792005,524289,405872039339572891670069502106918832197758943491448007324168355840,524288,3,[],[(524287, 262144), (131071, 65536), (40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d74
  have d76 : ∀ X, Inv P X 32769 32768 3 [] [(13183, 8192), (12241, 8192), (16381, 8192), (313, 256), (43, 32), (61, 32)] 2267478889706753386682270891465324306167192716281118720 1134292820186314162948635071252046454170080514206757505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d77 : ∀ X, Inv P X 65537 65536 3 [] [(40063, 32768), (20983, 16384), (13183, 8192), (12241, 8192), (8191, 4096)] 116364073409452041233174453967346547735312786603776105512960 58209761578186513481543307137193869509257467648378031490045 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d78 : ∀ X, Inv P X 16385 16384 2 [] [(13183, 8192), (12241, 8192), (8191, 4096), (313, 256), (43, 32), (61, 32)] 138412824423559601189248619916086210851373014056960 69244418545040849944974975352667508343207405787605 → False := by
    refine chunk_sound C [(58209761578186513481543307137193869509257467648378031490045,65537,116364073409452041233174453967346547735312786603776105512960,65536,3,[],[(40063, 32768), (20983, 16384), (13183, 8192), (12241, 8192), (8191, 4096)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d77
  have d79 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (313, 256), (103, 64), (43, 32), (61, 32)] 857584180839366770366385373205424840376320 429095166776590086050306508344624868143035 → False := by
    refine chunk_sound C [(1134292820186314162948635071252046454170080514206757505,32769,2267478889706753386682270891465324306167192716281118720,32768,3,[],[(13183, 8192), (12241, 8192), (16381, 8192), (313, 256), (43, 32), (61, 32)]), (69244418545040849944974975352667508343207405787605,16385,138412824423559601189248619916086210851373014056960,16384,2,[],[(13183, 8192), (12241, 8192), (8191, 4096), (313, 256), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d76
    · exact d78
  have d80 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (313, 256), (103, 64), (43, 32), (61, 32)] 17099896920960146024296047370567680 8558434226028501842683087750002685 → False := by
    refine chunk_sound C [(2361310702771575243534836715420470649391121605,8193,4720143331339874704096585094122658321431265280,8192,2,[],[(8191, 4096), (5503, 4096), (6121, 4096), (313, 256), (103, 64), (61, 32)]), (429095166776590086050306508344624868143035,8193,857584180839366770366385373205424840376320,8192,2,[],[(8191, 4096), (6121, 4096), (313, 256), (103, 64), (43, 32), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d75
    · exact d79
  have d81 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (31231, 16384), (20023, 16384), (16381, 8192), (5503, 4096), (1531, 1024), (103, 64)] 846678399083076010824028921434073601678487083724620703989760 423536006130515532588173406963323697990723487647690768986245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d82 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)] 560394731123419152792502976465864242426251120455581960894792335360 280326194883226895338231787479976203059080506151238306812521404745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d83 : ∀ X, Inv P X 65537 65536 3 [] [(48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)] 8154816621731430536492596387191795546477822360692981760 4079321927617508580748657671785903614321247501497850185 → False := by
    refine chunk_sound C [(280326194883226895338231787479976203059080506151238306812521404745,524289,560394731123419152792502976465864242426251120455581960894792335360,524288,3,[],[(524287, 262144), (131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d82
  have d84 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)] 630508578012112426121606641212989720494080 315448361614617723378260524201415312563615 → False := by
    refine chunk_sound C [(423536006130515532588173406963323697990723487647690768986245,131073,846678399083076010824028921434073601678487083724620703989760,131072,3,[],[(131071, 65536), (31231, 16384), (20023, 16384), (16381, 8192), (5503, 4096), (1531, 1024), (103, 64)]), (4079321927617508580748657671785903614321247501497850185,65537,8154816621731430536492596387191795546477822360692981760,65536,3,[],[(48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d81
    · exact d83
  have d85 : ∀ X, Inv P X 513 512 2 [547] [(313, 256), (383, 256), (103, 64), (43, 32), (61, 32)] 3645268651728538409914859520 1826231363543609963975069035 → False := by
    refine chunk_sound C [(5454918384508855633804215681233335,4097,10901044673322731887467630459617280,4096,2,[],[(1951, 1024), (1531, 1024), (313, 256), (103, 64), (43, 32)]), (21421760867749340112235768638256720555,4097,42818141890084205644837302615901470720,4096,2,[],[(2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)]), (8558434226028501842683087750002685,4097,17099896920960146024296047370567680,4096,2,[],[(3061, 2048), (313, 256), (103, 64), (43, 32), (61, 32)]), (315448361614617723378260524201415312563615,8193,630508578012112426121606641212989720494080,8192,2,[],[(8191, 4096), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d69
    · exact d73
    · exact d80
    · exact d84
  have d86 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (12241, 8192), (5023, 4096), (823, 512), (487, 256), (43, 32)] 1080727333099153366085653224304801134327520493756743680 540614692712179700515848767733846549575134560541842685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d87 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (97927, 65536), (15583, 8192), (823, 512), (157, 128), (43, 32)] 704902704999145299624646760995129560054256390012152221416668329410560 352614657041051492086621187129676323022659368454726013077153927024395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d88 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (15583, 8192), (12241, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)] 27462203938270093952943808159088543596204970190601935912960 13737656821574585780067134940904476136890737672717633204035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d89 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (823, 512), (487, 256), (157, 128), (43, 32)] 1098232134158214811355311959205031189214658560 549462530157265441147121082591162913024270195 → False := by
    refine chunk_sound C [(352614657041051492086621187129676323022659368454726013077153927024395,262145,704902704999145299624646760995129560054256390012152221416668329410560,262144,3,[],[(262111, 131072), (131071, 65536), (97927, 65536), (15583, 8192), (823, 512), (157, 128), (43, 32)]), (13737656821574585780067134940904476136890737672717633204035,131073,27462203938270093952943808159088543596204970190601935912960,131072,3,[],[(131071, 65536), (15583, 8192), (12241, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d87
    · exact d88
  have d90 : ∀ X, Inv P X 1025 1024 2 [] [(823, 512), (487, 256), (383, 256), (157, 128), (43, 32)] 4668172828292566997094535004160 2338515516740071620355180972195 → False := by
    refine chunk_sound C [(540614692712179700515848767733846549575134560541842685,262145,1080727333099153366085653224304801134327520493756743680,262144,3,[],[(131071, 65536), (12241, 8192), (5023, 4096), (823, 512), (487, 256), (43, 32)]), (549462530157265441147121082591162913024270195,8193,1098232134158214811355311959205031189214658560,8192,2,[],[(8191, 4096), (6121, 4096), (823, 512), (487, 256), (157, 128), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d86
    · exact d89
  have d91 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (20023, 16384), (15583, 8192), (8191, 4096), (4937, 4096), (43, 32)] 15814679914249464317705141695033817442437946453503508480 7911039503707215183758370755700164447226919705686977155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d92 : ∀ X, Inv P X 262145 262144 3 [] [(160183, 131072), (131071, 65536), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)] 77449776483106520516142178808332743646825912359075147574432235520 38742727891118240833763289617593266901322126793383221573633091185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d93 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (823, 512), (43, 32)] 126732481480922041561748107000759826841362642587661096495465103360 63395585987707142600516469319197347913152107127101312810264155145 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d94 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)] 483505072186401391625519270391129848466924988507436120801280 241865415750224685726720623396947659247998394295170034108695 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d95 : ∀ X, Inv P X 131073 131072 3 [] [(20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)] 3688850953570567257885126269463576114402198703822602240 1845300758750789157988575835973996225312986047982925545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d96 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6143, 4096), (2503, 2048), (823, 512), (487, 256), (43, 32)] 481083902562402376989744917935662689157120 240693360438901836222544858385521914863155 → False := by
    refine chunk_sound C [(38742727891118240833763289617593266901322126793383221573633091185,262145,77449776483106520516142178808332743646825912359075147574432235520,262144,3,[],[(160183, 131072), (131071, 65536), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)]), (63395585987707142600516469319197347913152107127101312810264155145,262145,126732481480922041561748107000759826841362642587661096495465103360,262144,3,[],[(262111, 131072), (131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (823, 512), (43, 32)]), (241865415750224685726720623396947659247998394295170034108695,262145,483505072186401391625519270391129848466924988507436120801280,262144,3,[],[(131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)]), (1845300758750789157988575835973996225312986047982925545,131073,3688850953570567257885126269463576114402198703822602240,131072,3,[],[(20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d92
    · exact d93
    · exact d94
    · exact d95
  have d97 : ∀ X, Inv P X 32769 32768 3 [] [(20023, 16384), (15583, 8192), (8191, 4096), (5503, 4096), (823, 512)] 134486230095513857311387986993100016379834893598720 67276490130831245096416995376058677091945893250795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d98 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (5503, 4096), (2503, 2048), (823, 512), (487, 256)] 430970996045485462719979822317364492369920 215617053963092431179010964625675907128755 → False := by
    refine chunk_sound C [(67276490130831245096416995376058677091945893250795,32769,134486230095513857311387986993100016379834893598720,32768,3,[],[(20023, 16384), (15583, 8192), (8191, 4096), (5503, 4096), (823, 512)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d97
  have d99 : ∀ X, Inv P X 4097 4096 2 [] [(2503, 2048), (823, 512), (487, 256), (43, 32)] 9558278373130209783509272693309440 4783509811799804099685228787664435 → False := by
    refine chunk_sound C [(7911039503707215183758370755700164447226919705686977155,131073,15814679914249464317705141695033817442437946453503508480,131072,3,[],[(131071, 65536), (20023, 16384), (15583, 8192), (8191, 4096), (4937, 4096), (43, 32)]), (240693360438901836222544858385521914863155,8193,481083902562402376989744917935662689157120,8192,2,[],[(8191, 4096), (6143, 4096), (2503, 2048), (823, 512), (487, 256), (43, 32)]), (215617053963092431179010964625675907128755,8193,430970996045485462719979822317364492369920,8192,2,[],[(8191, 4096), (5503, 4096), (2503, 2048), (823, 512), (487, 256)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d91
    · exact d96
    · exact d98
  have d100 : ∀ X, Inv P X 513 512 2 [547] [(487, 256), (313, 256), (103, 64), (43, 32)] 4632528911571684229266800640 2322127086281300398057072115 → False := by
    refine chunk_sound C [(4783509811799804099685228787664435,4097,9558278373130209783509272693309440,4096,2,[],[(2503, 2048), (823, 512), (487, 256), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d99
  have d101 : ∀ X, Inv P X 257 256 2 [547] [(157, 128), (103, 64), (43, 32), (61, 32)] 30232124566485357035520 15233955601428189791165 → False := by
    refine chunk_sound C [(10037534993179966757792130939115,8193,20063558659113875408171386798080,8192,2,[],[(8191, 4096), (313, 256), (257, 256), (103, 64), (61, 32)]), (1826231363543609963975069035,513,3645268651728538409914859520,512,2,[547],[(313, 256), (383, 256), (103, 64), (43, 32), (61, 32)]), (2338515516740071620355180972195,1025,4668172828292566997094535004160,1024,2,[],[(823, 512), (487, 256), (383, 256), (157, 128), (43, 32)]), (2322127086281300398057072115,513,4632528911571684229266800640,512,2,[547],[(487, 256), (313, 256), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d67
    · exact d85
    · exact d90
    · exact d100
  have d102 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (249727, 131072), (131071, 65536), (107671, 65536), (16381, 8192), (191, 128), (127, 64), (13, 8)] 1085832201820396603488389794667034487203247184835554479964160 543164579084254379580439870619559472332934338315481914479695 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d103 : ∀ X, Inv P X 2097153 2097152 3 [] [(776221, 524288), (524287, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d104 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (388111, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)] 1687534067116694029396326963687740617381417668026399604080640 844154408425877264025692450660232359202679241643714941959135 → False := by
    refine chunk_sound C [(655250379062742875759287019743936222092662883627926055962461728835,2097153,1309901068645454472886075708407625397505038785110787953478682542080,2097152,3,[],[(776221, 524288), (524287, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d103
  have d105 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)] 7901433607030277268267377850213823986810602127360 3952536341678603367031195097940026919916026783085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d106 : ∀ X, Inv P X 131073 131072 3 [] [(107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)] 60283154350511758943690321733198730368122880 30155689219420034691359607372645565532543635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d107 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (388111, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (313, 256), (43, 32), (13, 8)] 1024711616481241038807111658478984461285817983023889317879034975176622080 512590280787375872163770439456209341285774359675570002367320665137033535 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d108 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (388111, 262144), (524221, 262144), (131071, 65536), (15607, 8192), (313, 256), (43, 32), (13, 8)] 2051786891461445663018020076085619556300494135291634598815905873920 1026364986769483728550287911161899514611410286822132745923436976545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d109 : ∀ X, Inv P X 67108865 67108864 4 [] [(67108351, 33554432), (63926143, 33554432), (776221, 524288), (1048573, 524288), (262111, 131072), (313, 256), (43, 32), (13, 8)] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d110 : ∀ X, Inv P X 16777217 16777216 4 [] [(776221, 524288), (1048573, 524288), (499423, 262144), (262111, 131072), (131071, 65536), (313, 256), (43, 32), (13, 8)] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 → False := by
    refine chunk_sound C [(3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115,67108865,6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960,67108864,4,[],[(67108351, 33554432), (63926143, 33554432), (776221, 524288), (1048573, 524288), (262111, 131072), (313, 256), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d109
  have d111 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (15607, 8192), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 → False := by
    refine chunk_sound C [(512590280787375872163770439456209341285774359675570002367320665137033535,2097153,1024711616481241038807111658478984461285817983023889317879034975176622080,2097152,3,[],[(524287, 262144), (388111, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (313, 256), (43, 32), (13, 8)]), (1026364986769483728550287911161899514611410286822132745923436976545,524289,2051786891461445663018020076085619556300494135291634598815905873920,524288,3,[],[(524287, 262144), (388111, 262144), (524221, 262144), (131071, 65536), (15607, 8192), (313, 256), (43, 32), (13, 8)]), (795866109586493154396746381400078005925805135857356352281186409674551279555555,16777217,1591004650148203961724199597538300570398246397986644436180329803438379415633920,16777216,4,[],[(776221, 524288), (1048573, 524288), (499423, 262144), (262111, 131072), (131071, 65536), (313, 256), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d107
    · exact d108
    · exact d110
  have d112 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d113 : ∀ X, Inv P X 131073 131072 3 [] [(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d114 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)] 35871202234930636522247370445946880 17945314828642066830077557254765955 → False := by
    refine chunk_sound C [(543164579084254379580439870619559472332934338315481914479695,2097153,1085832201820396603488389794667034487203247184835554479964160,2097152,3,[],[(524287, 262144), (249727, 131072), (131071, 65536), (107671, 65536), (16381, 8192), (191, 128), (127, 64), (13, 8)]), (844154408425877264025692450660232359202679241643714941959135,524289,1687534067116694029396326963687740617381417668026399604080640,524288,3,[],[(524287, 262144), (388111, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)]), (3952536341678603367031195097940026919916026783085,262145,7901433607030277268267377850213823986810602127360,262144,3,[],[(131071, 65536), (107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)]), (30155689219420034691359607372645565532543635,131073,60283154350511758943690321733198730368122880,131072,3,[],[(107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)]), (9621933975292515228203634946421584233508648532485,262145,19234903833920796821272930223969516985204143554560,262144,3,[],[(262111, 131072), (131071, 65536), (15607, 8192), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)]), (36709386387036466337557885576803660409172635,262145,73384293103409217514928466548534660699258880,262144,3,[],[(131071, 65536), (15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)]), (280072528530616737017020436075132259685,131073,559877724482797374839236957920338903040,131072,3,[],[(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d102
    · exact d104
    · exact d105
    · exact d106
    · exact d111
    · exact d112
    · exact d113
  have d115 : ∀ X, Inv P X 67108865 67108864 4 [] [(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 168281555917455830553729350927058958968503603472691317787057450649313607680 84179253149310696227505490424309795176081004709101905935451139841682872895 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d116 : ∀ X, Inv P X 67108865 67108864 4 [] [(31981567, 16777216), (33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)] 10763751889974267879437185266392244056615020544463661548091318258736395029294612480 5384336916273908097128770078885007296532640232641595274219530525696552381090127785 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d117 : ∀ X, Inv P X 33554433 33554432 4 [] [(33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 336561105758612832223772932784041234520303086592366626554749231142650511360 168357507819235627107601390478615613066509224912012449990944174989816864855 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d118 : ∀ X, Inv P X 16777217 16777216 4 [] [(4194271, 2097152), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 10030381494144418428845350383417083520601765080045096828350779883520 5017484350579635224072211075262741973791488398803416874897957532065 → False := by
    refine chunk_sound C [(5384336916273908097128770078885007296532640232641595274219530525696552381090127785,67108865,10763751889974267879437185266392244056615020544463661548091318258736395029294612480,67108864,4,[],[(31981567, 16777216), (33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)]), (168357507819235627107601390478615613066509224912012449990944174989816864855,33554433,336561105758612832223772932784041234520303086592366626554749231142650511360,33554432,4,[],[(33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d116
    · exact d117
  have d119 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)] 19120560601513285249655407110642772391478470568163420689125836062720 9564653599937929679276789645031532252583274237739347326581247508865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d120 : ∀ X, Inv P X 2097153 2097152 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 2391447548977371622261348425523448055014497171391148887900160 1196270901565405579198914680349157690047087658094438073958015 → False := by
    refine chunk_sound C [(84179253149310696227505490424309795176081004709101905935451139841682872895,67108865,168281555917455830553729350927058958968503603472691317787057450649313607680,67108864,4,[],[(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (5017484350579635224072211075262741973791488398803416874897957532065,16777217,10030381494144418428845350383417083520601765080045096828350779883520,16777216,4,[],[(4194271, 2097152), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (9564653599937929679276789645031532252583274237739347326581247508865,8388609,19120560601513285249655407110642772391478470568163420689125836062720,8388608,4,[],[(7995391, 4194304), (524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d115
    · exact d118
    · exact d119
  have d121 : ∀ X, Inv P X 524289 524288 3 [] [(524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 4561324212984793896219918108984848127392763464720056320 2281710020590641345673104006677941070534054168984617345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d122 : ∀ X, Inv P X 16777217 16777216 4 [] [(4194271, 2097152), (776221, 524288), (262111, 131072), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 10994495579433168751002230351991282561243784490474903166649871892480 5499761578375008786291653902075729176470124056932665049163464984945 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d123 : ∀ X, Inv P X 33554433 33554432 4 [] [(5591041, 4194304), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (61, 32), (13, 8)] 104504165224606894475482846982044616356733923895961397471197520782679279518351360 52275976003931963118582496238554057121893301078640084171697461765017495937740095 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d124 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (13, 8)] 149444730803936040407873836558098413365826899752564654254078736680151508435599360 74756537835807961796496649404515002005149238291124894492033297648660598601073345 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d125 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 4783488144758133904035067517091659680133171360595897451806720 2392840744775852215758894746905899089364494835023891096549695 → False := by
    refine chunk_sound C [(52275976003931963118582496238554057121893301078640084171697461765017495937740095,33554433,104504165224606894475482846982044616356733923895961397471197520782679279518351360,33554432,4,[],[(5591041, 4194304), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (61, 32), (13, 8)]), (74756537835807961796496649404515002005149238291124894492033297648660598601073345,8388609,149444730803936040407873836558098413365826899752564654254078736680151508435599360,8388608,4,[],[(7995391, 4194304), (2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d123
    · exact d124
  have d126 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (4194271, 2097152), (572311, 524288), (524287, 262144), (262111, 131072), (2503, 2048), (191, 128), (127, 64)] 87553764035011465742971900434503925525445693120272110255890366020074864640 43796904096606050427452671041698884867802778603790711501117946901532072765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d127 : ∀ X, Inv P X 1048577 1048576 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 4561898487620457787466661882796693109053983181535969280 2281997290389750847827375630409994429919991106984340715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d128 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 8701130843392291617329906240075479715450254786560 4352572713780335670782177758384233120256636359445 → False := by
    refine chunk_sound C [(1196270901565405579198914680349157690047087658094438073958015,2097153,2391447548977371622261348425523448055014497171391148887900160,2097152,3,[],[(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (2281710020590641345673104006677941070534054168984617345,524289,4561324212984793896219918108984848127392763464720056320,524288,3,[],[(524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (5499761578375008786291653902075729176470124056932665049163464984945,16777217,10994495579433168751002230351991282561243784490474903166649871892480,16777216,4,[],[(4194271, 2097152), (776221, 524288), (262111, 131072), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (2392840744775852215758894746905899089364494835023891096549695,1048577,4783488144758133904035067517091659680133171360595897451806720,1048576,3,[],[(1048573, 524288), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (43796904096606050427452671041698884867802778603790711501117946901532072765,8388609,87553764035011465742971900434503925525445693120272110255890366020074864640,8388608,4,[],[(7995391, 4194304), (4194271, 2097152), (572311, 524288), (524287, 262144), (262111, 131072), (2503, 2048), (191, 128), (127, 64)]), (2281997290389750847827375630409994429919991106984340715,1048577,4561898487620457787466661882796693109053983181535969280,1048576,3,[],[(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d120
    · exact d121
    · exact d122
    · exact d125
    · exact d126
    · exact d127
  have d129 : ∀ X, Inv P X 67108865 67108864 4 [] [(63963007, 33554432), (6209773, 4194304), (1048573, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)] 4365010170108596737855303512163567923495964571968927056354271650161453968366033635901440 2183503062254843022722298073230547568768858996045597218431458350480839088043328937801765 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d130 : ∀ X, Inv P X 33554433 33554432 4 [] [(33554167, 16777216), (851863, 524288), (524287, 262144), (499711, 262144), (388111, 262144), (5503, 4096), (2503, 2048)] 404677346231221649340546733908701446269070784122913991619564849318155469549731840 202431197038943592493480133473823666808613402553199786601577231061381213772416715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d131 : ∀ X, Inv P X 67108865 67108864 4 [] [(63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 474665660595362128753953198321842470114165940928383229159993886749452061439426560 237441355091364280566588689056117785173576116337178281527677591414184247208437905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d132 : ∀ X, Inv P X 33554433 33554432 4 [] [(2096893, 1048576), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 7420940250267187696268962183921094988437159505199993551897901467508408320 3712166863752423030496184912884376826961498485166250572423488336221970415 → False := by
    refine chunk_sound C [(237441355091364280566588689056117785173576116337178281527677591414184247208437905,67108865,474665660595362128753953198321842470114165940928383229159993886749452061439426560,67108864,4,[],[(63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d131
  have d133 : ∀ X, Inv P X 33554433 33554432 4 [] [(6209773, 4194304), (1048447, 524288), (524287, 262144), (499711, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)] 68234527940724986721120564720498144718442083368756015502931849885776157721231360 34132865037201939627054158504228802415391961704375240713647008151017770528664905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d134 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)] 3375480180153816991530877911495536842287528637888478954127360 1688514282349352883685458698446286850524059381007270357123365 → False := by
    refine chunk_sound C [(2183503062254843022722298073230547568768858996045597218431458350480839088043328937801765,67108865,4365010170108596737855303512163567923495964571968927056354271650161453968366033635901440,67108864,4,[],[(63963007, 33554432), (6209773, 4194304), (1048573, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)]), (202431197038943592493480133473823666808613402553199786601577231061381213772416715,33554433,404677346231221649340546733908701446269070784122913991619564849318155469549731840,33554432,4,[],[(33554167, 16777216), (851863, 524288), (524287, 262144), (499711, 262144), (388111, 262144), (5503, 4096), (2503, 2048)]), (3712166863752423030496184912884376826961498485166250572423488336221970415,33554433,7420940250267187696268962183921094988437159505199993551897901467508408320,33554432,4,[],[(2096893, 1048576), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)]), (34132865037201939627054158504228802415391961704375240713647008151017770528664905,33554433,68234527940724986721120564720498144718442083368756015502931849885776157721231360,33554432,4,[],[(6209773, 4194304), (1048447, 524288), (524287, 262144), (499711, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d129
    · exact d130
    · exact d132
    · exact d133
  have d135 : ∀ X, Inv P X 16777217 16777216 4 [] [(851863, 524288), (776221, 524288), (1048573, 524288), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32)] 4683506004196696162590576091352557669855693379085605712236702657685749760 2342823885706308280696289801344963509818939122138659922265556725584994485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d136 : ∀ X, Inv P X 1073741825 1073741824 4 [] [(1073733343, 536870912), (397425151, 268435456), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 346180472636004979719637833711337581108693775143879035283128720144792095519184377553317825651066389135360 173169381550690668574946064566835496842932895541558897413727046979470567507380150336780907021669750786965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d137 : ∀ X, Inv P X 268435457 268435456 4 [] [(33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 811242654599833223840927747562415408678779416916676935368924853230480013287869875486720 405806798399695306761090838455807570932547360861585500248759903304828244600428873366005 → False := by
    refine chunk_sound C [(173169381550690668574946064566835496842932895541558897413727046979470567507380150336780907021669750786965,1073741825,346180472636004979719637833711337581108693775143879035283128720144792095519184377553317825651066389135360,1073741824,4,[],[(1073733343, 536870912), (397425151, 268435456), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d136
  have d138 : ∀ X, Inv P X 268435457 268435456 4 [] [(31981567, 16777216), (4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (13, 8)] 773221738729599227044695369640940661586607484325674644727679592010167446786548663582720 386787647330817309002645771035251340582721541025529687637134055941751912010839197477005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d139 : ∀ X, Inv P X 67108865 67108864 4 [] [(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 24177105347980412562782893247790122785305820037518943559230103790100830790615040 12094080547423373876666073649088280776946343530494602957920543916492644403910515 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d140 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (1048573, 524288), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 7426116603353475463051432496773912887103381612414379807262438850560 3714761886509473448140869201416145867542659706293405409935211963665 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d141 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048447, 524288), (776221, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 5497289730708792541948121005776263963299834901448552722795782471680 2749905048392691771950406535732316358946712207808873050045461942705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d142 : ∀ X, Inv P X 8388609 8388608 4 [] [(7995391, 4194304), (4194271, 2097152), (572311, 524288), (776221, 524288), (524287, 262144), (8191, 4096), (2503, 2048)] 100630802429759232039238560587472684834785604784142960731698011700225107904430080 50338411291721896216929335775125189488876716769329153056125848925829389476011065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d143 : ∀ X, Inv P X 2097153 2097152 3 [] [(2096893, 1048576), (572311, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (2503, 2048), (61, 32)] 8499081784129488034762187590860835271161084045890470330257812069097144320 4251485218378248581692822618829224464170614934520116690155427903711409415 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d144 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 6754851154572667839737444591075533191693472716061409280 3378981616072795843368384323031285784231404513823530715 → False := by
    refine chunk_sound C [(2342823885706308280696289801344963509818939122138659922265556725584994485,16777217,4683506004196696162590576091352557669855693379085605712236702657685749760,16777216,4,[],[(851863, 524288), (776221, 524288), (1048573, 524288), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32)]), (405806798399695306761090838455807570932547360861585500248759903304828244600428873366005,268435457,811242654599833223840927747562415408678779416916676935368924853230480013287869875486720,268435456,4,[],[(33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (386787647330817309002645771035251340582721541025529687637134055941751912010839197477005,268435457,773221738729599227044695369640940661586607484325674644727679592010167446786548663582720,268435456,4,[],[(31981567, 16777216), (4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (13, 8)]), (12094080547423373876666073649088280776946343530494602957920543916492644403910515,67108865,24177105347980412562782893247790122785305820037518943559230103790100830790615040,67108864,4,[],[(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (3714761886509473448140869201416145867542659706293405409935211963665,1048577,7426116603353475463051432496773912887103381612414379807262438850560,1048576,3,[],[(1048447, 524288), (1048573, 524288), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (2749905048392691771950406535732316358946712207808873050045461942705,1048577,5497289730708792541948121005776263963299834901448552722795782471680,1048576,3,[],[(1048447, 524288), (776221, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (50338411291721896216929335775125189488876716769329153056125848925829389476011065,8388609,100630802429759232039238560587472684834785604784142960731698011700225107904430080,8388608,4,[],[(7995391, 4194304), (4194271, 2097152), (572311, 524288), (776221, 524288), (524287, 262144), (8191, 4096), (2503, 2048)]), (4251485218378248581692822618829224464170614934520116690155427903711409415,2097153,8499081784129488034762187590860835271161084045890470330257812069097144320,2097152,3,[],[(2096893, 1048576), (572311, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (2503, 2048), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d135
    · exact d137
    · exact d138
    · exact d139
    · exact d140
    · exact d141
    · exact d142
    · exact d143
  have d145 : ∀ X, Inv P X 524289 524288 3 [] [(388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)] 12883856114526115111803902799750391372096009666560 6444908258401974192319062503993587070118855729445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d146 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)] 8697180659587482457462994989836791550602734875212513280 4350596304534921410847563450781572412335799245595384715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d147 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 17404386245652460732307799272054286370154678845440 8706224807008293615404830893819772653265185768565 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d148 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 33196232310585900749793623489483425846394880 16605837655727289853467339250867888490969995 → False := by
    refine chunk_sound C [(1688514282349352883685458698446286850524059381007270357123365,524289,3375480180153816991530877911495536842287528637888478954127360,524288,3,[],[(524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)]), (3378981616072795843368384323031285784231404513823530715,524289,6754851154572667839737444591075533191693472716061409280,524288,3,[],[(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (6444908258401974192319062503993587070118855729445,524289,12883856114526115111803902799750391372096009666560,524288,3,[],[(388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)]), (4350596304534921410847563450781572412335799245595384715,524289,8697180659587482457462994989836791550602734875212513280,524288,3,[],[(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)]), (8706224807008293615404830893819772653265185768565,524289,17404386245652460732307799272054286370154678845440,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d134
    · exact d144
    · exact d145
    · exact d146
    · exact d147
  have d149 : ∀ X, Inv P X 131073 131072 3 [] [(8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)] 253267153248488622663830745616786391040 126693453591773083698662093452158665845 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d150 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (127, 64), (43, 32)] 9819392447924434881740817535606779884667619952116252016640 4911956837628048146302307726563417284023247376747440142945 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d151 : ∀ X, Inv P X 65537 65536 3 [] [(31231, 16384), (20023, 16384), (9931, 8192), (8191, 4096), (127, 64), (43, 32)] 285816822741393884675253837237755114617055477760 142975848211005507832346979310692240065998369345 → False := by
    refine chunk_sound C [(4911956837628048146302307726563417284023247376747440142945,262145,9819392447924434881740817535606779884667619952116252016640,262144,3,[],[(262111, 131072), (131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d150
  have d152 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 46015107784972496850259946514677760 23022615590000560366829382782511115 → False := by
    refine chunk_sound C [(142975848211005507832346979310692240065998369345,65537,285816822741393884675253837237755114617055477760,65536,3,[],[(31231, 16384), (20023, 16384), (9931, 8192), (8191, 4096), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d151
  have d153 : ∀ X, Inv P X 4097 4096 2 [] [(2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 5617078587032775494416497377280 2810720985227757339376069195765 → False := by
    refine chunk_sound C [(4352572713780335670782177758384233120256636359445,262145,8701130843392291617329906240075479715450254786560,262144,3,[],[(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (16605837655727289853467339250867888490969995,262145,33196232310585900749793623489483425846394880,262144,3,[],[(131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (126693453591773083698662093452158665845,131073,253267153248488622663830745616786391040,131072,3,[],[(8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)]), (23022615590000560366829382782511115,8193,46015107784972496850259946514677760,8192,2,[],[(8191, 4096), (2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d128
    · exact d148
    · exact d149
    · exact d152
  have d154 : ∀ X, Inv P X 2049 2048 2 [] [(313, 256), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 2243242247217562098409144320 1122940865053039288604102755 → False := by
    refine chunk_sound C [(2810720985227757339376069195765,4097,5617078587032775494416497377280,4096,2,[],[(2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d153
  have d155 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (20023, 16384), (8221, 8192), (1663, 1024), (1951, 1024), (127, 64)] 35638578686748337249671350554861262156058405509383889879040 17827500467371532179804113048850069000292824059112392218695 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d156 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (249727, 131072), (20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (127, 64)] 17802075061434475292469079292134564696520862751473682105635962880 8905120456542674941303251663221644421511286557449335179920052505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d157 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (263071, 262144), (20023, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)] 18753313567408101150613570074402646895194517257799223550798725120 9380959782575124193553711526168100444130573249807806344995727865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d158 : ∀ X, Inv P X 131073 131072 3 [] [(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)] 135966986199595353320990075062802398043807248463953920 68015079364740633471331279682463036653527795701486745 → False := by
    refine chunk_sound C [(17827500467371532179804113048850069000292824059112392218695,262145,35638578686748337249671350554861262156058405509383889879040,262144,3,[],[(262111, 131072), (20023, 16384), (8221, 8192), (1663, 1024), (1951, 1024), (127, 64)]), (8905120456542674941303251663221644421511286557449335179920052505,524289,17802075061434475292469079292134564696520862751473682105635962880,524288,3,[],[(524287, 262144), (249727, 131072), (20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (127, 64)]), (9380959782575124193553711526168100444130573249807806344995727865,524289,18753313567408101150613570074402646895194517257799223550798725120,524288,3,[],[(524287, 262144), (263071, 262144), (20023, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d155
    · exact d156
    · exact d157
  have d159 : ∀ X, Inv P X 1025 1024 2 [] [(313, 256), (257, 256), (127, 64), (61, 32), (13, 8)] 3014356769698599069737287680 1510972787008539775765729885 → False := by
    refine chunk_sound C [(68015079364740633471331279682463036653527795701486745,131073,135966986199595353320990075062802398043807248463953920,131072,3,[],[(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d158
  have d160 : ∀ X, Inv P X 1073741825 1073741824 4 [] [(67108351, 33554432), (1554733, 1048576), (1048573, 524288), (524221, 262144), (487, 256), (313, 256), (43, 32), (13, 8)] 532092282278128677541216935859901705346308433987221087884804990063808279475435979407360 266167790323194316976164698167045775824457796289623939062160519147597878227288391801865 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d161 : ∀ X, Inv P X 67108865 67108864 4 [] [(1554733, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (43, 32), (13, 8)] 7928853360579152316856431459677354397650957573614996355219764449942211060039680 3966239467323438136278519169202142604047263749479165999208660620309354319066615 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d162 : ∀ X, Inv P X 268435457 268435456 4 [] [(13782007, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (13, 8)] 121084778103491508617525800794561905370365469839354823639617371599937744449418108600320 60570072272232907240766598018253510473799182384546697975523133171736758906166601301835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d163 : ∀ X, Inv P X 1048577 1048576 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 5099813447560259386400780750711925253870409712281970005942987321266667520 2551074343519715691555089632240482837919606613791027783682896433219951155 → False := by
    refine chunk_sound C [(266167790323194316976164698167045775824457796289623939062160519147597878227288391801865,1073741825,532092282278128677541216935859901705346308433987221087884804990063808279475435979407360,1073741824,4,[],[(67108351, 33554432), (1554733, 1048576), (1048573, 524288), (524221, 262144), (487, 256), (313, 256), (43, 32), (13, 8)]), (3966239467323438136278519169202142604047263749479165999208660620309354319066615,67108865,7928853360579152316856431459677354397650957573614996355219764449942211060039680,67108864,4,[],[(1554733, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (43, 32), (13, 8)]), (60570072272232907240766598018253510473799182384546697975523133171736758906166601301835,268435457,121084778103491508617525800794561905370365469839354823639617371599937744449418108600320,268435456,4,[],[(13782007, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d160
    · exact d161
    · exact d162
  have d164 : ∀ X, Inv P X 134217729 134217728 4 [] [(33554167, 16777216), (16777183, 8388608), (783487, 524288), (524221, 262144), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 8997247914866772848799153380932720017474787463974362827605423009178886918707265877809939087360 4500680980456084567645869627938254846522799908555724939588579543592837007316354957807228016295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d165 : ∀ X, Inv P X 2097153 2097152 3 [] [(783487, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 3810549029827263031633794952777567337454885935238119690185203190585098240 1906146338100667753250772727025394681374705268035025682670030105461612945 → False := by
    refine chunk_sound C [(4500680980456084567645869627938254846522799908555724939588579543592837007316354957807228016295,134217729,8997247914866772848799153380932720017474787463974362827605423009178886918707265877809939087360,134217728,4,[],[(33554167, 16777216), (16777183, 8388608), (783487, 524288), (524221, 262144), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d164
  have d166 : ∀ X, Inv P X 2097153 2097152 3 [] [(810367, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (313, 256), (127, 64), (43, 32)] 3941281801639667089245802294728766347561980535205446129482522692304240640 1971542718089290345849476688804521340828342759920381138919043055561369745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d167 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 4863570379925746190922892185684486983150840772593989557191945748480 2432901041243400022273212863806795366578775739782569056882922250735 → False := by
    refine chunk_sound C [(2551074343519715691555089632240482837919606613791027783682896433219951155,1048577,5099813447560259386400780750711925253870409712281970005942987321266667520,1048576,3,[],[(1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (1906146338100667753250772727025394681374705268035025682670030105461612945,2097153,3810549029827263031633794952777567337454885935238119690185203190585098240,2097152,3,[],[(783487, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (1971542718089290345849476688804521340828342759920381138919043055561369745,2097153,3941281801639667089245802294728766347561980535205446129482522692304240640,2097152,3,[],[(810367, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (313, 256), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d163
    · exact d165
    · exact d166
  have d168 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 9277692237116615080868205046114979880948988734913814294691840 4640983557017746374664908242529000872873798912639075994443035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d169 : ∀ X, Inv P X 262145 262144 3 [] [(262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 17695793604119520341621790020208320390603997678592327680 8851990526215119533127672901538662741730767523587416805 → False := by
    refine chunk_sound C [(2432901041243400022273212863806795366578775739782569056882922250735,524289,4863570379925746190922892185684486983150840772593989557191945748480,524288,3,[],[(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (4640983557017746374664908242529000872873798912639075994443035,524289,9277692237116615080868205046114979880948988734913814294691840,524288,3,[],[(524287, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d167
    · exact d168
  have d170 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (202591, 131072), (131071, 65536), (8191, 4096), (6121, 4096), (313, 256), (127, 64), (43, 32)] 7170927793088180939687047509089725018470033900712899316285440 3587111947990669051622169331932627077216811944216240618631835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d171 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 35395907997789552103178050017225384114229751918698168320 17706176226933422766175048901148753287247764926458927685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d172 : ∀ X, Inv P X 262145 262144 3 [] [(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 67512336726740936476093387636614578464946273648640 33771915433595383380047662637350827480459681293755 → False := by
    refine chunk_sound C [(17706176226933422766175048901148753287247764926458927685,524289,35395907997789552103178050017225384114229751918698168320,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d171
  have d173 : ∀ X, Inv P X 131073 131072 3 [] [(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 515078252614905826386210537999073627204485120 257661232718109905166266089656375761842510405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d174 : ∀ X, Inv P X 65537 65536 3 [] [(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 515078252614905826386210537999073627204485120 257661232718109905166266089656375761842510405 → False := by
    refine chunk_sound C [(8851990526215119533127672901538662741730767523587416805,262145,17695793604119520341621790020208320390603997678592327680,262144,3,[],[(262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (3587111947990669051622169331932627077216811944216240618631835,524289,7170927793088180939687047509089725018470033900712899316285440,524288,3,[],[(524287, 262144), (202591, 131072), (131071, 65536), (8191, 4096), (6121, 4096), (313, 256), (127, 64), (43, 32)]), (33771915433595383380047662637350827480459681293755,262145,67512336726740936476093387636614578464946273648640,262144,3,[],[(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (257661232718109905166266089656375761842510405,131073,515078252614905826386210537999073627204485120,131072,3,[],[(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d169
    · exact d170
    · exact d172
    · exact d173
  have d175 : ∀ X, Inv P X 32769 32768 3 [] [(12241, 8192), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 769725093812460586745604175559650798857093120 385060572543326010150196948294920730156778155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d176 : ∀ X, Inv P X 4097 4096 2 [] [(3061, 2048), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 10270461166065909242900272143799418880 5139132023744046703573847516989476355 → False := by
    refine chunk_sound C [(257661232718109905166266089656375761842510405,65537,515078252614905826386210537999073627204485120,65536,3,[],[(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (385060572543326010150196948294920730156778155,32769,769725093812460586745604175559650798857093120,32768,3,[],[(12241, 8192), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d174
    · exact d175
  have d177 : ∀ X, Inv P X 65537 65536 3 [] [(48991, 32768), (15583, 8192), (8191, 4096), (2503, 2048), (127, 64), (43, 32), (13, 8)] 52530693602957814480497545587822590707643669544960 26277956885308529700754151841746584120442284275295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d178 : ∀ X, Inv P X 262145 262144 3 [] [(160183, 131072), (131071, 65536), (50647, 32768), (48991, 32768), (8191, 4096), (127, 64), (43, 32)] 71775527572987202664350516278499161395194863373937296233715466240 35904297526210526184662514962291546977894487427994135445540231545 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d179 : ∀ X, Inv P X 65537 65536 3 [] [(50647, 32768), (48991, 32768), (20023, 16384), (8191, 4096), (127, 64), (43, 32)] 3418592478293288650761819271764318558072034726646906880 1710107446582746400594767038678710808035526686925894065 → False := by
    refine chunk_sound C [(35904297526210526184662514962291546977894487427994135445540231545,262145,71775527572987202664350516278499161395194863373937296233715466240,262144,3,[],[(160183, 131072), (131071, 65536), (50647, 32768), (48991, 32768), (8191, 4096), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d178
  have d180 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (101293, 65536), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43, 32)] 926436828875637229848293002287741766787357424050673045995520 463439599839218618045670190022181591036889296819301395595645 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d181 : ∀ X, Inv P X 32769 32768 3 [] [(20023, 16384), (8191, 4096), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)] 1377716511150244888122007396069021960560967680 689212853291942062971168083138018944750834345 → False := by
    refine chunk_sound C [(1710107446582746400594767038678710808035526686925894065,65537,3418592478293288650761819271764318558072034726646906880,65536,3,[],[(50647, 32768), (48991, 32768), (20023, 16384), (8191, 4096), (127, 64), (43, 32)]), (463439599839218618045670190022181591036889296819301395595645,131073,926436828875637229848293002287741766787357424050673045995520,131072,3,[],[(131071, 65536), (101293, 65536), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d179
    · exact d180
  have d182 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (2503, 2048), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)] 68803261643539996410407880347034656440320 34421058447382613143443444196075460458015 → False := by
    refine chunk_sound C [(26277956885308529700754151841746584120442284275295,65537,52530693602957814480497545587822590707643669544960,65536,3,[],[(48991, 32768), (15583, 8192), (8191, 4096), (2503, 2048), (127, 64), (43, 32), (13, 8)]), (689212853291942062971168083138018944750834345,32769,1377716511150244888122007396069021960560967680,32768,3,[],[(20023, 16384), (8191, 4096), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d177
    · exact d181
  have d183 : ∀ X, Inv P X 32769 32768 3 [] [(26407, 16384), (15583, 8192), (16381, 8192), (1531, 1024), (313, 256), (43, 32)] 611692482864335641363812629953878966159227363147120640 305998601688839950079590617639022425537481143949880305 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d184 : ∀ X, Inv P X 4097 4096 2 [] [(3301, 2048), (1531, 1024), (487, 256), (313, 256), (43, 32)] 11075461388095895597667112546971156480 5542069523155536807741676136420209555 → False := by
    refine chunk_sound C [(305998601688839950079590617639022425537481143949880305,32769,611692482864335641363812629953878966159227363147120640,32768,3,[],[(26407, 16384), (15583, 8192), (16381, 8192), (1531, 1024), (313, 256), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d183
  have d185 : ∀ X, Inv P X 1025 1024 2 [] [(487, 256), (313, 256), (383, 256), (127, 64), (43, 32), (13, 8)] 2189404433284340608047324856320 1096607607803968278270815968405 → False := by
    refine chunk_sound C [(5139132023744046703573847516989476355,4097,10270461166065909242900272143799418880,4096,2,[],[(3061, 2048), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (34421058447382613143443444196075460458015,8193,68803261643539996410407880347034656440320,8192,2,[],[(8191, 4096), (2503, 2048), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)]), (5542069523155536807741676136420209555,4097,11075461388095895597667112546971156480,4096,2,[],[(3301, 2048), (1531, 1024), (487, 256), (313, 256), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d176
    · exact d182
    · exact d184
  have d186 : ∀ X, Inv P X 524289 524288 3 [] [(524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (2503, 2048), (1117, 1024), (127, 64)] 15169526761268707173193313313878560834134096215347962167387116189162643328545335541760 7588248503163768500153722037293451001780457607246451522191354534724850170609408850555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d187 : ∀ X, Inv P X 131073 131072 3 [] [(131071, 65536), (20023, 16384), (24481, 16384), (15607, 8192), (8191, 4096), (1117, 1024), (127, 64)] 70813591467779188069229927977388927898111978514650237929635164070462095360 35423596604382389973855661681107286118714768085208476510222218064800642065 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d188 : ∀ X, Inv P X 8193 8192 2 [] [(8191, 4096), (6121, 4096), (2503, 2048), (1951, 1024), (1117, 1024), (127, 64)] 5767788584017422574420230348933370581189577471426560 2885967334639976875587348923254977693162741341480815 → False := by
    refine chunk_sound C [(7588248503163768500153722037293451001780457607246451522191354534724850170609408850555,524289,15169526761268707173193313313878560834134096215347962167387116189162643328545335541760,524288,3,[],[(524287, 262144), (499423, 262144), (131071, 65536), (24481, 16384), (16381, 8192), (2503, 2048), (1117, 1024), (127, 64)]), (35423596604382389973855661681107286118714768085208476510222218064800642065,131073,70813591467779188069229927977388927898111978514650237929635164070462095360,131072,3,[],[(131071, 65536), (20023, 16384), (24481, 16384), (15607, 8192), (8191, 4096), (1117, 1024), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d186
    · exact d187
  have d189 : ∀ X, Inv P X 1025 1024 2 [] [(313, 256), (383, 256), (127, 64), (43, 32), (61, 32), (13, 8)] 4486484494435124196818288640 2251761001650858887619745315 → False := by
    refine chunk_sound C [(2885967334639976875587348923254977693162741341480815,8193,5767788584017422574420230348933370581189577471426560,8192,2,[],[(8191, 4096), (6121, 4096), (2503, 2048), (1951, 1024), (1117, 1024), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d188
  have d190 : ∀ X, Inv P X 257 256 2 [547] [(157, 128), (127, 64), (43, 32), (61, 32), (13, 8)] 37208768697212747120640 18783615159042525276485 → False := by
    refine chunk_sound C [(1510972787008539775765729885,1025,3014356769698599069737287680,1024,2,[],[(313, 256), (257, 256), (127, 64), (61, 32), (13, 8)]), (1096607607803968278270815968405,1025,2189404433284340608047324856320,1024,2,[],[(487, 256), (313, 256), (383, 256), (127, 64), (43, 32), (13, 8)]), (2251761001650858887619745315,1025,4486484494435124196818288640,1024,2,[],[(313, 256), (383, 256), (127, 64), (43, 32), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d159
    · exact d185
    · exact d189
  have d191 : ∀ X, Inv P X 129 128 2 [137, 547] [(127, 64), (79, 64), (43, 32), (61, 32), (13, 8)] 235498536058308526080 119640860885621180105 → False := by
    refine chunk_sound C [(17945314828642066830077557254765955,8193,35871202234930636522247370445946880,8192,2,[],[(8191, 4096), (1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)]), (1122940865053039288604102755,2049,2243242247217562098409144320,2048,2,[],[(313, 256), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)]), (18783615159042525276485,257,37208768697212747120640,256,2,[547],[(157, 128), (127, 64), (43, 32), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d114
    · exact d154
    · exact d190
  have d192 : ∀ X, Inv P X 65 64 1 [137, 547] [(43, 32), (61, 32), (13, 8), (5, 4)] 22997903911944192 11924734464828185 → False := by
    refine chunk_sound C [(12323008671218981550815,129,24491847750064086712320,128,2,[137, 547],[(127, 64), (79, 64), (103, 64), (43, 32), (61, 32)]), (15233955601428189791165,257,30232124566485357035520,256,2,[547],[(157, 128), (103, 64), (43, 32), (61, 32)]), (119640860885621180105,129,235498536058308526080,128,2,[137, 547],[(127, 64), (79, 64), (43, 32), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d65
    · exact d101
    · exact d191
  have d193 : ∀ X, Inv P X 33 32 1 [137, 547] [(31, 16), (13, 8), (11, 8), (5, 4)] 8430316683264 4546219773095 → False := by
    refine chunk_sound C [(341411344910999645071077976773085,8193,682461874996068263178473759047680,8192,2,[],[(8191, 4096), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)]), (11924734464828185,65,22997903911944192,64,1,[137, 547],[(43, 32), (61, 32), (13, 8), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d7
    · exact d192
  have d194 : ∀ X, Inv P X 5 4 1 [17, 23, 137, 547] [] 32669568 29301149 → False := by
    refine chunk_sound C [(294184662079901492955055,4097,587804346001538081095680,4096,2,[],[(3967, 2048), (127, 64), (103, 64), (43, 32), (29, 16)]), (4546219773095,33,8430316683264,32,1,[137, 547],[(31, 16), (13, 8), (11, 8), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d4
    · exact d193
  have d195 : ∀ X, Inv P X 3 2 1 [17, 23, 137, 547] [] 32669568 29301149 → False := by
    refine chunk_sound C [(29301149,5,32669568,4,1,[17, 23, 137, 547],[])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d194
  exact d195

theorem bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hcls : padicValNat 2 n % 8 = 4)
    (hno19 : ¬ 19 ∣ n) (hno47 : ¬ 47 ∣ n) : padicValNat 2 n ≤ 63 := by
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
  have hn19 : 19 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := fun h19 => hno19 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp h19).1).2)
  have hn47 : 47 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := fun h47 => hno47 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp h47).1).2)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P hn47 hn19
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 17 ∣ 2 ^ m + 1 := dvd17 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h17P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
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
      excludes := by
        intro p hp
        simp only [isBad, Bool.or_eq_false_iff, beq_false_iff]
        exact ⟨(fun e => h3P (e ▸ hp)), (fun e => hn19 (e ▸ hp)), (fun e => hn47 (e ▸ hp))⟩
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
      hc17 := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.Corollary1052.Neither

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  refine ⟨63, ?_⟩
  intro n perfect repeated vThree _ residue _ _ _
  by_cases h19 : 19 ∣ n
  · exact OMA.Corollary1052.With19.bound perfect repeated vThree residue h19
  by_cases h47 : 47 ∣ n
  · exact OMA.Corollary1052.With47.bound perfect repeated vThree residue h19 h47
  · exact OMA.Corollary1052.Neither.bound perfect repeated vThree residue h19 h47
