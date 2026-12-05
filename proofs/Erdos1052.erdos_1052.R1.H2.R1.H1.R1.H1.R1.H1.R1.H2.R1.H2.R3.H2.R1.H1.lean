import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1

section RedScope
/-!
# Reduction of step H1 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1`

H1 is the target with one substantive extra premise, `12 ≤ padicValNat 2 n`: the
high-2-adic case of the step. Deleting that premise recovers the target verbatim.
H2 is the proved complementary bridge: when `padicValNat 2 n % 8 = 4` and the valuation
is below 12, it is exactly 4, so the bound 4 works. This is the low-2-adic branch that
the imported parent's own main theorem isolates before applying its kernel argument.
The main theorem takes the maximum of the two bounds; both hypotheses are load-bearing.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2

/-- The hard part: the valuation bound when a = padicValNat 2 n is at least 12. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    12 ≤ padicValNat 2 n → padicValNat 2 n ≤ A

/-- Proved bridge: the low-2-adic complement has valuation exactly 4. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    ¬ 12 ≤ padicValNat 2 n → padicValNat 2 n ≤ A

lemma low_valuation_bound : H2 := by
  refine ⟨4, ?_⟩
  intro n hn hs h3 hmod h5 h7 h13 hsmall
  have hval : padicValNat 2 n = 4 := by omega
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hs h3 hmod h5 h7 h13
  by_cases hbig : 12 ≤ padicValNat 2 n
  · exact (h1 n hn hs h3 hmod h5 h7 h13 hbig).trans (Nat.le_max_left _ _)
  · exact (h2 n hn hs h3 hmod h5 h7 h13 hbig).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2
end RedScope

namespace ChildH1
/-!
We may take the bound 63. The remaining case has a binary exponent at least 64 and
congruent to 4 modulo 8, with 5, 7, and 13 in the prime support.
The factor 17 of the binary term and the factor 547 of 1 + 3^7
cannot occur again in a successor of a simple prime. The initial support
also includes 137 and 23, forced by 547 and 137, respectively.

The window search and its soundness proof are adapted from @aroth01's
proof for the class 2 modulo 4, retargeted in the merged proof of
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R1.H3.
The new certificates run the search with 17 in place of 5. Every chunk
is checked by Lean's kernel. The external enumeration chose where to
split the computation.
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

namespace OMA.P_Erdos1052_z3_e7_even_with_5_7_13

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.P_Erdos1052_z3_e7_even (dvd17 dvd257)

-- Section 1. The checks, as functions that the kernel evaluates. They are written with the kernel's own
-- arithmetic on numerals (`Nat.mul`, `Nat.beq`, ...) and avoid `Nat.log2`.

/-- The product of the odd primes up to 47. -/
def PRIM : ℕ := 307444891294245705

/-- Compute the low bits of the exponent by squaring and reducing at each bit. -/
def fastPowMod (v b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => Nat.mod 1 v
  | Nat.succ f, e =>
    let x := fastPowMod v b f (Nat.div e 2)
    let square := Nat.mod (Nat.mul x x) v
    cond (Nat.beq (Nat.mod e 2) 0) square (Nat.mod (Nat.mul square b) v)

theorem fastPowMod_succ (v b f e : ℕ) :
    fastPowMod v b (f+1) e =
      (let x := fastPowMod v b f (e / 2)
       let square := x * x % v
       cond (Nat.beq (e % 2) 0) square (square * b % v)) := rfl

theorem fastPowMod_eq (v b : ℕ) : ∀ f e, e < 2 ^ f → fastPowMod v b f e = b ^ e % v
  | 0, e, h => by
    simp only [pow_zero] at h
    have he : e = 0 := by omega
    subst e
    rfl
  | f + 1, e, h => by
    have hlt : e / 2 < 2 ^ f := by
      rw [pow_succ] at h
      omega
    have power : b ^ e = b ^ (e / 2) * b ^ (e / 2) * b ^ (e % 2) := by
      conv_lhs => rw [← Nat.div_add_mod e 2, mul_comm 2 (e / 2), pow_add, pow_mul, pow_two]
    have square : ((b ^ (e / 2) % v) * (b ^ (e / 2) % v)) % v =
        (b ^ (e / 2) * b ^ (e / 2)) % v :=
      (Nat.mul_mod _ _ _).symm
    rw [fastPowMod_succ]
    dsimp only
    rw [fastPowMod_eq v b f (e / 2) hlt, square]
    rw [power]
    by_cases h0 : e % 2 = 0
    · simp [h0]
    · have h1 : e % 2 = 1 := by omega
      simp [h1, Nat.mod_mul_mod]
      rfl

def powMod (v f b e : ℕ) : ℕ := fastPowMod v b (Nat.mul 8 f) e

theorem powMod_eq (v : ℕ) (f b e : ℕ) (h : e < 256 ^ f) :
    powMod v f b e = b ^ e % v := by
  apply fastPowMod_eq
  change e < 2 ^ (8 * f)
  rw [pow_mul]
  exact h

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

/-- A linear estimate for the reciprocal of the upper bound on the tail. -/
def lowLinear (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  let t := Nat.add (List.length OQ) (ledgerLeftA S)
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 64) 1) 2188) S) (Nat.succ N))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 64)) 2187) Pi)
        (Nat.sub N (Nat.add 3 (Nat.mul 2 t)))))

theorem tail_linear_le (N : ℕ) (hN : 5 ≤ N) (t : ℕ) :
    (N + 1) ^ t * (N - (3 + 2 * t)) ≤ (N - 1) ^ t * (N - 3) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (N + 1) * (N - (3 + 2 * (t + 1))) ≤ (N - 1) * (N - (3 + 2 * t)) := by
      by_cases h : N ≤ 3 + 2 * (t + 1)
      · simp [Nat.sub_eq_zero_of_le h]
      · have hprev : 3 + 2 * t ≤ N := by omega
        have hnext : 3 + 2 * (t + 1) ≤ N := by omega
        have h1 : 1 ≤ N := by omega
        zify [hprev, hnext, h1] at *
        nlinarith only
    calc
      (N + 1) ^ (t + 1) * (N - (3 + 2 * (t + 1))) =
          (N + 1) ^ t * ((N + 1) * (N - (3 + 2 * (t + 1)))) := by rw [pow_succ, mul_assoc]
      _ ≤ (N + 1) ^ t * ((N - 1) * (N - (3 + 2 * t))) := Nat.mul_le_mul_left _ hstep
      _ = (N - 1) * ((N + 1) ^ t * (N - (3 + 2 * t))) := by ac_rfl
      _ ≤ (N - 1) * ((N - 1) ^ t * (N - 3)) := Nat.mul_le_mul_left _ ih
      _ = (N - 1) ^ (t + 1) * (N - 3) := by rw [pow_succ]; ac_rfl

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

/-- Skip checking the two bounds again when only the candidate list changed. -/
def searchLinear (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → Bool → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, checkBounds, N, PN, fu, F, OQ, S, Pi, l =>
    or (and checkBounds (or (upOkA Pi S) (lowLinear OQ S Pi N)))
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (searchLinear holes f true (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (searchLinear holes f true N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (searchLinear holes f false N PN fu F OQ S Pi r))

/-- Remove dead candidates before dividing up the candidates in a window. -/
def filterLive (fu : ℕ) (F : List ℕ) (l : List ℕ) : List ℕ :=
  l.filter (fun v => !dead fu F v)

theorem firstLive_filter (fu : ℕ) (F : List ℕ) (l : List ℕ) :
    (firstLive fu F l).map (fun p => (p.1, filterLive fu F p.2)) =
      match filterLive fu F l with
      | [] => none
      | y :: r => some (y, r) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    cases h : dead fu F v <;> simp [firstLive, filterLive, h, filterLive] at ih ⊢
    exact ih

theorem keepR_as_filter (y D S2 : ℕ) (l : List ℕ) :
    keepR y D S2 l = l.filter (fun v =>
      and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 8)) 0)))) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [keepR, List.filter_cons, ih, Bool.cond_eq_ite]

theorem keepR_filter (fu : ℕ) (F : List ℕ) (y D S2 : ℕ) (l : List ℕ) :
    filterLive fu F (keepR y D S2 l) = keepR y D S2 (filterLive fu F l) := by
  simp only [filterLive, keepR_as_filter, List.filter_filter]
  congr 2
  ext v
  exact Bool.and_comm _ _

/-- Search a window after removing its dead candidates. -/
def searchFiltered (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → Bool → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, checkBounds, N, PN, fu, F, OQ, S, Pi, l =>
    or (and checkBounds (or (upOkA Pi S) (lowLinear OQ S Pi N)))
      (match l with
      | [] =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (searchFiltered holes f true (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (filterLive (advFu fu (advN N)) (keepGe (advN N) F)
              (genZ (advN N) OQ S 8 1 (Nat.mul 2 (advP PN (advN N))) [])))
      | y :: r =>
        and (searchFiltered holes f true N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (searchFiltered holes f false N PN fu F OQ S Pi r))

-- Section 2. The same functions in the usual notation (all by unfolding).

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
theorem lowLinear_correct (OQ : List (ℕ × ℕ)) (S Pi N : ℕ)
    (h : lowLinear OQ S Pi N = true) : lowOkA OQ S Pi N = true := by
  simp only [lowLinear, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨hN, h⟩ := h
  rw [lowOkA_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  refine ⟨hN, ?_⟩
  change (2 ^ 64 + 1) * 2188 * S * (N + 1) <
    2 * 2 ^ 64 * 2187 * Pi * (N - (3 + 2 * (OQ.length + ledgerLeftA S))) at h
  generalize OQ.length + ledgerLeftA S = t at h ⊢
  calc
    (2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (t + 1) =
        ((2 ^ 64 + 1) * 2188 * S * (N + 1)) * (N + 1) ^ t := by rw [Nat.pow_succ (N + 1) t]; ac_rfl
    _ < (2 * 2 ^ 64 * 2187 * Pi * (N - (3 + 2 * t))) * (N + 1) ^ t :=
      Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (Nat.succ_pos N))
    _ = (2 * 2 ^ 64 * 2187 * Pi) * ((N + 1) ^ t * (N - (3 + 2 * t))) := by ac_rfl
    _ ≤ (2 * 2 ^ 64 * 2187 * Pi) * ((N - 1) ^ t * (N - 3)) :=
      Nat.mul_le_mul_left _ (tail_linear_le N hN t)
    _ = 2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ t * (N - 3) := by ac_rfl

theorem search_of_linear (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (f : ℕ) (checkBounds : Bool) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l : List ℕ)
    (h : searchLinear holes f checkBounds N PN fu F OQ S Pi l = true) :
    search holes f N PN fu F OQ S Pi l = true := by
  induction f generalizing checkBounds N PN fu F OQ S Pi l with
  | zero => simp [searchLinear] at h
  | succ f ih =>
    cases hBounds : (upOkA Pi S || lowOkA OQ S Pi N) with
    | true => simp [search, ← Bool.or_assoc, hBounds]
    | false =>
      obtain ⟨hup, hlow⟩ := Bool.or_eq_false_iff.mp hBounds
      have hLinear : lowLinear OQ S Pi N = false := by
        cases hb : lowLinear OQ S Pi N with
        | false => rfl
        | true => exact absurd (lowLinear_correct _ _ _ _ hb) (by rw [hlow]; decide)
      cases hLive : firstLive fu F l with
      | none =>
        simp [searchLinear, search, hup, hlow, hLinear, hLive, Bool.or_eq_true] at h ⊢
        exact h.imp_right (ih _ _ _ _ _ _ _ _ _)
      | some yr =>
        obtain ⟨y, r⟩ := yr
        simp [searchLinear, search, hup, hlow, hLinear, hLive, Bool.and_eq_true] at h ⊢
        exact ⟨ih _ _ _ _ _ _ _ _ _ h.1, ih _ _ _ _ _ _ _ _ _ h.2⟩

theorem searchFiltered_eq (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (f : ℕ) (checkBounds : Bool) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l : List ℕ) :
    searchFiltered holes f checkBounds N PN fu F OQ S Pi (filterLive fu F l) =
      searchLinear holes f checkBounds N PN fu F OQ S Pi l := by
  induction f generalizing checkBounds N PN fu F OQ S Pi l with
  | zero => rfl
  | succ f ih =>
    have hs := firstLive_filter fu F l
    cases hf : filterLive fu F l with
    | nil =>
      cases h : firstLive fu F l with
      | none => simp [searchFiltered, searchLinear, h, ih]
      | some p => simp [h, hf] at hs
    | cons y r =>
      cases h : firstLive fu F l with
      | none => simp [h, hf] at hs
      | some p =>
        obtain ⟨v, t⟩ := p
        simp only [h, hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, htail⟩ := hs
        simp [searchFiltered, searchLinear, h, ← htail, ← keepR_filter, ih]

theorem search_of_filtered (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l : List ℕ)
    (h : searchFiltered holes f true N PN fu F OQ S Pi (filterLive fu F l) = true) :
    search holes f N PN fu F OQ S Pi l = true := by
  rw [searchFiltered_eq] at h
  exact search_of_linear _ _ _ _ _ _ _ _ _ _ _ h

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
  hc17 : ∀ p ∈ P, ¬ 17 ∣ p + 1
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

-- The numerical certificates and their composition.

def x0 : List ℕ := [5, 7, 13, 17, 23, 137, 547]

/-- A window stores the state that survives between recursive calls. -/
abbrev WindowState := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

def windowInv (P : Finset ℕ) : WindowState → List ℕ → Prop
  | (Pi, N, S, PN, fu, F, OQ), X => Inv P X N PN fu F OQ S Pi

def windowPositive : WindowState → Prop
  | (_, N, _, _, _, _, _) => 1 ≤ N

def windowCheck (holes : List WindowState) (f : ℕ) : WindowState → Bool
  | (Pi, N, S, PN, fu, F, OQ) =>
    searchFiltered holes f true N PN fu F OQ S Pi
      (filterLive fu F (genZ N OQ S 8 1 (2 * PN) []))

theorem close_window {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List WindowState)
    (hh : ∀ w ∈ holes, ∀ X, windowInv P w X → False) (f : ℕ) (w : WindowState)
    (hp : windowPositive w) (h : windowCheck holes f w = true) :
    ∀ X, windowInv P w X → False := by
  rcases w with ⟨Pi, N, S, PN, fu, F, OQ⟩
  exact chunk_sound C holes (fun _ _ _ _ _ _ _ hm => hh _ hm)
    f N PN fu F OQ S Pi hp (search_of_filtered _ _ _ _ _ _ _ _ _ _ h)

-- Pack each state once. Later checks refer to the earlier windows they rely on.
private def w0 : WindowState := (176233561250681842032731752360784249309329401524919794033581698938485, 2097153, 352305855592036167208074387262181344618124699233732822518948786339840, 2097152, 3, [], [(1397761, 1048576), (1015423, 524288), (1048573, 524288), (131071, 65536), (16381, 8192), (103, 64), (29, 16)])
private def w1 : WindowState := (120242231615726450280098765364805354747172153340223158745, 1048577, 240374031372647531212328701255222910510709842495856967680, 1048576, 3, [], [(1015423, 524288), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (103, 64), (29, 16)])
private def w2 : WindowState := (118415903141573955169519269668704918784754878843815, 524289, 236722818618279192940415729050350307369837469368320, 524288, 3, [], [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)])
private def w3 : WindowState := (1549623338959215318344945575697503327345, 131073, 3097812072580017246604062724998687621120, 131072, 3, [], [(14731, 8192), (8191, 4096), (5503, 4096), (7933, 4096), (103, 64)])
private def w4 : WindowState := (4946706645586907323653158813670037970757733484432536195, 262145, 9888842640458266909664606692727462213135915799659151360, 262144, 3, [], [(262111, 131072), (131071, 65536), (52321, 32768), (5503, 4096), (7933, 4096), (29, 16)])
private def w5 : WindowState := (18872564087683871808711419260046461120508996129245, 262145, 37727546394130245504458424996671126133621947105280, 262144, 3, [], [(131071, 65536), (52321, 32768), (8191, 4096), (5503, 4096), (7933, 4096), (29, 16)])
private def w6 : WindowState := (2751998925430183418859691888250789800195, 32769, 5501286956478306489658938977152841809920, 32768, 3, [], [(26161, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (29, 16)])
private def w7 : WindowState := (105194714476900096283004926732570995, 8193, 210277767620147790293514982690652160, 8192, 2, [], [(8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (103, 64), (29, 16)])
private def w8 : WindowState := (2729404395547907659308130409993113207383392130629804215, 131073, 5456270942158298495591290798293568274822806856206909440, 131072, 3, [], [(131071, 65536), (126943, 65536), (52321, 32768), (9973, 8192), (8191, 4096)])
private def w9 : WindowState := (12017007170110111493299944403435, 8193, 24018682493793664602155023073280, 8192, 2, [], [(8191, 4096), (4987, 4096), (3967, 2048), (127, 64), (103, 64)])
private def w10 : WindowState := (294184662079901492955055, 4097, 587804346001538081095680, 4096, 2, [], [(3967, 2048), (127, 64), (103, 64), (43, 32), (29, 16)])
private def w11 : WindowState := (131840373419755, 33, 252909500497920, 32, 1, [137, 547], [(31, 16), (29, 16), (11, 8), (13, 8)])
private def w12 : WindowState := (196182950141300496185017601395, 8193, 392101243864094636980001832960, 8192, 2, [], [(8191, 4096), (7927, 4096), (751, 512), (19, 16), (11, 8), (13, 8)])
private def w13 : WindowState := (3263322715567572606632661371573724511061095, 131073, 6523625043779820021726016226177221688033280, 131072, 3, [], [(131071, 65536), (18301, 16384), (8191, 4096), (6007, 4096), (991, 512), (19, 16)])
private def w14 : WindowState := (3021450453082160334235, 4097, 6037326106222091304960, 4096, 2, [], [(991, 512), (751, 512), (19, 16), (11, 8), (13, 8)])
private def w15 : WindowState := (3048890467287750085, 1025, 6086014219981946880, 1024, 2, [], [(751, 512), (31, 16), (19, 16), (11, 8), (13, 8)])
private def w16 : WindowState := (86774477994748883976173234823807584057155, 524289, 173469126454154624619132750795909617418240, 524288, 3, [], [(524287, 262144), (131071, 65536), (63127, 32768), (8191, 4096), (991, 512), (47, 32), (11, 8)])
private def w17 : WindowState := (2621849567548223609448892635595, 131073, 5241194100518161500883554140160, 131072, 3, [], [(131071, 65536), (8191, 4096), (607, 512), (991, 512), (47, 32), (11, 8), (13, 8)])
private def w18 : WindowState := (20003277365307532630779445, 32769, 39987137607713024146145280, 32768, 3, [], [(8191, 4096), (607, 512), (991, 512), (47, 32), (11, 8), (13, 8)])
private def w19 : WindowState := (24484334454205890091963135, 8193, 48935872032019769469173760, 8192, 2, [], [(8191, 4096), (1213, 1024), (47, 32), (31, 16), (11, 8), (13, 8)])
private def w20 : WindowState := (4324374905194424322848206509297035867214749755, 524289, 8644780972171446186830390925421977379861954560, 524288, 3, [], [(524287, 262144), (155383, 131072), (131071, 65536), (8191, 4096), (1033, 1024), (31, 16), (13, 8)])
private def w21 : WindowState := (3533344000258438690392717433248413908297293955, 262145, 7063440988887999366749986144564671775317688320, 262144, 3, [], [(253951, 131072), (262111, 131072), (131071, 65536), (19423, 16384), (1033, 1024), (13, 8)])
private def w22 : WindowState := (53082424043849938469035917695237155, 131073, 106115244608419930583598456561991680, 131072, 3, [], [(131071, 65536), (19423, 16384), (8191, 4096), (1033, 1024), (31, 16), (13, 8)])
private def w23 : WindowState := (404989845532954951660061475805, 131073, 809595066897735066098010685440, 131072, 3, [], [(19423, 16384), (8191, 4096), (1033, 1024), (31, 16), (13, 8)])
private def w24 : WindowState := (20851044922666681339652035, 8193, 41680141417717002991042560, 8192, 2, [], [(8191, 4096), (1033, 1024), (607, 512), (31, 16), (13, 8)])
private def w25 : WindowState := (21034328433157708205291755, 16385, 42046470785646156337643520, 16384, 2, [], [(8263, 8192), (607, 512), (31, 16), (13, 8)])
private def w26 : WindowState := (10757337784264571031630414091034570657080735, 524289, 21504750770113481120753113200230420384317440, 524288, 3, [], [(524287, 262144), (19423, 16384), (8191, 4096), (7933, 4096), (1663, 1024), (47, 32), (11, 8)])
private def w27 : WindowState := (20518032650560801682342713229652023905, 262145, 41017056980349504701143480682812538880, 262144, 3, [], [(19423, 16384), (8191, 4096), (7933, 4096), (1663, 1024), (47, 32), (11, 8)])
private def w28 : WindowState := (1056378141922504334157581899276735, 16385, 2111668913732985209078638832517120, 16384, 2, [], [(8191, 4096), (7933, 4096), (1663, 1024), (607, 512), (47, 32), (11, 8)])
private def w29 : WindowState := (2464282974225917845, 1025, 4920607241687531520, 1024, 2, [], [(607, 512), (47, 32), (31, 16), (11, 8), (13, 8)])
private def w30 : WindowState := (12629540559689955682157876775420766185428232503700565, 524289, 25247482293474776497164227167218709938423214626570240, 524288, 3, [], [(524287, 262144), (131071, 65536), (9133, 8192), (16381, 8192), (3967, 2048), (3571, 2048)])
private def w31 : WindowState := (2318131100960459785, 2049, 4629255497113927680, 2048, 2, [], [(571, 512), (47, 32), (31, 16), (19, 16)])
private def w32 : WindowState := (4059774257373835, 513, 8093104015933440, 512, 2, [547], [(47, 32), (31, 16), (19, 16), (11, 8), (13, 8)])
private def w33 : WindowState := (528318681780954214165015, 16385, 1056102551372532358840320, 16384, 2, [], [(907, 512), (487, 256), (11, 8), (13, 8)])
private def w34 : WindowState := (582490277597523940645, 513, 1163108536753890263040, 512, 2, [547], [(487, 256), (227, 128), (11, 8), (13, 8)])
private def w35 : WindowState := (23172401915038300227335081564515, 65537, 46323177036734267766086282772480, 65536, 3, [], [(8191, 4096), (4567, 4096), (907, 512), (61, 32)])
private def w36 : WindowState := (33239562867254703759555765011714476765, 65537, 66447473169134574320350017191191511040, 65536, 3, [], [(53503, 32768), (9931, 8192), (15583, 8192), (8191, 4096)])
private def w37 : WindowState := (4014515295092739436934935, 8193, 8023734848916100239851520, 8192, 2, [], [(8191, 4096), (487, 256), (191, 128), (19, 16), (11, 8), (13, 8)])
private def w38 : WindowState := (159915487544357170358494103427085, 32769, 319673812685302723642330164756480, 32768, 3, [], [(16381, 8192), (1951, 1024), (607, 512), (191, 128), (11, 8), (13, 8)])
private def w39 : WindowState := (1260640658900693787753806914370045617212415, 131073, 2520109156303148929510206030880371030097920, 131072, 3, [], [(131071, 65536), (63127, 32768), (15607, 8192), (8191, 4096), (191, 128), (11, 8)])
private def w40 : WindowState := (99233616134612895038564026470748086045632115603716769475105, 1048577, 198376275667191768787268715988134456307349014663523456778240, 1048576, 3, [], [(537847, 524288), (524287, 262144), (262111, 131072), (131071, 65536), (15607, 8192), (607, 512), (13, 8)])
private def w41 : WindowState := (351909489267162163132125704283564022636693369945, 262145, 703493771802170560191077398439746201919957237760, 262144, 3, [], [(262111, 131072), (131071, 65536), (67231, 65536), (15607, 8192), (607, 512), (13, 8)])
private def w42 : WindowState := (285631780956327907385869356198707486030861565947182765, 524289, 570999921557718774728529766518618666432647942299975680, 524288, 3, [], [(524287, 262144), (405781, 262144), (131071, 65536), (67231, 65536), (8191, 4096), (607, 512)])
private def w43 : WindowState := (1342597179313963027618549791056323552375495, 262145, 2683943397487221341224657392411435576852480, 262144, 3, [], [(131071, 65536), (67231, 65536), (15607, 8192), (8191, 4096), (607, 512), (13, 8)])
private def w44 : WindowState := (19969912381400886906613761375798717145, 131073, 39920624070193082776425770353573232640, 131072, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (607, 512), (191, 128), (11, 8), (13, 8)])
private def w45 : WindowState := (152359502722958449287895578547495, 65537, 304570190965218221866041338757120, 65536, 3, [], [(15607, 8192), (8191, 4096), (607, 512), (191, 128), (11, 8), (13, 8)])
private def w46 : WindowState := (152359502722958449287895578547495, 32769, 304570190965218221866041338757120, 32768, 3, [], [(15607, 8192), (8191, 4096), (607, 512), (191, 128), (11, 8), (13, 8)])
private def w47 : WindowState := (987321989256343875317656760253691005215935, 131073, 1973719523747417511169448905784319289589760, 131072, 3, [], [(131071, 65536), (39727, 32768), (19423, 16384), (8191, 4096), (1951, 1024), (11, 8)])
private def w48 : WindowState := (1670869802897104112605567539673670299083055, 131073, 3340140732495629634286759686711924951613440, 131072, 3, [], [(131071, 65536), (67231, 65536), (19423, 16384), (8191, 4096), (1951, 1024), (13, 8)])
private def w49 : WindowState := (189612265098226562473172026791055, 65537, 379034558515402277135186248335360, 65536, 3, [], [(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (11, 8), (13, 8)])
private def w50 : WindowState := (189612265098226562473172026791055, 32769, 379034558515402277135186248335360, 32768, 3, [], [(19423, 16384), (8191, 4096), (1951, 1024), (191, 128), (11, 8), (13, 8)])
private def w51 : WindowState := (1191826918717228411753135, 4097, 2382046283271967258705920, 4096, 2, [], [(1951, 1024), (607, 512), (191, 128), (11, 8), (13, 8)])
private def w52 : WindowState := (1199052236115211656047781174903517501615997005, 33554433, 2397008392707788606446821745530460777343877120, 33554432, 4, [], [(1048573, 524288), (262111, 131072), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)])
private def w53 : WindowState := (1452863116448445630938469199503840929382765235, 4194305, 2904397655486224218534975429480711320670044160, 4194304, 3, [], [(1270531, 1048576), (524287, 262144), (262111, 131072), (607, 512), (61, 32), (11, 8)])
private def w54 : WindowState := (2181073711949538643076290218022255, 262145, 4360141182855276492957683558645760, 262144, 3, [], [(262111, 131072), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)])
private def w55 : WindowState := (2180083333492315098247432999782233603185, 524289, 4358161743699930849162725617195422842880, 524288, 3, [], [(524287, 262144), (499711, 262144), (8191, 4096), (1663, 1024), (607, 512), (191, 128), (11, 8)])
private def w56 : WindowState := (8321183437358747412646894705, 262145, 16634649244808618044796436480, 262144, 3, [], [(8191, 4096), (1663, 1024), (607, 512), (191, 128), (61, 32), (11, 8)])
private def w57 : WindowState := (610880019844812102385, 2049, 1220310595938507816960, 2048, 2, [], [(607, 512), (191, 128), (61, 32), (11, 8), (13, 8)])
private def w58 : WindowState := (1006392124950267055, 257, 2007089795951493120, 256, 2, [547], [(191, 128), (61, 32), (19, 16), (11, 8), (13, 8)])
private def w59 : WindowState := (782263787875378249219086269977015, 16385, 1563693937140022015332151921213440, 16384, 2, [], [(9151, 8192), (8191, 4096), (7243, 4096), (61, 32)])
private def w60 : WindowState := (1440884800424214550405, 4097, 2879170312292416880640, 4096, 2, [], [(1811, 1024), (61, 32), (11, 8), (13, 8)])
private def w61 : WindowState := (754594698132210685626956404289965, 65537, 1508460803608772227187245464944640, 65536, 3, [], [(16381, 8192), (3623, 2048), (1951, 1024), (11, 8), (13, 8)])
private def w62 : WindowState := (5727051187219737346137345781241849775666073078105, 262145, 11448787726711353369687449000375632851111279329280, 262144, 3, [], [(231871, 131072), (262111, 131072), (131071, 65536), (15607, 8192), (11, 8), (13, 8)])
private def w63 : WindowState := (94232211254648019205792027369539763705, 131073, 188375444831223609351259103855923691520, 131072, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (3623, 2048), (11, 8), (13, 8)])
private def w64 : WindowState := (718940202292253963163415457038855, 131073, 1437190588617123484430382567260160, 131072, 3, [], [(15607, 8192), (8191, 4096), (3623, 2048), (11, 8), (13, 8)])
private def w65 : WindowState := (421556744026153838652578176563415, 65537, 842719648066626994458409870295040, 65536, 3, [], [(8191, 4096), (4831, 4096), (6863, 4096), (1951, 1024)])
private def w66 : WindowState := (30583234605936547806886849777870619322635605, 524289, 61138388210691716457270658576102581747056640, 524288, 3, [], [(524287, 262144), (131071, 65536), (9661, 8192), (6143, 4096), (1951, 1024), (11, 8), (13, 8)])
private def w67 : WindowState := (17665579733115538426386338501904161605, 65537, 35314647143499958259423360442716651520, 65536, 3, [], [(24571, 16384), (15607, 8192), (4831, 4096), (11, 8), (13, 8)])
private def w68 : WindowState := (46066544012550264639989017465, 8193, 92080381126161166352536043520, 8192, 2, [], [(4831, 4096), (6143, 4096), (1951, 1024), (11, 8), (13, 8)])
private def w69 : WindowState := (794049061323348283962465046250112639172857575267497799365, 262145, 1587368778236899214248739225079565608956310375270438666240, 262144, 3, [], [(251263, 131072), (131071, 65536), (49141, 32768), (15607, 8192), (16381, 8192), (11, 8)])
private def w70 : WindowState := (672325515035843132494519486036105948941075611321879050800086185, 524289, 1344034016978539067637763965026563347814393816767683917051330560, 524288, 3, [], [(524287, 262144), (405781, 262144), (131071, 65536), (49141, 32768), (16381, 8192), (151, 128), (11, 8)])
private def w71 : WindowState := (827477939321323287092817074418492096322890438520302333494499355, 524289, 1654195713204355775554171033878847197310023159098687897909329920, 524288, 3, [], [(524287, 262144), (499423, 262144), (131071, 65536), (49141, 32768), (16381, 8192), (151, 128), (11, 8), (13, 8)])
private def w72 : WindowState := (3160230759496417235973720946777331478064249711527355, 262145, 6317533662748739231440792254678607396826884771676160, 262144, 3, [], [(131071, 65536), (49141, 32768), (15607, 8192), (16381, 8192), (151, 128), (11, 8), (13, 8)])
private def w73 : WindowState := (24110831225033891829418566630126660192294632005, 65537, 48198956777563012935186708486012324499716833280, 65536, 3, [], [(49141, 32768), (15607, 8192), (16381, 8192), (151, 128), (11, 8), (13, 8)])
private def w74 : WindowState := (78106202029972928517108267865, 8193, 156109785220511646266551173120, 8192, 2, [], [(8191, 4096), (6143, 4096), (1951, 1024), (151, 128), (11, 8), (13, 8)])
private def w75 : WindowState := (518853244468734004822720072480135, 65537, 1037193413005079377794965994209280, 65536, 3, [], [(8447, 8192), (8191, 4096), (4831, 4096), (1951, 1024), (13, 8)])
private def w76 : WindowState := (15703696141612865083100065817022103235, 65537, 31392074963634289229251369622474588160, 65536, 3, [], [(15607, 8192), (16381, 8192), (4831, 4096), (11, 8), (13, 8)])
private def w77 : WindowState := (21723423253048296738276580512700485035, 65537, 43425905277972000109104832889550274560, 65536, 3, [], [(36607, 32768), (9661, 8192), (8191, 4096), (1951, 1024)])
private def w78 : WindowState := (593422658318034712985947510386005, 32769, 1186240856587958919064271003320320, 32768, 3, [], [(9661, 8192), (8191, 4096), (1951, 1024), (11, 8), (13, 8)])
private def w79 : WindowState := (61424558360214751370039075705, 8193, 122773841501548221803381391360, 8192, 2, [], [(8191, 4096), (4831, 4096), (1951, 1024), (11, 8), (13, 8)])
private def w80 : WindowState := (1552272913101956150105, 4097, 3101622764677040701440, 4096, 2, [], [(1951, 1024), (151, 128), (11, 8), (13, 8)])
private def w81 : WindowState := (11582947847347264370655774405148500450390953047966219945, 4194305, 23155298865443916271170715308736138746539435271420641280, 4194304, 3, [], [(4194271, 2097152), (786271, 524288), (16381, 8192), (1663, 1024), (151, 128), (61, 32), (11, 8)])
private def w82 : WindowState := (2761611695416739731566170713611137775883092210295, 2097153, 5520695573735779718428064586353993910394803978240, 2097152, 3, [], [(786271, 524288), (131071, 65536), (16381, 8192), (1663, 1024), (151, 128), (61, 32), (11, 8)])
private def w83 : WindowState := (3512289904392683605991026902443480397831145, 524289, 7021355935014574750758089549613866334289920, 524288, 3, [], [(131071, 65536), (24571, 16384), (16381, 8192), (1663, 1024), (151, 128), (61, 32), (11, 8)])
private def w84 : WindowState := (1090588491818716873096074905789845, 16385, 2180070591427638246478841779322880, 16384, 2, [], [(16381, 8192), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)])
private def w85 : WindowState := (329063585383485964066668689985240487048868669695, 131073, 657819421311942498496617145193687957092580720640, 131072, 3, [], [(131071, 65536), (49141, 32768), (31231, 16384), (8191, 4096), (1663, 1024), (151, 128), (11, 8)])
private def w86 : WindowState := (66576429510940533123501306745, 16385, 133077193958468944358371491840, 16384, 2, [], [(8191, 4096), (6143, 4096), (1663, 1024), (151, 128), (61, 32), (11, 8)])
private def w87 : WindowState := (857664496821784342166227880493365, 262145, 1714534683883194662595339107696640, 262144, 3, [], [(16381, 8192), (4831, 4096), (1663, 1024), (61, 32), (11, 8)])
private def w88 : WindowState := (1635170007950744569329922650368615, 65537, 3268730756137219857293226163568640, 65536, 3, [], [(31231, 16384), (8191, 4096), (4831, 4096), (1663, 1024), (11, 8)])
private def w89 : WindowState := (52357273476697658394861600665, 32769, 104659668165254221865177579520, 32768, 3, [], [(8191, 4096), (4831, 4096), (1663, 1024), (61, 32), (11, 8)])
private def w90 : WindowState := (1323131652736316287865, 4097, 2644006291200100270080, 4096, 2, [], [(1663, 1024), (151, 128), (61, 32), (11, 8)])
private def w91 : WindowState := (1204805160288846622292327745420375257563465, 131073, 2408490944901031572383669304274674945884160, 131072, 3, [], [(131071, 65536), (8443, 8192), (16381, 8192), (4831, 4096), (61, 32), (13, 8)])
private def w92 : WindowState := (66461938851057580800693228505, 8193, 132837271132822666213494620160, 8192, 2, [], [(8191, 4096), (4831, 4096), (2111, 2048), (61, 32), (13, 8)])
private def w93 : WindowState := (705291898968123408276962892130629152408259499290723957265, 1048577, 1409937461503799451902203890020599063145832911488879165440, 1048576, 3, [], [(524287, 262144), (131071, 65536), (49141, 32768), (16381, 8192), (4831, 4096), (2683, 2048), (13, 8)])
private def w94 : WindowState := (10263445804735275360614293443408182515869628945, 65537, 20517290417102041128996699845019597896983511040, 65536, 3, [], [(49141, 32768), (16381, 8192), (4831, 4096), (2683, 2048), (13, 8)])
private def w95 : WindowState := (1424494897448320190362551086239898799090355, 131073, 2847630865110293898427343851033727745392640, 131072, 3, [], [(131071, 65536), (24571, 16384), (8191, 4096), (4831, 4096), (2287, 2048), (61, 32)])
private def w96 : WindowState := (10868116497534314916057335995299485005, 32769, 21725699349291182696741820152540037120, 32768, 3, [], [(24571, 16384), (8191, 4096), (4831, 4096), (2287, 2048), (61, 32)])
private def w97 : WindowState := (1819604383528535989385, 4097, 3635508650400137871360, 4096, 2, [], [(2287, 2048), (151, 128), (61, 32)])
private def w98 : WindowState := (795629376269582855, 4097, 1588946088461598720, 4096, 2, [], [(151, 128), (61, 32), (11, 8), (13, 8)])
private def w99 : WindowState := (795629376269582855, 2049, 1588946088461598720, 2048, 2, [], [(151, 128), (61, 32), (11, 8), (13, 8)])
private def w100 : WindowState := (795629376269582855, 1025, 1588946088461598720, 1024, 2, [], [(151, 128), (61, 32), (11, 8), (13, 8)])
private def w101 : WindowState := (10346113446288442719211327895225259332356705765, 524289, 20682694255976890186131272951700468158410260480, 524288, 3, [], [(524287, 262144), (131071, 65536), (15583, 8192), (8191, 4096), (1663, 1024), (1051, 1024), (19, 16)])
private def w102 : WindowState := (674867590344267825505, 513, 1346757253083451883520, 512, 2, [547], [(487, 256), (263, 256), (19, 16), (13, 8)])
private def w103 : WindowState := (8848369808263240566899418732374918119419745, 65537, 17688436663119492636554700785290011821998080, 65536, 3, [], [(63127, 32768), (8191, 4096), (6121, 4096), (487, 256), (11, 8)])
private def w104 : WindowState := (18371927687659340762971053791105436545859385, 131073, 36726314318660469820974808980635097413713920, 131072, 3, [], [(131071, 65536), (8191, 4096), (6121, 4096), (607, 512), (487, 256), (11, 8), (13, 8)])
private def w105 : WindowState := (140167754023844639645467371051608948935, 65537, 280199541615756758277700874180870799360, 65536, 3, [], [(8191, 4096), (6121, 4096), (607, 512), (487, 256), (11, 8), (13, 8)])
private def w106 : WindowState := (285500372366709960628960451832425230338224369751967877536051505255005585, 16777217, 570739750746924620342671277414488475457949264023226007861198349045596160, 16777216, 4, [], [(4194271, 2097152), (1566847, 1048576), (524287, 262144), (155383, 131072), (487, 256), (11, 8), (13, 8)])
private def w107 : WindowState := (82861828331564113617057814070495103009415899256115215, 262145, 165647446251430170895113275586701992059342466811166720, 262144, 3, [], [(155383, 131072), (131071, 65536), (12241, 8192), (487, 256), (11, 8), (13, 8)])
private def w108 : WindowState := (533274736178115454181331381621510094472470600105, 131073, 1066052143408781926679151492989638521722587054080, 131072, 3, [], [(131071, 65536), (19423, 16384), (12241, 8192), (487, 256), (11, 8), (13, 8)])
private def w109 : WindowState := (209473016360137008167521192655688578185, 16385, 418725926325695097025831799526638223360, 16384, 2, [], [(12241, 8192), (607, 512), (487, 256), (11, 8), (13, 8)])
private def w110 : WindowState := (4612161049410183883359859868060735436814876110668378643766159285, 8388609, 9220105480019662284648743077273104687763888684382774954683269120, 8388608, 4, [], [(1994623, 1048576), (155383, 131072), (131071, 65536), (16381, 8192), (3061, 2048), (11, 8), (13, 8)])
private def w111 : WindowState := (113535983441273626792138432473941845137108811315, 32769, 226964861727783452675086445515334518816961986560, 32768, 3, [], [(19423, 16384), (15583, 8192), (16381, 8192), (3061, 2048), (11, 8), (13, 8)])
private def w112 : WindowState := (22899486035589714041082726850450735, 8193, 45769281544553537778128205517946880, 8192, 2, [], [(8191, 4096), (3061, 2048), (607, 512), (487, 256), (11, 8), (13, 8)])
private def w113 : WindowState := (2795688687045502874018157349585, 4097, 5587070501044133029556665712640, 4096, 2, [], [(3061, 2048), (607, 512), (487, 256), (11, 8), (13, 8)])
private def w114 : WindowState := (34945097258728423848722297476534155260104285, 131073, 69857621504400022039714751510109235194101760, 131072, 3, [], [(131071, 65536), (15583, 8192), (8191, 4096), (2287, 2048), (1531, 1024), (607, 512)])
private def w115 : WindowState := (17109155362101821630825284647821245, 8193, 34199907306968809417490964802437120, 8192, 2, [], [(8191, 4096), (2287, 2048), (1531, 1024), (607, 512), (487, 256)])
private def w116 : WindowState := (596554723463215697114935, 1025, 1191023141635983629352960, 1024, 2, [], [(607, 512), (487, 256), (383, 256), (11, 8), (13, 8)])
private def w117 : WindowState := (335679038714450522962358661719172391765, 65537, 671035481272474299875079233784281825280, 65536, 3, [], [(15583, 8192), (8191, 4096), (3061, 2048), (571, 512), (19, 16)])
private def w118 : WindowState := (4808334828280747901096747373775067817043105, 32769, 9612035862361847540463004375124094159421440, 32768, 3, [], [(9133, 8192), (16381, 8192), (1531, 1024), (487, 256), (19, 16)])
private def w119 : WindowState := (599531457261926695965942775792835885079545580565, 131073, 1198498036062169001804081718774657426592534364160, 131072, 3, [], [(131071, 65536), (15583, 8192), (9133, 8192), (8191, 4096), (1531, 1024), (19, 16)])
private def w120 : WindowState := (4574096918936505374689616893079597203649515, 65537, 9143814362046577467377332449147471821537280, 65536, 3, [], [(15583, 8192), (9133, 8192), (8191, 4096), (1531, 1024), (19, 16)])
private def w121 : WindowState := (982791966166747441705, 513, 1958919640848657285120, 512, 2, [547], [(487, 256), (383, 256), (19, 16), (11, 8), (13, 8)])
private def w122 : WindowState := (3466348890881935209379678617761498950450405, 65537, 6929454195924988455133028368785165716029440, 65536, 3, [], [(15607, 8192), (16381, 8192), (1213, 1024), (571, 512), (383, 256)])
private def w123 : WindowState := (9747585669177194061833704119796729741450848029554705, 131073, 19486093806178919149577667032747170501736504921948160, 131072, 3, [], [(131071, 65536), (48991, 32768), (19423, 16384), (8191, 4096), (4567, 4096), (1951, 1024)])
private def w124 : WindowState := (1518008291028996002267788386917525887553905, 32769, 3034517829855607920044573677473356411043840, 32768, 3, [], [(19423, 16384), (8191, 4096), (4567, 4096), (1951, 1024), (1531, 1024)])
private def w125 : WindowState := (78155191835915976021612953041112386735, 8193, 156225176578233521419098727217532764160, 8192, 2, [], [(8191, 4096), (4567, 4096), (1951, 1024), (1531, 1024), (607, 512)])
private def w126 : WindowState := (2089247522706419274355444543255, 4097, 4174793372432715993346065039360, 4096, 2, [], [(1951, 1024), (1531, 1024), (571, 512), (607, 512)])
private def w127 : WindowState := (9187623101060428001291161026414459852681738685, 65537, 18366317920402103249641468737568816803914711040, 65536, 3, [], [(12241, 8192), (8191, 4096), (4567, 4096), (607, 512), (61, 32)])
private def w128 : WindowState := (3277901930806944848181453483805, 4097, 6548779357781237895300026204160, 4096, 2, [], [(3061, 2048), (571, 512), (607, 512), (61, 32)])
private def w129 : WindowState := (44492021401786919118838893418023193473796524207344670101395, 131073, 88942353180036795905203720439159925965995610303057174200320, 131072, 3, [], [(131071, 65536), (24481, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (1213, 1024), (11, 8)])
private def w130 : WindowState := (1132738007053069102946758885702687233383366845, 8193, 2264119892879295057479001700517121513215754240, 8192, 2, [], [(8191, 4096), (6121, 4096), (1663, 1024), (1951, 1024), (1213, 1024), (11, 8)])
private def w131 : WindowState := (1224958364400853587505, 1025, 2440621191877015633920, 1024, 2, [], [(607, 512), (383, 256), (61, 32), (11, 8), (13, 8)])
private def w132 : WindowState := (2018053318617551215, 513, 4014179591902986240, 512, 2, [547], [(383, 256), (61, 32), (19, 16), (11, 8), (13, 8)])
private def w133 : WindowState := (5269068717017105, 257, 10453592687247360, 256, 2, [547], [(61, 32), (19, 16), (11, 8), (13, 8)])
private def w134 : WindowState := (97133133830549551486270022709205, 131073, 194176327981409074585159996538880, 131072, 3, [], [(131071, 65536), (16381, 8192), (1487, 1024), (43, 32), (19, 16), (13, 8)])
private def w135 : WindowState := (5640998937161577870993527385473748855239661606591569117149585, 33554433, 11276841219505974168382106070858609279433806146608178481070080, 33554432, 4, [], [(1866751, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (5503, 4096), (31, 16), (13, 8)])
private def w136 : WindowState := (2881847229044432785685143718906797441383035474395, 524289, 5761051470001366408548745375861065380606729256960, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (1823, 1024), (31, 16), (13, 8)])
private def w137 : WindowState := (10485459102957591978432326368870005385, 262145, 20961221858047830073618262501212815360, 262144, 3, [], [(262111, 131072), (131071, 65536), (5503, 4096), (1823, 1024), (31, 16), (13, 8)])
private def w138 : WindowState := (12135888201072649009204794354406679423214180361113725409618812201331733652377432602491048039897935, 268435457, 24260683191585063178381323668147950158359659170488704598124981034488014141265710672691684735713280, 268435456, 4, [], [(260045791, 134217728), (59736031, 33554432), (4194271, 2097152), (2096893, 1048576), (1048573, 524288), (5503, 4096), (13, 8)])
private def w139 : WindowState := (781241624515494806815555801788939241857433093655452686073760614205005356349390735, 33554433, 1561769097098517884303994349658257884054990796580580103169384227248958445054853120, 33554432, 4, [], [(8126431, 4194304), (4194271, 2097152), (1866751, 1048576), (2096893, 1048576), (1048573, 524288), (5503, 4096), (13, 8)])
private def w140 : WindowState := (10930820551860979049668569993387971459217363288238089524990395, 2097153, 21851630655531291338470896688095391217696120640060433492869120, 2097152, 3, [], [(1866751, 1048576), (1048447, 524288), (1048573, 524288), (253951, 131072), (131071, 65536), (5503, 4096), (13, 8)])
private def w141 : WindowState := (5326245986089832782589126167971230855238295, 524289, 10647588181006551862061359284438019898081280, 524288, 3, [], [(524287, 262144), (253951, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (13, 8)])
private def w142 : WindowState := (10159027376398485529088316452575079785, 262145, 20308662759793380474207609719158210560, 262144, 3, [], [(253951, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (13, 8)])
private def w143 : WindowState := (40003888058714025654903176016535, 131073, 79970477727260980319932938977280, 131072, 3, [], [(131071, 65536), (8191, 4096), (5503, 4096), (1823, 1024), (31, 16), (13, 8)])
private def w144 : WindowState := (305207773334406738751540585, 131073, 610126325433814852294410240, 131072, 3, [], [(8191, 4096), (5503, 4096), (1823, 1024), (31, 16), (13, 8)])
private def w145 : WindowState := (407701494337312664253572554241495, 2097153, 815030107054836396486492180971520, 2097152, 3, [], [(131071, 65536), (126943, 65536), (1663, 1024), (43, 32), (19, 16)])
private def w146 : WindowState := (3211689453828195837923891465, 262145, 6420390936592799947114414080, 262144, 3, [], [(131071, 65536), (3967, 2048), (1663, 1024), (43, 32), (19, 16)])
private def w147 : WindowState := (12092807121605863451663052633445, 32769, 24174169864620988620229092311040, 32768, 3, [], [(16381, 8192), (14591, 8192), (1663, 1024), (43, 32), (31, 16)])
private def w148 : WindowState := (50594307763024228498295, 8193, 101127629419619454812160, 8192, 2, [], [(8191, 4096), (1663, 1024), (43, 32), (31, 16), (19, 16)])
private def w149 : WindowState := (6176816965330756745, 4097, 12344681325637140480, 4096, 2, [], [(1663, 1024), (43, 32), (31, 16), (19, 16)])
private def w150 : WindowState := (17109863293790416072362124150671110905, 1048577, 34204063595441482903928605842792775680, 1048576, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (3967, 2048), (2063, 2048), (19, 16), (13, 8)])
private def w151 : WindowState := (32634536606458706915033415191815, 524289, 65239073935397115524155818639360, 524288, 3, [], [(131071, 65536), (8191, 4096), (3967, 2048), (2063, 2048), (19, 16), (13, 8)])
private def w152 : WindowState := (248983654709727605000598265, 131073, 497734633906533168977018880, 131072, 3, [], [(8191, 4096), (3967, 2048), (2063, 2048), (19, 16), (13, 8)])
private def w153 : WindowState := (2836878365061925988881171839745, 32769, 5670985852310263012662360145920, 32768, 3, [], [(8191, 4096), (7933, 4096), (2963, 2048), (43, 32)])
private def w154 : WindowState := (269225568579369093932293831832471332778817955, 1048577, 538204549202981052569762977404260739962634240, 1048576, 3, [], [(131071, 65536), (63463, 32768), (8191, 4096), (5503, 4096), (6143, 4096), (19, 16), (13, 8)])
private def w155 : WindowState := (538387461802435417290533135136230695622897155, 262145, 1076277700810941846093488415019116142830551040, 262144, 3, [], [(262111, 131072), (63463, 32768), (5503, 4096), (6143, 4096), (19, 16), (13, 8)])
private def w156 : WindowState := (32366004627929290805731624528983835, 65537, 64700851575430089321081533135585280, 65536, 3, [], [(8191, 4096), (5503, 4096), (7933, 4096), (6143, 4096), (19, 16), (13, 8)])
private def w157 : WindowState := (225038097994223186258882001216953196477297090825437828795095, 262145, 449867754091161378368121975548146733915688749049692899246080, 262144, 3, [], [(206281, 131072), (131071, 65536), (49141, 32768), (16381, 8192), (5503, 4096), (19, 16)])
private def w158 : WindowState := (1642157771132762605631387323354030266745, 32769, 3282654903037518441126107387247911239680, 32768, 3, [], [(24571, 16384), (16381, 8192), (5503, 4096), (3967, 2048), (19, 16), (13, 8)])
private def w159 : WindowState := (14734475587172045705, 4097, 29437317007288565760, 4096, 2, [], [(3967, 2048), (43, 32), (19, 16), (13, 8)])
private def w160 : WindowState := (3714261554618615, 2049, 7418678681272320, 2048, 2, [], [(43, 32), (31, 16), (19, 16), (13, 8)])
private def w161 : WindowState := (3714261554618615, 1025, 7418678681272320, 1024, 2, [], [(43, 32), (31, 16), (19, 16), (13, 8)])
private def w162 : WindowState := (407977724355721879146838147230472774435, 65537, 815555687970713757454748794277572116480, 65536, 3, [], [(16381, 8192), (3967, 2048), (3631, 2048), (823, 512), (127, 64), (11, 8)])
private def w163 : WindowState := (256490231974053612535, 513, 511743153135503278080, 512, 2, [547], [(227, 128), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w164 : WindowState := (1751817743425191081340255555, 1048577, 3502031419959709062062407680, 1048576, 3, [], [(8191, 4096), (991, 512), (191, 128), (127, 64), (103, 64), (19, 16), (11, 8)])
private def w165 : WindowState := (215813366991384317155, 513, 430941602640423813120, 512, 2, [547], [(191, 128), (127, 64), (103, 64), (31, 16), (19, 16), (11, 8)])
private def w166 : WindowState := (320398023312977994309028074096201335180749683964659219372008305, 8388609, 640503030171433569759006973819151259679289868015843540027310080, 8388608, 4, [], [(4194271, 2097152), (1048447, 524288), (524287, 262144), (126943, 65536), (1051, 1024), (823, 512), (127, 64), (19, 16)])
private def w167 : WindowState := (72859612820759247514935044931897699519889437741265, 524289, 145652419043035096548121090005080777287414767943680, 524288, 3, [], [(524287, 262144), (131071, 65536), (126943, 65536), (8191, 4096), (1051, 1024), (823, 512), (127, 64), (19, 16)])
private def w168 : WindowState := (286942091486500407132715625483985170177408815, 262145, 573617655055481678153110793705634045131489280, 262144, 3, [], [(262111, 131072), (131071, 65536), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)])
private def w169 : WindowState := (8352229116397004687418174447457615, 65537, 16696509127810786345668706849259520, 65536, 3, [], [(8191, 4096), (3967, 2048), (1051, 1024), (823, 512), (127, 64), (19, 16)])
private def w170 : WindowState := (244568520795382953214045, 1025, 488256835791600180264960, 1024, 2, [], [(823, 512), (263, 256), (127, 64), (31, 16), (19, 16)])
private def w171 : WindowState := (2884459633804033397077633162495, 65537, 5766211673276953476091682488320, 65536, 3, [], [(13183, 8192), (1213, 1024), (263, 256), (127, 64), (31, 16)])
private def w172 : WindowState := (218801458985362466591643265, 16385, 437364356286176689630740480, 16384, 2, [], [(1213, 1024), (263, 256), (127, 64), (103, 64), (31, 16)])
private def w173 : WindowState := (297167096956722907915, 513, 592544703630582743040, 512, 2, [547], [(263, 256), (127, 64), (103, 64), (31, 16), (19, 16)])
private def w174 : WindowState := (711538521330739655987937122082474625896987933697541731964007783024858807508615, 16777217, 1422426538769740546683329031796675591088228989970092858241969542717751238328320, 16777216, 4, [], [(12534271, 8388608), (2096893, 1048576), (131071, 65536), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)])
private def w175 : WindowState := (45630223569880634490521932019441210486397485495366314568056270661436115, 33554433, 91218734343542180606551818248533119985380976771061133142701777050664960, 33554432, 4, [], [(1685503, 1048576), (1048447, 524288), (131071, 65536), (24481, 16384), (7927, 4096), (127, 64), (19, 16), (11, 8)])
private def w176 : WindowState := (27072169892240259726931326743079787153388327101978646474112636205, 1048577, 54119559694632691827816379105913198654753104573505095889835786240, 1048576, 3, [], [(1048447, 524288), (131071, 65536), (24481, 16384), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)])
private def w177 : WindowState := (25821209743783195265884996326070642725276840032904521138515, 1048577, 51618735211124149054427476714069938284734297336162686074880, 1048576, 3, [], [(131071, 65536), (24481, 16384), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)])
private def w178 : WindowState := (25082274955460986278289525655604638581179649478395365434257281021373226288651609995, 33554433, 50141621017944099885827448576015507199550389398109812052733618073464500436997242880, 33554432, 4, [], [(1685503, 1048576), (1048573, 524288), (524221, 262144), (24481, 16384), (7927, 4096), (127, 64), (19, 16), (11, 8)])
private def w179 : WindowState := (51636312434884582358694007614367039508091323159696934792115, 262145, 103224868191972144752152212344957730588442048213014785556480, 262144, 3, [], [(262111, 131072), (24481, 16384), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)])
private def w180 : WindowState := (197001699413166873418872186265998143946996971358305965, 65537, 393819696129792396960658849442061907079576853455831040, 65536, 3, [], [(24481, 16384), (8191, 4096), (7927, 4096), (823, 512), (127, 64), (19, 16), (11, 8)])
private def w181 : WindowState := (430545399440491288286014402262558665724283279219943795, 65537, 860670248416322702678828979680911701510729514226810880, 65536, 3, [], [(53503, 32768), (12241, 8192), (8191, 4096), (7927, 4096), (823, 512), (127, 64)])
private def w182 : WindowState := (1654077130647353815718028919650445, 4097, 3304846202985180494225284037345280, 4096, 2, [], [(3061, 2048), (991, 512), (823, 512), (127, 64), (19, 16), (11, 8)])
private def w183 : WindowState := (262236460400445314569906014895, 32769, 524201061206995770553789317120, 32768, 3, [], [(1213, 1024), (823, 512), (383, 256), (127, 64), (31, 16), (11, 8)])
private def w184 : WindowState := (20469643826848315619868318323214835001894079946837105, 131073, 40920166105380141814382614402871071983462098361384960, 131072, 3, [], [(131071, 65536), (48991, 32768), (62983, 32768), (19423, 16384), (823, 512), (11, 8)])
private def w185 : WindowState := (138129331568665286892450835384035843310267276555, 65537, 276128767702605910957907305276249623529720381440, 65536, 3, [], [(63487, 32768), (48991, 32768), (16381, 8192), (607, 512), (823, 512), (127, 64), (11, 8)])
private def w186 : WindowState := (44410411812734306351201163072174991915, 32769, 88775850076107252836483952880008560640, 32768, 3, [], [(16381, 8192), (1531, 1024), (607, 512), (823, 512), (127, 64), (31, 16), (11, 8)])
private def w187 : WindowState := (6320123939168265752587494390152095154294289624203375284417692682750822352931618527924695, 33554433, 12634470365661301364459349961371332903067770151413777830569878631848245017046689031127040, 33554432, 4, [], [(25083391, 16777216), (1048573, 524288), (524221, 262144), (155383, 131072), (131071, 65536), (63487, 32768), (823, 512), (127, 64), (11, 8)])
private def w188 : WindowState := (240292754743412487987051773341118038122785464022047220453437468131504158365, 524289, 480365369689179769340129146482049771462564978245976440264678624161830010880, 524288, 3, [], [(524287, 262144), (524221, 262144), (155383, 131072), (131071, 65536), (63487, 32768), (48991, 32768), (823, 512), (127, 64), (11, 8)])
private def w189 : WindowState := (21466855004647059386756648834922956186173907560852615, 131073, 42913439927865782269070774410003827669900170373365760, 131072, 3, [], [(131071, 65536), (63487, 32768), (48991, 32768), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (11, 8)])
private def w190 : WindowState := (2579746337368929524132793779713004751631495, 65537, 5156936175384081932454192639599383318364160, 65536, 3, [], [(48991, 32768), (19423, 16384), (8191, 4096), (823, 512), (127, 64), (31, 16), (11, 8)])
private def w191 : WindowState := (52657556232143241087807837760262185945, 65537, 105260780849609771645456250808282644480, 65536, 3, [], [(19423, 16384), (8191, 4096), (1531, 1024), (823, 512), (127, 64), (31, 16), (11, 8)])
private def w192 : WindowState := (2711092840042384857530136320870215, 16385, 5419109392998855624251248497131520, 16384, 2, [], [(8191, 4096), (1531, 1024), (607, 512), (823, 512), (127, 64), (31, 16), (11, 8)])
private def w193 : WindowState := (344133122345314929748218555136564704349270345875809455035349683799345, 67108865, 687951664124410763240464259360860485038191599179074090367532002181120, 67108864, 4, [], [(67108351, 33554432), (18563071, 16777216), (1048447, 524288), (98047, 65536), (7927, 4096), (1213, 1024), (127, 64)])
private def w194 : WindowState := (276248597461520767061143907117123679638401735720624945, 16777217, 552244631294835986636795997244028397379964432264724480, 16777216, 4, [], [(1048447, 524288), (131071, 65536), (98047, 65536), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w195 : WindowState := (144815730282791819369892821029375758826769204033994671860045, 524289, 289498785106641510586714471267259054531319714610678396354560, 524288, 3, [], [(524287, 262144), (524221, 262144), (98047, 65536), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w196 : WindowState := (2010235728316050302038378724273243950647985, 131073, 4018599081607284560428814267751457703854080, 131072, 3, [], [(98047, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w197 : WindowState := (77890424481183146908863549801512912612930269148868777509965, 1048577, 155709529326287600994420838331737246040344285143080286289920, 1048576, 3, [], [(524221, 262144), (210943, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (11, 8)])
private def w198 : WindowState := (122207311640034316539466195979447820212826120051781500090255992785, 8388609, 244302880972698565717759979353841234098350650188680482173212426240, 8388608, 4, [], [(1568767, 1048576), (524287, 262144), (210943, 131072), (262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (127, 64), (11, 8)])
private def w199 : WindowState := (77900230971224099269978394483978704430183781308366060791855, 1048577, 155729133289752573814458211382333929617604802105015198023680, 1048576, 3, [], [(524287, 262144), (210943, 131072), (262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (11, 8)])
private def w200 : WindowState := (3534938219093717401102133364524851655955982890908351556077834300435252294174551965559529359945, 536870913, 7066645217847280059335628758044954440321638421205325032473559179515348946489640885426071797760, 536870912, 4, [], [(25100287, 16777216), (33554167, 16777216), (16777183, 8388608), (308101, 262144), (524221, 262144), (7927, 4096), (103, 64), (11, 8)])
private def w201 : WindowState := (250171387504832426799574020748164662749427566927088492587629283278247135, 8388609, 500114033425288986789488885182509549496812981062439835858695007198248960, 8388608, 4, [], [(4194271, 2097152), (524287, 262144), (308101, 262144), (524221, 262144), (7927, 4096), (383, 256), (103, 64), (11, 8)])
private def w202 : WindowState := (704375980424437587896765050690256642180097732655, 262145, 1408097644252906705483018514513372015186348605440, 262144, 3, [], [(262111, 131072), (131071, 65536), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)])
private def w203 : WindowState := (402718670344796808522710325272566370890728363714711322440215768342906815, 8388609, 805069096170013068878974396534659884193156653007620984449665454665891840, 8388608, 4, [], [(4194271, 2097152), (1048573, 524288), (308101, 262144), (210943, 131072), (8191, 4096), (7927, 4096), (383, 256), (11, 8)])
private def w204 : WindowState := (96004830955680470083917645750729554764953270372117705216602685835, 2097153, 191921829699357389989528815373279393532173098952637570165967421440, 2097152, 3, [], [(1048447, 524288), (524287, 262144), (308101, 262144), (210943, 131072), (131071, 65536), (7927, 4096), (383, 256), (11, 8)])
private def w205 : WindowState := (566871220355773462783734029047826328812588392015, 262145, 1133216905251515199919919185407416472238848737280, 262144, 3, [], [(210943, 131072), (131071, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (11, 8)])
private def w206 : WindowState := (2687319419728426460151481817589710627101105, 262145, 5372122009877101031173767376210825964421120, 262144, 3, [], [(131071, 65536), (8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)])
private def w207 : WindowState := (20502776508368948586273712854786418255, 131073, 40986038283364113091840876588522536960, 131072, 3, [], [(8191, 4096), (7927, 4096), (1213, 1024), (383, 256), (127, 64), (103, 64), (11, 8)])
private def w208 : WindowState := (307058824073017703948907758837032409707646731728832795, 4194305, 613836817177861285451287705533015213415344807283261440, 4194304, 3, [], [(4194271, 2097152), (13183, 8192), (16381, 8192), (1213, 1024), (991, 512), (383, 256), (127, 64), (11, 8)])
private def w209 : WindowState := (73209104531637966156432848243957629277566168645, 2097153, 146351218322955994616297585262237454656098795520, 2097152, 3, [], [(131071, 65536), (13183, 8192), (16381, 8192), (1213, 1024), (991, 512), (383, 256), (127, 64), (11, 8)])
private def w210 : WindowState := (2586448405243969797688118185289065, 8193, 5169782830898601550434015715000320, 8192, 2, [], [(8191, 4096), (1213, 1024), (991, 512), (383, 256), (127, 64), (103, 64), (11, 8)])
private def w211 : WindowState := (315767110883160761529498008215, 4097, 631077005724926947074464808960, 4096, 2, [], [(1213, 1024), (991, 512), (383, 256), (127, 64), (103, 64), (11, 8)])
private def w212 : WindowState := (215396245405164048386533665325459560258538787328955, 32769, 430578709958061548542733695504017798073727770951680, 32768, 3, [], [(26161, 16384), (19423, 16384), (16381, 8192), (7927, 4096), (1531, 1024), (11, 8)])
private def w213 : WindowState := (25877783045600049699575477642768348185, 8193, 51722084555283213555766246238563860480, 8192, 2, [], [(8191, 4096), (7927, 4096), (1531, 1024), (607, 512), (127, 64), (103, 64), (11, 8)])
private def w214 : WindowState := (398548595846759378319588994705, 2049, 796383832595212588894629396480, 2048, 2, [], [(1531, 1024), (607, 512), (991, 512), (127, 64), (103, 64), (11, 8)])
private def w215 : WindowState := (15619498650360848281607874632540423232596676606638382212965, 8388609, 31224715578687059147077496458906927019754923692433803837440, 8388608, 4, [], [(4194271, 2097152), (379501, 262144), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w216 : WindowState := (2367395517003063631397653018058566599307174078307249024800657862418092395, 268435457, 4732627012039212377354924165201618973716677151945354228178329798034063360, 268435456, 4, [], [(54001663, 33554432), (8126401, 4194304), (1048573, 524288), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (11, 8)])
private def w217 : WindowState := (36410740458968045211105711680458825857900213821480501577849538195, 1073741825, 72788198559167187542496768275882718613708896444560499357599662080, 1073741824, 4, [], [(6749383, 4194304), (1048573, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)])
private def w218 : WindowState := (36410740458968045211105711680458825857900213821480501577849538195, 536870913, 72788198559167187542496768275882718613708896444560499357599662080, 536870912, 4, [], [(6749383, 4194304), (1048573, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)])
private def w219 : WindowState := (2804346440592781462268881423574070383150520172024227526940679035474707555, 268435457, 5606129458597231068097190441786683413201493540341518240996400434585272320, 268435456, 4, [], [(67108351, 33554432), (7746217, 4194304), (1048573, 524288), (8191, 4096), (6121, 4096), (127, 64), (11, 8)])
private def w220 : WindowState := (1255357901868200846368386278180890335902958740713275869340938458906754005, 134217729, 2509568268742695887934143737154545548649491585123218038487193706687365120, 134217728, 4, [], [(18563071, 16777216), (12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (31, 16)])
private def w221 : WindowState := (1255357901868200846368386278180890335902958740713275869340938458906754005, 33554433, 2509568268742695887934143737154545548649491585123218038487193706687365120, 33554432, 4, [], [(18563071, 16777216), (12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (31, 16)])
private def w222 : WindowState := (67626628259311233920744378889726292373872768181152561951680218155, 33554433, 135191431070390498293285924719493925824857630521673246674213928960, 33554432, 4, [], [(12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w223 : WindowState := (67626628259311233920744378889726292373872768181152561951680218155, 16777217, 135191431070390498293285924719493925824857630521673246674213928960, 16777216, 4, [], [(12535807, 8388608), (1048573, 524288), (131071, 65536), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w224 : WindowState := (5394676885126839773517921813069257717023943347337156830165, 16777217, 10784421001852493137521404660911680030904879088900631429120, 16777216, 4, [], [(1048573, 524288), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w225 : WindowState := (5394676885126839773517921813069257717023943347337156830165, 4194305, 10784421001852493137521404660911680030904879088900631429120, 4194304, 3, [], [(1048573, 524288), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w226 : WindowState := (2804009461048663226853468401248137584129110155228377307005210045181738145, 268435457, 5605455808180776672780712781654289207251256944558976397217739561385328640, 268435456, 4, [], [(67108351, 33554432), (7746217, 4194304), (1048447, 524288), (524287, 262144), (6121, 4096), (127, 64), (11, 8)])
private def w227 : WindowState := (1134447982574971663936443142042415625440412531072751866004488258553357735, 134217729, 2267858968366220434473584659204863480691525328082996354065379926244065280, 134217728, 4, [], [(12535807, 8388608), (16777183, 8388608), (1048447, 524288), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w228 : WindowState := (44548062652994382543350144706610867292967728906203493805934587068459842872549848895501535, 1073741825, 89055404911779264117764422777611405782632898389426018753170614767367747591267850041425920, 1073741824, 4, [], [(536866807, 268435456), (13663231, 8388608), (16777183, 8388608), (1048447, 524288), (6121, 4096), (127, 64), (103, 64), (31, 16)])
private def w229 : WindowState := (82977867270148408603980138981866441396455581032417028914835830162358767083452505, 536870913, 165879886006622454703447456892532282946858764249448661674704640647793125611274240, 536870912, 4, [], [(67108351, 33554432), (13663231, 8388608), (16777183, 8388608), (1048447, 524288), (6121, 4096), (127, 64), (103, 64), (31, 16)])
private def w230 : WindowState := (112734977661165290219618932191825964455972683112143138716980666479825110242415705, 134217729, 225366902010646170940875027995789944185015039969572460379153543105987692504023040, 134217728, 4, [], [(67108351, 33554432), (18563071, 16777216), (16777183, 8388608), (1048447, 524288), (6121, 4096), (1213, 1024), (127, 64), (31, 16)])
private def w231 : WindowState := (1679894915927308215629064290252430199871438997393083592785354932649516455, 33554433, 3358254156064600885160688016832687892335890471123064687673354623668715520, 33554432, 4, [], [(18563071, 16777216), (16777183, 8388608), (1048447, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (31, 16)])
private def w232 : WindowState := (90496605649318920109127648666130200109208169132848955476459414105, 16777217, 180910474088803883600768666782776465680674538735995027529568092160, 16777216, 4, [], [(16777183, 8388608), (1048447, 524288), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w233 : WindowState := (2197993029631353242602383602271034388820315279964278871888423247422760185, 33554433, 4393976751209552091792570277209422993839830323160805436001673607097876480, 33554432, 4, [], [(32505793, 16777216), (12535807, 8388608), (1048447, 524288), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w234 : WindowState := (1255207053910418800381466515159097106263893293861859827959425718977514695, 33554433, 2509266711006320982889883911800415584775573448740163027135730303620874240, 33554432, 4, [], [(18563071, 16777216), (12535807, 8388608), (1048447, 524288), (524287, 262144), (131071, 65536), (1213, 1024), (127, 64), (31, 16)])
private def w235 : WindowState := (67618502019973893348868111055498150401078210273605042396240671545, 16777217, 135175186036358690139750786496998750248642759600359413955606609920, 16777216, 4, [], [(12535807, 8388608), (1048447, 524288), (524287, 262144), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w236 : WindowState := (5394028642908581262368518521025263902122791956960173556935, 8388609, 10783125111389604095703347282999129393864580536041985802240, 8388608, 4, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w237 : WindowState := (5394028642908581262368518521025263902122791956960173556935, 4194305, 10783125111389604095703347282999129393864580536041985802240, 4194304, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w238 : WindowState := (33548960736647507974767548998719519260010027414839663010908567515, 4194305, 67067240242821692580486346479284489002365329612034168922035978240, 4194304, 3, [], [(4194271, 2097152), (1554733, 1048576), (524287, 262144), (8191, 4096), (1213, 1024), (103, 64), (31, 16), (11, 8)])
private def w239 : WindowState := (7998758481902458847978003566941554148506385833161391576965, 4194305, 15990198118486758269489042789615096255647065715345635409920, 4194304, 3, [], [(1554733, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (1213, 1024), (103, 64), (31, 16), (11, 8)])
private def w240 : WindowState := (32756465091405452665025417710242994310489351989002942838545449185, 4194305, 65482974725274723464411865853789579813333077731434936585294970880, 4194304, 3, [], [(4194271, 2097152), (1518007, 1048576), (524287, 262144), (8191, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w241 : WindowState := (21578599500137649342213453370269698565612248157619130108455, 4194305, 43137437171131327018310750571663377145135649964581831311360, 4194304, 3, [], [(4194271, 2097152), (524287, 262144), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w242 : WindowState := (5144779509988183725422952730109642072630082357010105, 1048577, 10284844943563823952836332639290770161099625862266880, 1048576, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w243 : WindowState := (82004867611281678227227271147424092966276745865054051794139915268001929637874023870745, 134217729, 163934775339994755361073985651109392308865403515834302160088643308770594684004498145280, 134217728, 4, [], [(34473427, 33554432), (33554167, 16777216), (2096893, 1048576), (1213, 1024), (127, 64), (103, 64), (31, 16)])
private def w244 : WindowState := (128458340538758974722796330080929267242434214473115550182222645841134241967129785893405, 67108865, 256799255815983328979378437568553688095872964588450636963738596758525955330168995184640, 67108864, 4, [], [(54001663, 33554432), (33554167, 16777216), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (31, 16), (11, 8)])
private def w245 : WindowState := (2378784900360549539424301249406509337359373811749381684453359257494241278590435, 33554433, 4755395237746439238971940523324497706142406363412257758644966880252541020405760, 33554432, 4, [], [(33554167, 16777216), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w246 : WindowState := (70893874384083191200195828118948962057659598932954636735680526877458805, 16777217, 141722937005812191170168204537942878099150196882016498178258119237304320, 16777216, 4, [], [(4194271, 2097152), (2096893, 1048576), (783487, 524288), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w247 : WindowState := (16902549783760560822177639003047004368019996545992053621637830955, 4194305, 33789639061513461971509764874081337142452896922759539242628546560, 4194304, 3, [], [(2096893, 1048576), (783487, 524288), (131071, 65536), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w248 : WindowState := (9812906881132249560685183363519679245585113415, 524289, 19616784941795013337776818541127720186423541760, 524288, 3, [], [(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w249 : WindowState := (9812906881132249560685183363519679245585113415, 262145, 19616784941795013337776818541127720186423541760, 262144, 3, [], [(131071, 65536), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w250 : WindowState := (2170253771344142355890097021268776084623610339729348952615, 4194305, 4338522994035661022880643633394180967062702325048142725120, 4194304, 3, [], [(524287, 262144), (210943, 131072), (262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)])
private def w251 : WindowState := (2739643160333112303978387849787654880105586122478709676032901515, 33554433, 5476781930422773819945145185806709410254795606265474466227159040, 33554432, 4, [], [(1048573, 524288), (253951, 131072), (262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w252 : WindowState := (4983405640845458447028145841448722512578357652002265, 262145, 9962227298411063163483255081563383674913704294481920, 262144, 3, [], [(253951, 131072), (262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w253 : WindowState := (19623492881876655130431247923610155158193343015, 262145, 39228780629453846252375468913666297863035944960, 262144, 3, [], [(262111, 131072), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w254 : WindowState := (15792692633966934860339927476336731230412986695, 262145, 31570763265701349590484567339627424675025387520, 262144, 3, [], [(210943, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (31, 16), (11, 8)])
private def w255 : WindowState := (5062781089737622637152390498199768090633688740890641794005, 524289, 10120905800769034544506115601562055196077967963475578716160, 524288, 3, [], [(524287, 262144), (507901, 262144), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w256 : WindowState := (3219954023601733228542838688708176132585952878209980209682907235, 1048577, 6436960925321884614620385865136533168735150922611490324930887680, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (308101, 262144), (253951, 131072), (6121, 4096), (103, 64), (11, 8)])
private def w257 : WindowState := (2406218071194491626216053892757481106428241449200677539774382435, 4194305, 4810235358795660569660771808143171716008772896753135426553774080, 4194304, 3, [], [(783487, 524288), (524287, 262144), (308101, 262144), (253951, 131072), (8191, 4096), (103, 64), (11, 8)])
private def w258 : WindowState := (19012577270108688483230943537084374606858764615, 262145, 38007520824727838341942585923434957861195612160, 262144, 3, [], [(253951, 131072), (8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w259 : WindowState := (74867109285290030294154949329139773447865, 262145, 149664191755638224317755268410703431598080, 262144, 3, [], [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w260 : WindowState := (74867109285290030294154949329139773447865, 131073, 149664191755638224317755268410703431598080, 131072, 3, [], [(8191, 4096), (6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w261 : WindowState := (146728551132638653935327008912075630229439331734629083095, 8388609, 293322950100659259036756634388879110351483986335005409280, 8388608, 4, [], [(408703, 262144), (131071, 65536), (24481, 16384), (1213, 1024), (127, 64), (11, 8)])
private def w262 : WindowState := (3799835139158595262121348580810118729330160089313111426667469849100215, 8388609, 7596195426183301644394539323034351507800370141181488330096426803527680, 8388608, 4, [], [(4813183, 4194304), (4194271, 2097152), (524287, 262144), (24481, 16384), (127, 64), (103, 64), (11, 8)])
private def w263 : WindowState := (789464090428017231449821995301262954126232077465808265895452105, 4194305, 1578205908226924556467099392633722606033837505730403892744683520, 4194304, 3, [], [(4194271, 2097152), (524287, 262144), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w264 : WindowState := (188224387605859810071838943001361369860514992346896103255, 4194305, 376276480930880151899328272614108623864603322276286300160, 4194304, 3, [], [(524287, 262144), (131071, 65536), (24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w265 : WindowState := (117817820885884481887711792545060982672009255923821773210576452083815, 4194305, 235527914873367454039478358927419395213284540130070923148377592954880, 4194304, 3, [], [(1048573, 524288), (308101, 262144), (253951, 131072), (24481, 16384), (103, 64), (11, 8)])
private def w266 : WindowState := (2739051453942107242143524445992061675818153815, 131073, 5475543452934364204692658278714350655567298560, 131072, 3, [], [(24481, 16384), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w267 : WindowState := (383647162510643249572393906535461138096968635483065, 262145, 766939672736514407097069270597004757417201888133120, 262144, 3, [], [(131071, 65536), (26161, 16384), (12241, 8192), (1213, 1024), (31, 16), (11, 8)])
private def w268 : WindowState := (2927017894962602326772466117870933601612627015, 65537, 5851285344974627739693216480995214518869032960, 65536, 3, [], [(26161, 16384), (12241, 8192), (1213, 1024), (31, 16), (11, 8)])
private def w269 : WindowState := (111884786321723264660084328499328527258615, 65537, 223655888119204485119379882310038013870080, 65536, 3, [], [(12241, 8192), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w270 : WindowState := (9140167169489687497760340535849075015, 8193, 18269554657670681679413484913415946240, 8192, 2, [], [(6121, 4096), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w271 : WindowState := (12231189231382132052631097750227050065, 8193, 24446944095987949088166492716547440640, 8192, 2, [], [(8191, 4096), (3061, 2048), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w272 : WindowState := (1493247372894900751145293340279215, 4097, 2984246105467278941426573817937920, 4096, 2, [], [(3061, 2048), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w273 : WindowState := (1478239785724718790439529790459838257160527210073995270663205, 524289, 2955121690792807688056761853165834399165765140254756815503360, 524288, 3, [], [(524287, 262144), (52321, 32768), (16381, 8192), (7933, 4096), (1531, 1024), (1213, 1024), (11, 8)])
private def w274 : WindowState := (53888954952817319515199477530693298029124419561915, 32769, 107726144198008965884777028889028670847532673269760, 32768, 3, [], [(26161, 16384), (16381, 8192), (7933, 4096), (1531, 1024), (1213, 1024), (11, 8)])
private def w275 : WindowState := (2059896600008307003371410784400187226372249515, 32769, 4117657067426380471094603963344876953120276480, 32768, 3, [], [(16381, 8192), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w276 : WindowState := (354186388466473288468835352978659114444529575563260234599571136945, 524289, 708048327417927275741297269599749258650266742599591787167932743680, 524288, 3, [], [(524287, 262144), (131071, 65536), (48991, 32768), (63463, 32768), (13183, 8192), (8191, 4096), (1213, 1024), (127, 64), (11, 8)])
private def w277 : WindowState := (1657750862457085112352439312053456333878601145, 32769, 3313831691914869987236677979046444741175541760, 32768, 3, [], [(13183, 8192), (8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (11, 8)])
private def w278 : WindowState := (125749136194878640093487014492411160879815, 16385, 251352525175581764808607249624275238256640, 16384, 2, [], [(8191, 4096), (7933, 4096), (1531, 1024), (1213, 1024), (127, 64), (103, 64), (11, 8)])
private def w279 : WindowState := (487829916006174698185329415315, 2049, 974606827389705728748064604160, 2048, 2, [], [(1531, 1024), (1213, 1024), (127, 64), (103, 64), (31, 16), (11, 8)])
private def w280 : WindowState := (4883522117291072778065439967755685, 4097, 9754109181626163788781420848087040, 4096, 2, [], [(3967, 2048), (3061, 2048), (607, 512), (127, 64), (103, 64), (11, 8)])
private def w281 : WindowState := (432756646898953892515, 513, 861883205280847626240, 512, 2, [547], [(383, 256), (127, 64), (103, 64), (31, 16), (19, 16), (11, 8)])
private def w282 : WindowState := (1129912916185258205, 513, 2244487513752207360, 512, 2, [547], [(127, 64), (103, 64), (31, 16), (19, 16), (11, 8)])
private def w283 : WindowState := (7919673098769909216619728904221266092911633715, 524289, 15832035056420026931222852183928715993688309760, 524288, 3, [], [(524287, 262144), (131071, 65536), (67231, 65536), (8191, 4096), (991, 512), (823, 512), (151, 128)])
private def w284 : WindowState := (15105606468918567915320671510491898698445, 131073, 30197210419502309668012337081773216235520, 131072, 3, [], [(131071, 65536), (67231, 65536), (8191, 4096), (991, 512), (823, 512), (151, 128)])
private def w285 : WindowState := (115247510653909468267737878787007795, 131073, 230386432033556439727877327589212160, 131072, 3, [], [(67231, 65536), (8191, 4096), (991, 512), (823, 512), (151, 128)])
private def w286 : WindowState := (224682162527979175013322299393016595, 131073, 449149369638004367979717055595151360, 131072, 3, [], [(131071, 65536), (8191, 4096), (991, 512), (823, 512), (151, 128), (191, 128), (11, 8)])
private def w287 : WindowState := (1714201940383297411428327390445, 65537, 3426737744430575317228065914880, 65536, 3, [], [(8191, 4096), (991, 512), (823, 512), (151, 128), (191, 128), (11, 8)])
private def w288 : WindowState := (256596995399204975515, 513, 511743153135503278080, 512, 2, [547], [(151, 128), (191, 128), (103, 64), (31, 16), (11, 8)])
private def w289 : WindowState := (8896952095946915, 129, 17535058701189120, 128, 2, [137, 547], [(103, 64), (31, 16), (19, 16), (11, 8)])
private def w290 : WindowState := (709864029846554959938246685, 4097, 1418371886901711389683875840, 4096, 2, [], [(3301, 2048), (991, 512), (151, 128), (131, 128)])
private def w291 : WindowState := (10970028312478235, 129, 21581610709155840, 128, 2, [137, 547], [(127, 64), (31, 16), (19, 16), (11, 8), (13, 8)])
private def w292 : WindowState := (86378175688805, 33, 168606333665280, 32, 1, [137, 547], [(31, 16), (19, 16), (11, 8), (13, 8)])
private def w293 : WindowState := (2883842174764723219352305, 8193, 5764274876918308924293120, 8192, 2, [], [(8191, 4096), (607, 512), (103, 64), (43, 32), (47, 32)])
private def w294 : WindowState := (582072101523556896943292487744994135, 131073, 1163596487831372418392802844936765440, 131072, 3, [], [(131071, 65536), (8191, 4096), (1663, 1024), (607, 512), (751, 512), (127, 64), (43, 32)])
private def w295 : WindowState := (1076183974186050823518870445, 4097, 2150434796270336623069102080, 4096, 2, [], [(3301, 2048), (607, 512), (751, 512), (43, 32)])
private def w296 : WindowState := (715175071597371385, 513, 1424386306804285440, 512, 2, [547], [(127, 64), (43, 32), (47, 32), (19, 16), (13, 8)])
private def w297 : WindowState := (5631299776357255, 65, 11128018021908480, 64, 1, [137, 547], [(43, 32), (47, 32), (19, 16), (13, 8)])
private def w298 : WindowState := (4433150887770605, 129, 8809680934010880, 128, 2, [137, 547], [(43, 32), (37, 32), (13, 8)])
private def w299 : WindowState := (775182826166213465, 129, 1540893283366993920, 128, 2, [137, 547], [(103, 64), (73, 64), (11, 8)])
private def w300 : WindowState := (86548844938974732536179815732107390184662635, 131073, 173017486732528844554130637787024745834741760, 131072, 3, [], [(131071, 65536), (18541, 16384), (9133, 8192), (8191, 4096), (191, 128)])
private def w301 : WindowState := (3899492162776768396468870885645, 8193, 7794037460777799209186607759360, 8192, 2, [], [(8191, 4096), (4567, 4096), (191, 128), (127, 64), (73, 64)])
private def w302 : WindowState := (2786392764155, 33, 5268947927040, 32, 1, [137, 547], [(19, 16), (11, 8), (13, 8)])
private def w303 : WindowState := (537188837355154712910962589691865260112455302828490345, 8388609, 1073886517549309478577214555636948634735868173950648320, 8388608, 4, [], [(1397761, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (823, 512), (61, 32), (59, 32)])
private def w304 : WindowState := (50051712354588693505048145947129748093206562454163086768884831975131525674149132201542089385, 268435457, 100057673047118488107394789466291129405901509851949700732633568293380752650121677396340899840, 268435456, 4, [], [(255852511, 134217728), (67108351, 33554432), (33548287, 16777216), (16777183, 8388608), (1685503, 1048576), (5503, 4096), (127, 64), (59, 32)])
private def w305 : WindowState := (5179207341528743925778280505747206979434878977952293584212585, 8388609, 10353679312062609084737130768445478501468370426954686901780480, 8388608, 4, [], [(7995391, 4194304), (1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (59, 32)])
private def w306 : WindowState := (647774116553992659743379717858352015484280753493142935, 2097153, 1294955808553552982109836611944164651522823449676349440, 2097152, 3, [], [(1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (127, 64), (61, 32), (59, 32)])
private def w307 : WindowState := (384320951403819904054385971344074745333755415145, 2097153, 768289964635831764332707968621946107231322767360, 2097152, 3, [], [(524287, 262144), (131071, 65536), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)])
private def w308 : WindowState := (733035439375418242402321574527071518717335, 262145, 1465396813651717690148750245326893057310720, 262144, 3, [], [(131071, 65536), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)])
private def w309 : WindowState := (341411344910999645071077976773085, 8193, 682461874996068263178473759047680, 8192, 2, [], [(8191, 4096), (5503, 4096), (823, 512), (127, 64), (61, 32), (59, 32)])
private def w310 : WindowState := (2893210042032126377641412016685, 32769, 5783572268977516381686894428160, 32768, 3, [], [(16381, 8192), (487, 256), (79, 64), (43, 32), (47, 32), (13, 8)])
private def w311 : WindowState := (163503948726744426575843674754333185, 65537, 326853482466292730636035056583311360, 65536, 3, [], [(59407, 32768), (15583, 8192), (8191, 4096), (43, 32), (13, 8)])
private def w312 : WindowState := (31861132939888535187061097955932866853905, 131073, 63692310815123547131832048663554980577280, 131072, 3, [], [(131071, 65536), (88321, 65536), (15583, 8192), (8191, 4096), (47, 32)])
private def w313 : WindowState := (25811482240712453223688688079221844819055, 131073, 51598834078074772359965203980601503252480, 131072, 3, [], [(131071, 65536), (71551, 65536), (15583, 8192), (8191, 4096), (79, 64), (47, 32)])
private def w314 : WindowState := (2752267388131776164018443529455, 65537, 5501842890962374270065227857920, 65536, 3, [], [(15583, 8192), (8191, 4096), (79, 64), (43, 32), (47, 32), (13, 8)])
private def w315 : WindowState := (176619867043045380479910385, 8193, 353044333352308410553466880, 8192, 2, [], [(8191, 4096), (487, 256), (79, 64), (43, 32), (47, 32), (13, 8)])
private def w316 : WindowState := (21562674526070733790735, 4097, 43096232098670460272640, 4096, 2, [], [(487, 256), (79, 64), (43, 32), (47, 32), (13, 8)])
private def w317 : WindowState := (4386862888717215613668266048064758845392985, 262145, 8769658166737516839805838116426910363811840, 262144, 3, [], [(131071, 65536), (15607, 8192), (5503, 4096), (6007, 4096), (79, 64), (13, 8)])
private def w318 : WindowState := (264210233338520067236510918128093072662589557476366253113609736280651755674963002109335, 67108865, 528178952715693821543440927307840725087830541808905880764615019073242733404784301178880, 67108864, 4, [], [(63926143, 33554432), (33554167, 16777216), (1048573, 524288), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)])
private def w319 : WindowState := (4133054505392575729721577573170542647357741534263474227024923688586244843130345, 67108865, 8262330866002082364665088000737862823195319614599402096967009602100241388011520, 67108864, 4, [], [(33554167, 16777216), (1048573, 524288), (499423, 262144), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)])
private def w320 : WindowState := (4132330232890394157301950440834632094407150821633908151715859793443537616344545, 33554433, 8260882983119333126349769596256954858694444835664819529330995917706089537208320, 33554432, 4, [], [(33548287, 16777216), (4194271, 2097152), (1048573, 524288), (499423, 262144), (6007, 4096), (79, 64), (43, 32), (13, 8)])
private def w321 : WindowState := (123175595609110955718900057127645059624270855368380154602703255562453535, 16777217, 246238585501571142060953143011558588584146077309960482315252447985008640, 16777216, 4, [], [(4194271, 2097152), (1048573, 524288), (499423, 262144), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)])
private def w322 : WindowState := (28007188382454997627055182142209274458682558050773004762645, 524289, 55988706170530877827666046810167236413940139192910484602880, 524288, 3, [], [(524287, 262144), (499423, 262144), (131071, 65536), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)])
private def w323 : WindowState := (816065976007707695394463181921674891289995, 65537, 1631365144525504188654833303316969994321920, 65536, 3, [], [(15607, 8192), (16381, 8192), (6007, 4096), (79, 64), (43, 32), (13, 8)])
private def w324 : WindowState := (29566602451922872707964584269939876215, 65537, 59104774291399595545650495324338257920, 65536, 3, [], [(10111, 8192), (8191, 4096), (5503, 4096), (1951, 1024), (751, 512), (13, 8)])
private def w325 : WindowState := (64874029318836478893056905, 4097, 129633466152800744500101120, 4096, 2, [], [(1951, 1024), (751, 512), (79, 64), (43, 32), (13, 8)])
private def w326 : WindowState := (11137633268145140635360331608639904606888305, 131073, 22264873496593961197524526147521253170216960, 131072, 3, [], [(131071, 65536), (31231, 16384), (8191, 4096), (6007, 4096), (1663, 1024), (79, 64), (43, 32)])
private def w327 : WindowState := (2492540888274836009852153329762345, 16385, 4982634271815954698157400648581120, 16384, 2, [], [(8191, 4096), (5503, 4096), (1663, 1024), (751, 512), (79, 64), (61, 32)])
private def w328 : WindowState := (452942193035587136080711126615, 8193, 905275122059584792543132385280, 8192, 2, [], [(8191, 4096), (1663, 1024), (751, 512), (79, 64), (43, 32), (61, 32)])
private def w329 : WindowState := (33251680839998195229655, 1025, 66410587168443004354560, 1024, 2, [], [(751, 512), (79, 64), (43, 32), (61, 32), (13, 8)])
private def w330 : WindowState := (44276539067907050905, 513, 88311951021865697280, 512, 2, [547], [(79, 64), (43, 32), (61, 32), (47, 32), (13, 8)])
private def w331 : WindowState := (4704858905850006427945423500308201576185, 8193, 9404289695397820867904293661820567158784, 8192, 2, [], [(8191, 4096), (5503, 4096), (6007, 4096), (823, 512), (487, 256), (5, 4)])
private def w332 : WindowState := (17376109038383139424845800335, 4097, 34715842235720039377127079936, 4096, 2, [], [(751, 512), (823, 512), (487, 256), (43, 32), (5, 4)])
private def w333 : WindowState := (270304550124701869919566454956128191896929954166027657203418658585005, 2097153, 540361800712412640333891655295566330915165607082840045032046675886080, 2097152, 3, [], [(1048573, 524288), (131071, 65536), (13183, 8192), (16381, 8192), (6007, 4096), (5113, 4096), (487, 256), (43, 32)])
private def w334 : WindowState := (17370980033251109079901589059812924508074235, 8193, 34720949686947527161725903933731054750269440, 8192, 2, [], [(8191, 4096), (6007, 4096), (5113, 4096), (487, 256), (103, 64), (43, 32)])
private def w335 : WindowState := (69048455804927502216809210149435, 4097, 137946601070247550643403604623360, 4096, 2, [], [(2557, 2048), (751, 512), (487, 256), (103, 64), (43, 32)])
private def w336 : WindowState := (28113360458041589625895, 513, 56025101728271598354432, 512, 2, [547], [(487, 256), (103, 64), (43, 32), (47, 32), (5, 4)])
private def w337 : WindowState := (57727639544233243585, 513, 114805536328425406464, 512, 2, [547], [(103, 64), (43, 32), (61, 32), (47, 32), (5, 4)])
private def w338 : WindowState := (34664046390012445461055, 513, 68953971357872736436224, 512, 2, [547], [(487, 256), (127, 64), (43, 32), (47, 32), (5, 4), (13, 8)])
private def w339 : WindowState := (24363355681549450811403486729145625024212822712974015, 4194305, 48704430997111651814182290488331786988296103903887360, 4194304, 3, [], [(770047, 524288), (524287, 262144), (258421, 131072), (16381, 8192), (127, 64), (61, 32), (11, 8)])
private def w340 : WindowState := (60346318839588613829783461447810610707135, 262145, 120637064019712609115528028201578806640640, 262144, 3, [], [(258421, 131072), (16381, 8192), (127, 64), (61, 32), (47, 32), (11, 8)])
private def w341 : WindowState := (61180212220683235248549912174500862215173357795, 524289, 122304087591836458520062093710001264889922846720, 524288, 3, [], [(524287, 262144), (499711, 262144), (16381, 8192), (823, 512), (157, 128), (127, 64), (47, 32), (11, 8)])
private def w342 : WindowState := (122431189668995149693622738291734346882845, 524289, 244749150694472933449791267189903914434560, 524288, 3, [], [(524287, 262144), (16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)])
private def w343 : WindowState := (233519407631688654675059153272414435, 131073, 466821957959123484515745672588165120, 131072, 3, [], [(16381, 8192), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)])
private def w344 : WindowState := (220860520263582951399834653662750555, 262145, 441517483617303092973200064160727040, 262144, 3, [], [(15493, 8192), (8191, 4096), (823, 512), (157, 128), (47, 32), (11, 8)])
private def w345 : WindowState := (660827932384105227782420681819444033042301437878039695529752685, 8388609, 1321051682839856782975820008042198727053916731997777689910968320, 8388608, 4, [], [(1685503, 1048576), (524287, 262144), (262111, 131072), (131071, 65536), (55261, 32768), (127, 64), (61, 32), (47, 32)])
private def w346 : WindowState := (747807424513473349548929760101851671428529751167085, 262145, 1494927405179253921908363799543264505366178860892160, 262144, 3, [], [(262111, 131072), (131071, 65536), (55261, 32768), (823, 512), (127, 64), (61, 32), (47, 32)])
private def w347 : WindowState := (747467861316075507080197111922917685604675708753649625395, 524289, 1494248730403343736070251595128898593140133368304846766080, 524288, 3, [], [(524287, 262144), (499711, 262144), (131071, 65536), (55261, 32768), (8191, 4096), (823, 512), (127, 64), (47, 32)])
private def w348 : WindowState := (1495800295202778219971537772678443511559032538314445, 524289, 2990219827427285588639559576573903754843056337059840, 524288, 3, [], [(524287, 262144), (131071, 65536), (55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)])
private def w349 : WindowState := (21766966680010877683821683813196805486285, 131073, 43513425442903616765973268434374822461440, 131072, 3, [], [(55261, 32768), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)])
private def w350 : WindowState := (51628057576151458513168272725421517741135, 131073, 103206393175278905156339767656443428208640, 131072, 3, [], [(131071, 65536), (27631, 16384), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)])
private def w351 : WindowState := (393893825301946719817261428732683185, 32769, 787402291681510201693266049624965120, 32768, 3, [], [(27631, 16384), (8191, 4096), (823, 512), (127, 64), (61, 32), (47, 32)])
private def w352 : WindowState := (1279125397576234372098780154563033082749702575100859232155, 1048577, 2557079666025957578696575509052748171197988618371155886080, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (39877, 32768), (31231, 16384), (823, 512), (47, 32), (11, 8)])
private def w353 : WindowState := (2327006259451111842868115078913922665636602395, 262145, 4651868671586243946159500683836900295751761920, 262144, 3, [], [(131071, 65536), (39877, 32768), (31231, 16384), (8191, 4096), (823, 512), (47, 32), (11, 8)])
private def w354 : WindowState := (445213638956429300662766156879969185, 65537, 889987998472673951190072570276741120, 65536, 3, [], [(31231, 16384), (8191, 4096), (823, 512), (157, 128), (127, 64), (47, 32), (11, 8)])
private def w355 : WindowState := (3199661547808558671457380994326168903667273435, 131073, 6396319423431085425969313440275737906658672640, 131072, 3, [], [(131071, 65536), (42943, 32768), (39877, 32768), (8191, 4096), (823, 512), (47, 32)])
private def w356 : WindowState := (14255503792911828012640202263135, 32769, 28496029664212152638001811292160, 32768, 3, [], [(8191, 4096), (823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)])
private def w357 : WindowState := (1740386252339375901921645985, 4097, 3478519246119647538818580480, 4096, 2, [], [(823, 512), (157, 128), (127, 64), (61, 32), (47, 32), (11, 8)])
private def w358 : WindowState := (24604880874639073009966607527885, 65537, 49186802492636067794628913397760, 65536, 3, [], [(15493, 8192), (751, 512), (157, 128), (103, 64), (11, 8)])
private def w359 : WindowState := (43881589327254387551693495940295, 32769, 87719744835195548296191179489280, 32768, 3, [], [(27631, 16384), (751, 512), (127, 64), (103, 64), (61, 32)])
private def w360 : WindowState := (17602667180584977843415622811869579193315525141578399516995, 1048577, 35189210639516702235203760797858101456452825851209061498880, 1048576, 3, [], [(524287, 262144), (499711, 262144), (235813, 131072), (131071, 65536), (52321, 32768), (11, 8)])
private def w361 : WindowState := (2173782672550359836957832776518127545, 65537, 4345505633475894212008346273772994560, 65536, 3, [], [(52321, 32768), (751, 512), (157, 128), (61, 32), (11, 8)])
private def w362 : WindowState := (1588128888829734267731659945, 16385, 3174570962478124938339287040, 16384, 2, [], [(751, 512), (157, 128), (127, 64), (103, 64), (61, 32), (11, 8)])
private def w363 : WindowState := (89876517138524160154360830200075455, 8193, 179650037422480482910599535594045440, 8192, 2, [], [(8191, 4096), (5023, 4096), (1033, 1024), (127, 64), (103, 64), (61, 32)])
private def w364 : WindowState := (4529583121772744181247320784631233407022116466676564699635521565, 2097153, 9055021490606358218321812721059259317208405992677690534380175360, 2097152, 3, [], [(524287, 262144), (131071, 65536), (66103, 65536), (31231, 16384), (13183, 8192), (16381, 8192), (157, 128), (127, 64)])
private def w365 : WindowState := (17892995647725295670786547919585, 8193, 35758367321353599305453729218560, 8192, 2, [], [(8191, 4096), (1033, 1024), (157, 128), (127, 64), (103, 64), (61, 32)])
private def w366 : WindowState := (2114685604300578252638695, 1025, 4221503939465591673323520, 1024, 2, [], [(157, 128), (127, 64), (103, 64), (61, 32), (47, 32), (11, 8)])
private def w367 : WindowState := (13034012089463365, 65, 25088622449393664, 64, 1, [137, 547], [(61, 32), (47, 32), (11, 8), (5, 4), (13, 8)])
private def w368 : WindowState := (101242322982634892999885919458454338563195, 524289, 202392006701777542534032942422925854638080, 524288, 3, [], [(524287, 262144), (156577, 131072), (131071, 65536), (127, 64), (103, 64), (43, 32), (47, 32)])
private def w369 : WindowState := (105750181929078568223871886491605577437258668816972034179329130812756171385, 67108865, 211403695959546117202899484255987071351491610869963970569774414097348034560, 67108864, 4, [], [(33554167, 16777216), (2588671, 2097152), (2029567, 1048576), (1048573, 524288), (210943, 131072), (127, 64), (43, 32), (47, 32)])
private def w370 : WindowState := (143020378337804763866600186175304104828626982865, 1048577, 285909691499906539669676064444593370149588828160, 1048576, 3, [], [(1048573, 524288), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32), (47, 32)])
private def w371 : WindowState := (101645969874353604356654542262301292657299506155, 2097153, 203198869336697601095499252182653018693309562880, 2097152, 3, [], [(745231, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (127, 64), (79, 64), (43, 32)])
private def w372 : WindowState := (15000143272832348140268109889527990001481036993740849129484844229285, 16777217, 29986574333220959360319838082788184269520289838416411509586898452480, 16777216, 4, [], [(16777183, 8388608), (4194271, 2097152), (2029567, 1048576), (770047, 524288), (210943, 131072), (127, 64), (79, 64), (43, 32)])
private def w373 : WindowState := (105030754442362663354085861035649783096617710235, 1048577, 209965330172329307287377632931419466338999992320, 1048576, 3, [], [(770047, 524288), (524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32)])
private def w374 : WindowState := (136395251773414692030597951859626468380005, 524289, 272665249662786355249773563377113460899840, 524288, 3, [], [(524287, 262144), (210943, 131072), (131071, 65536), (991, 512), (127, 64), (79, 64), (43, 32), (47, 32)])
private def w375 : WindowState := (153651650323396873477304399284901121666085, 524289, 307162036407137662937624162869909672427520, 524288, 3, [], [(524287, 262144), (237631, 131072), (131071, 65536), (991, 512), (127, 64), (103, 64), (43, 32)])
private def w376 : WindowState := (646597667490339532625391465275579035, 524289, 1292595426571916505090325220803215360, 524288, 3, [], [(524287, 262144), (131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)])
private def w377 : WindowState := (1233289529380548311564832744805, 262145, 2465430119651635179691935006720, 262144, 3, [], [(131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)])
private def w378 : WindowState := (1233289529380548311564832744805, 131073, 2465430119651635179691935006720, 131072, 3, [], [(131071, 65536), (991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)])
private def w379 : WindowState := (9409324178350270552332955, 131073, 18809739072049218595061760, 131072, 3, [], [(991, 512), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)])
private def w380 : WindowState := (37665781044919801494555835, 4097, 75238956288196874380247040, 4096, 2, [], [(3967, 2048), (127, 64), (103, 64), (79, 64), (43, 32), (47, 32)])
private def w381 : WindowState := (9494777172906428408005, 513, 18961430516178647777280, 512, 2, [547], [(127, 64), (103, 64), (79, 64), (43, 32), (47, 32), (31, 16)])
private def w382 : WindowState := (6877942563179673738570473462924652535, 262145, 13749521335468315176138624329286942720, 262144, 3, [], [(131071, 65536), (6007, 4096), (991, 512), (157, 128), (103, 64), (43, 32)])
private def w383 : WindowState := (8735631385013742913495446655, 4097, 17460140293629687160866078720, 4096, 2, [], [(991, 512), (751, 512), (157, 128), (103, 64), (43, 32)])
private def w384 : WindowState := (8814966079731324837028705, 2049, 17600947876642829799260160, 2048, 2, [], [(751, 512), (157, 128), (103, 64), (43, 32), (31, 16)])
private def w385 : WindowState := (1027965104850209545553324240945686668946531367305, 524289, 2054988049614525085229473617022947356771163832320, 524288, 3, [], [(524287, 262144), (420367, 262144), (131071, 65536), (7927, 4096), (313, 256), (127, 64)])
private def w386 : WindowState := (2445399150861531817562568519759369001245415, 524289, 4888545392642934488898949532369132181258240, 524288, 3, [], [(524287, 262144), (131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w387 : WindowState := (4664237623403845255675934211146507545, 262145, 9324160371099347093389414849031700480, 262144, 3, [], [(131071, 65536), (7927, 4096), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w388 : WindowState := (518928450973089545337849104385578508044935, 2097153, 1037382259705809398431050734046357057699840, 2097152, 3, [], [(131071, 65536), (107671, 65536), (8191, 4096), (991, 512), (127, 64), (47, 32), (13, 8)])
private def w389 : WindowState := (3959140091805887994581937304099140985, 131073, 7914598539015269458244710800524574720, 131072, 3, [], [(107671, 65536), (8191, 4096), (991, 512), (127, 64), (47, 32), (13, 8)])
private def w390 : WindowState := (99311370451960497314489667367368399148095393382589343344903611094079974997889255, 268435457, 198531962027541229728139163059990283336019770505840845922015513644051622820577280, 268435456, 4, [], [(64946143, 33554432), (2069503, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (13, 8)])
private def w391 : WindowState := (102617676719943071783575045920165027757514201276000068888606758286924182460374535, 268435457, 205141552222020610478565552092133830927565908117119094000598120791987573741322240, 268435456, 4, [], [(67108351, 33554432), (2069503, 1048576), (2029567, 1048576), (1048573, 524288), (524221, 262144), (313, 256), (127, 64), (13, 8)])
private def w392 : WindowState := (364062676386066360180856249168547969353769217805294325537785, 1048577, 727791847643014917829458669600971010580388633127200709672960, 1048576, 3, [], [(1048573, 524288), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w393 : WindowState := (258742874731530012372948457974910828096354558008128471279395, 2097153, 517248924923466816117778185673181700248951606508124404449280, 2097152, 3, [], [(745231, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w394 : WindowState := (2782653145126067463333965756359490285596405395924787596416398094881390195, 4194305, 5562761869130592174560207000509529292074489000284403795040378339836559360, 4194304, 3, [], [(4194271, 2097152), (2029567, 1048576), (941503, 524288), (524287, 262144), (524221, 262144), (127, 64), (43, 32), (13, 8)])
private def w395 : WindowState := (326888163251877204838725297295405678756254242548051517039635, 1048577, 653476946522886431664438232555825922009775389856883707740160, 1048576, 3, [], [(941503, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (127, 64), (43, 32), (13, 8)])
private def w396 : WindowState := (492563701698041352805769140463709068421991727491212846559316354605, 33554433, 984677137737266906419352221987511540909260703488084490090981621760, 33554432, 4, [], [(2029567, 1048576), (699007, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (313, 256), (47, 32), (13, 8)])
private def w397 : WindowState := (9103683581472054692898053979788186160209050258694549957576157810475502515, 16777217, 18199043925067827651599936346600522646572513434234835442516076480472023040, 16777216, 4, [], [(16777183, 8388608), (2029567, 1048576), (770047, 524288), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w398 : WindowState := (135747634058398355755715145624768946086123213752775967098952105955448096759886855, 33554433, 271371178153163635331791099735155414092878319527785270567850821856369450911006720, 33554432, 4, [], [(22368253, 16777216), (2029567, 1048576), (770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (313, 256), (13, 8)])
private def w399 : WindowState := (542622893335076257611188599408386149224756638745285782337604460205, 8388609, 1084749617401098280355030757640884349040489359491726111039616450560, 8388608, 4, [], [(2029567, 1048576), (770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w400 : WindowState := (267358945693872760845632885934973395421169460651107247180115, 1048577, 534473157539485388198390375508918325988825877966013511761920, 1048576, 3, [], [(770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w401 : WindowState := (347198217373579483908946968087627632366815870526224045, 1048577, 694077716635177791771928990801766027557796238631895040, 1048576, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w402 : WindowState := (347198217373579483908946968087627632366815870526224045, 524289, 694077716635177791771928990801766027557796238631895040, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w403 : WindowState := (662229308324599854486086757992526292597023902035, 524289, 1323848183889728148979051572421581320872871854080, 524288, 3, [], [(524221, 262144), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w404 : WindowState := (361771357983114125907644841185775012706640747187811112805378060445, 8388609, 723211935321067081449882431883308257662325003264775455152097198080, 8388608, 4, [], [(699007, 524288), (745231, 524288), (1048573, 524288), (262111, 131072), (131071, 65536), (313, 256), (13, 8)])
private def w405 : WindowState := (662312683722284082302973303411400215494640372145, 524289, 1324014857512996005074050670902339137918279352320, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w406 : WindowState := (1263263601276179043735536649604892388128335, 262145, 2525357928300849924228764859966924930416640, 262144, 3, [], [(262111, 131072), (131071, 65536), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w407 : WindowState := (3285648775361370521500541978057000745057778405015077554299346788427817355, 16777217, 6568293989886497227252303698703559912444305626250407191774185328675389440, 16777216, 4, [], [(4194271, 2097152), (2727223, 2097152), (1048573, 524288), (318007, 262144), (8191, 4096), (47, 32), (13, 8)])
private def w408 : WindowState := (273933614350792895325418112457564766502490564621278095, 524289, 547615959929770437596515673245734079922139353862635520, 524288, 3, [], [(524287, 262144), (318007, 262144), (340903, 262144), (131071, 65536), (8191, 4096), (47, 32), (13, 8)])
private def w409 : WindowState := (861407498422339430658501581592747224125539892585, 524289, 1722019445830829531321588366474221025641302589440, 524288, 3, [], [(524287, 262144), (340903, 262144), (131071, 65536), (8191, 4096), (313, 256), (127, 64), (47, 32), (13, 8)])
private def w410 : WindowState := (803552958908524991934415691435876969409159099865, 524289, 1606364137498446593752246008394545326315148410880, 524288, 3, [], [(524287, 262144), (318007, 262144), (131071, 65536), (8191, 4096), (991, 512), (43, 32), (47, 32), (13, 8)])
private def w411 : WindowState := (2526840474922014269919893874775954521155695, 524289, 5051332474335383366934938770076681486991360, 524288, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w412 : WindowState := (4819574917787422289547316402611459985, 524289, 9634652088804976209516408481744158720, 524288, 3, [], [(131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w413 : WindowState := (4819574917787422289547316402611459985, 262145, 9634652088804976209516408481744158720, 262144, 3, [], [(131071, 65536), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w414 : WindowState := (9638009943284014341353439354280446385, 262145, 19266951967627334016637915496573829120, 262144, 3, [], [(262111, 131072), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w415 : WindowState := (19278409983306866277970671428278982545, 524289, 38538608355219904838065633926976634880, 524288, 3, [], [(524287, 262144), (8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w416 : WindowState := (36770719059039927135272611047535, 262145, 73506561956825074840670841077760, 262144, 3, [], [(8191, 4096), (991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w417 : WindowState := (4489161159692336361283434385, 4097, 8972968988870248393636577280, 4096, 2, [], [(991, 512), (313, 256), (127, 64), (43, 32), (47, 32), (13, 8)])
private def w418 : WindowState := (5059932407039696988449642995, 4097, 10112680775763042040408965120, 4096, 2, [], [(1117, 1024), (313, 256), (127, 64), (47, 32), (31, 16)])
private def w419 : WindowState := (2825502765147205023688297388233372610269829128916570405755, 2097153, 5648420620226442530582192066081311637119202358422415605760, 2097152, 3, [], [(2096893, 1048576), (131071, 65536), (63487, 32768), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w420 : WindowState := (1347471122821815430586251844149116149593626917976535, 1048577, 2693708227610190372323156089950808976094739342295040, 1048576, 3, [], [(1048447, 524288), (131071, 65536), (63487, 32768), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w421 : WindowState := (1285206713187996561186451813157094397326356905, 524289, 2569233979758834365007283231930252121320980480, 524288, 3, [], [(131071, 65536), (63487, 32768), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w422 : WindowState := (2570109458235757464650014657692541977841084105, 262145, 5137840705128079170843422107602708770932654080, 262144, 3, [], [(262111, 131072), (63487, 32768), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w423 : WindowState := (9805423878569603964160278117639251988055, 65537, 19601699674673724098261133056108490915840, 65536, 3, [], [(63487, 32768), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w424 : WindowState := (188098757272728098643762855763087759347981156832933872042411786980305, 524289, 376024061839340115871962708402907900011011592346095209543667422330880, 524288, 3, [], [(524287, 262144), (524221, 262144), (507901, 262144), (131071, 65536), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w425 : WindowState := (115785871203280818396266104052441413475915331562093684708153258837615, 524289, 231465256663093768456658782611446179560314210767928834091163959951360, 524288, 3, [], [(524287, 262144), (312643, 262144), (524221, 262144), (253951, 131072), (131071, 65536), (2503, 2048), (127, 64), (43, 32)])
private def w426 : WindowState := (1347483185428248255540760756106127971606837869052215, 262145, 2693708227610190372323156089950808976094739342295040, 262144, 3, [], [(253951, 131072), (262111, 131072), (131071, 65536), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w427 : WindowState := (5306075524129648064157104150431098800976715465, 262145, 10607155004135389255934806931824947139989995520, 262144, 3, [], [(262111, 131072), (131071, 65536), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)])
private def w428 : WindowState := (5140887583612470501202775755714670393866865065, 262145, 10276935919035337460029132927721008485283921920, 262144, 3, [], [(253951, 131072), (131071, 65536), (8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w429 : WindowState := (154447743294999038608853436414372265, 131073, 308746529654009011124324802421063680, 131072, 3, [], [(8191, 4096), (2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)])
private def w430 : WindowState := (18855786020632284044543210403415, 4097, 37688785358155396865762304983040, 4096, 2, [], [(2503, 2048), (1663, 1024), (127, 64), (43, 32), (47, 32), (31, 16)])
private def w431 : WindowState := (2588531930483904304115004845262580758218684017090837915, 524289, 5174677468888335781173134070118846178634806683678801920, 524288, 3, [], [(524287, 262144), (40063, 32768), (63463, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w432 : WindowState := (4937242255642242329325359669918538430704335635045, 131073, 9869913995529815256449001445996944768209088675840, 131072, 3, [], [(40063, 32768), (63463, 32768), (8191, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w433 : WindowState := (123236958181919534965563229661246996747730715, 65537, 246353683993855213070312536092176137385410560, 65536, 3, [], [(63463, 32768), (8191, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32)])
private def w434 : WindowState := (229661349599748227633570661489947407219274464786972903794508836202090315, 524289, 459111336591246489733782695309803497157883237058186842419823714563522560, 524288, 3, [], [(524287, 262144), (312643, 262144), (524221, 262144), (131071, 65536), (40063, 32768), (7933, 4096), (127, 64), (43, 32)])
private def w435 : WindowState := (734580174831191575162631696503511696149520266844205383758820239705, 524289, 1468479601691529310441853019120160620891119730614330812105217802240, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (40063, 32768), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w436 : WindowState := (2672733760279816724408515550787762078153324202178212915, 262145, 5342970269464812603502980104417429604083915485442211840, 262144, 3, [], [(262111, 131072), (131071, 65536), (40063, 32768), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w437 : WindowState := (5346130322557329799168929928831157092486663611933145555, 524289, 10687245134282931228884486147085235823868986853068636160, 524288, 3, [], [(524287, 262144), (131071, 65536), (40063, 32768), (8191, 4096), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w438 : WindowState := (77797177184221394029991643476018127581493715, 131073, 155519885218861326995603829667164766926274560, 131072, 3, [], [(40063, 32768), (8191, 4096), (7933, 4096), (1663, 1024), (127, 64), (43, 32), (47, 32)])
private def w439 : WindowState := (1941870982807612860494512230137985861805, 65537, 3881786272435636157038833607906468823040, 65536, 3, [], [(8191, 4096), (7933, 4096), (1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32)])
private def w440 : WindowState := (2227313558359847807668674153653319750958416940330369735, 2097153, 4452587820984184837287748259406995989827450038208430080, 2097152, 3, [], [(524287, 262144), (131071, 65536), (16381, 8192), (5827, 4096), (5503, 4096), (1663, 1024), (313, 256), (127, 64)])
private def w441 : WindowState := (4248271573317377328960424640804215536449343470905, 262145, 8492637292831773447585579413236610393195056988160, 262144, 3, [], [(131071, 65536), (16381, 8192), (5827, 4096), (5503, 4096), (1663, 1024), (313, 256), (127, 64)])
private def w442 : WindowState := (7533274478878259706169880305, 4097, 15051431852298481176422645760, 4096, 2, [], [(1663, 1024), (313, 256), (127, 64), (43, 32), (47, 32), (31, 16)])
private def w443 : WindowState := (112884204404651393441768357247447973543045881590359366960285, 524289, 225664977974006982888353599183079120074588010605959425556480, 524288, 3, [], [(524287, 262144), (131071, 65536), (52813, 32768), (7933, 4096), (2503, 2048), (43, 32), (47, 32)])
private def w444 : WindowState := (495164788690422056933911095286526066146685750182831945, 262145, 989873379447702057455984679011063909581153363065569280, 262144, 3, [], [(160183, 131072), (131071, 65536), (7933, 4096), (3301, 2048), (43, 32), (47, 32)])
private def w445 : WindowState := (1177870570581557212809098537145200197255, 16385, 2354505708550857130103312297788849520640, 16384, 2, [], [(7933, 4096), (3301, 2048), (2503, 2048), (43, 32), (47, 32)])
private def w446 : WindowState := (11662766758200389747542797483625681639648782855459383786461509644185, 8388609, 23314870812280317935543875369381215151294808482705391171991314104320, 8388608, 4, [], [(4194271, 2097152), (2031103, 1048576), (524287, 262144), (16381, 8192), (3301, 2048), (2503, 2048), (43, 32), (47, 32)])
private def w447 : WindowState := (1369030598869622579260463858883217693067252402057178745, 1048577, 2736807559251953418280326587390021919712255171771760640, 1048576, 3, [], [(524287, 262144), (131071, 65536), (16381, 8192), (3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)])
private def w448 : WindowState := (19922207212474592079476198302655555353112185, 65537, 39825791598588016033759436503023926630154240, 65536, 3, [], [(16381, 8192), (3967, 2048), (3301, 2048), (2503, 2048), (43, 32), (47, 32)])
private def w449 : WindowState := (215310744974599222830736036335914299768992917302653505, 131073, 430421787212385144974429319730909576558280965053480960, 131072, 3, [], [(126943, 65536), (52813, 32768), (8191, 4096), (2503, 2048), (43, 32), (47, 32)])
private def w450 : WindowState := (369768826347526638260161153447423041860171152390781515705882470341411216754308163076333919035, 268435457, 739199647554099935715572259229883790936975494844112235633050819911455420794235533687605166080, 268435456, 4, [], [(82018303, 67108864), (33554167, 16777216), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (43, 32), (47, 32)])
private def w451 : WindowState := (4508369629977916493348577980788300897424946141482365414289082161836623427264865051845, 67108865, 9012618056014666381245487095537647193204281508236408248981237406609327361782993387520, 67108864, 4, [], [(33554167, 16777216), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)])
private def w452 : WindowState := (134360946286579443123966629265101437249953072638708790305808579954812271968035, 16777217, 268599062149735507709369730029892178915128561919234839885800101096511389040640, 16777216, 4, [], [(4194271, 2097152), (1048573, 524288), (262111, 131072), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)])
private def w453 : WindowState := (441322149670722784086364582779158446699996123398561244438205293820632807534585, 33554433, 882240875864649936576412926532559157234060074030268376134119037191031556669440, 33554432, 4, [], [(16777183, 8388608), (861031, 524288), (262111, 131072), (131071, 65536), (52813, 32768), (3967, 2048), (47, 32)])
private def w454 : WindowState := (58270508258847426111367121090601562651341272219445079334335, 262145, 116487385592708041141826590049697572002202570889426118901760, 262144, 3, [], [(262111, 131072), (131071, 65536), (52813, 32768), (3967, 2048), (2503, 2048), (43, 32), (47, 32)])
private def w455 : WindowState := (116555466819425130931743932208981009869039306202777458057695, 524289, 233003213960557751931105707651598708299851901044116412170240, 524288, 3, [], [(524287, 262144), (131071, 65536), (52813, 32768), (8191, 4096), (3967, 2048), (2503, 2048), (43, 32), (47, 32)])
private def w456 : WindowState := (32115605021660249865254133970955695635775195, 32769, 64199701168081572910482187716509330634178560, 32768, 3, [], [(26407, 16384), (8191, 4096), (3967, 2048), (2503, 2048), (43, 32), (47, 32)])
private def w457 : WindowState := (212427456799115623653015058740487452243683429985067990396405, 524289, 424659021316374057746128667615200231115912176230038891397120, 524288, 3, [], [(524287, 262144), (131071, 65536), (126943, 65536), (20023, 16384), (8191, 4096), (3301, 2048), (43, 32), (47, 32)])
private def w458 : WindowState := (70259258584831771701770082112016611094065448857882374935840280355, 524289, 140454033091104116557260932184119248356036002526083139713724579840, 524288, 3, [], [(524287, 262144), (262111, 131072), (160183, 131072), (131071, 65536), (3967, 2048), (3301, 2048), (43, 32), (47, 32)])
private def w459 : WindowState := (511268723580391663726921187632917560545506489316472515, 262145, 1022062354983057128142100641600533847654248594685296640, 262144, 3, [], [(160183, 131072), (131071, 65536), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)])
private def w460 : WindowState := (3191778925231714125262488451539286694252863845205, 131073, 6380552083747797084241251570697034957637770280960, 131072, 3, [], [(131071, 65536), (20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)])
private def w461 : WindowState := (24351526464524678420569679422139807388765355, 65537, 48679749174101235078744900289131431256391680, 65536, 3, [], [(20023, 16384), (8191, 4096), (3967, 2048), (3301, 2048), (43, 32), (47, 32)])
private def w462 : WindowState := (27635973352721875526432447506809559139948665, 16385, 55242227056105957724246960310646091777310720, 16384, 2, [], [(16381, 8192), (5503, 4096), (3301, 2048), (2503, 2048), (47, 32), (31, 16)])
private def w463 : WindowState := (2725524466674956971027148023300698249269675646709490613565, 262145, 5448539021811255986155191125743886585679739810373676564480, 262144, 3, [], [(131071, 65536), (23311, 16384), (20023, 16384), (26407, 16384), (8191, 4096), (5503, 4096)])
private def w464 : WindowState := (392025957346637868427213061010879253548103375813772602007685865, 131073, 783684466105027196331030506526059917987648758046162666420961280, 131072, 3, [], [(131071, 65536), (63487, 32768), (52813, 32768), (20023, 16384), (8191, 4096), (5503, 4096), (47, 32)])
private def w465 : WindowState := (47111117459898483947442350782598839315156986329088745, 65537, 94175875439882662547575671168832519120224151645716480, 65536, 3, [], [(52813, 32768), (20023, 16384), (8191, 4096), (5503, 4096), (47, 32), (31, 16)])
private def w466 : WindowState := (1687074864338066999965353000843022961965, 16385, 3372129596881086419499875492042857512960, 16384, 2, [], [(8191, 4096), (5503, 4096), (3301, 2048), (2503, 2048), (47, 32), (31, 16)])
private def w467 : WindowState := (1786404730964549592730894409578828784185, 8193, 3570634318790510838089621069699450142720, 8192, 2, [], [(8191, 4096), (5827, 4096), (3301, 2048), (2503, 2048), (43, 32)])
private def w468 : WindowState := (138133172053194975279791339340260430671122812646529905, 524289, 276139088445897766767581904435035424249529285906268160, 524288, 3, [], [(524287, 262144), (16381, 8192), (5503, 4096), (7933, 4096), (2503, 2048), (127, 64), (47, 32), (13, 8)])
private def w469 : WindowState := (30044649460441015729122613870550323242123014412539402968052087407087861590792161701885, 134217729, 60061834875798026982021081594552412007937983723207815880488217202752476072149107343360, 134217728, 4, [], [(98554111, 67108864), (67108351, 33554432), (1281463, 1048576), (524287, 262144), (5503, 4096), (7933, 4096), (127, 64), (13, 8)])
private def w470 : WindowState := (304854350118799364230707878543497015990768912851736879530597028135009625228035, 67108865, 609430024348431316412460614474943592489961085775982801006701954787563567841280, 67108864, 4, [], [(67108351, 33554432), (1281463, 1048576), (524287, 262144), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w471 : WindowState := (4542718537649649061272685400115061924122810182770500194984630573548285, 16777217, 9081284313887358110246256896234668264390713778457602430867352468848640, 16777216, 4, [], [(1281463, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w472 : WindowState := (3544947093790182831086566994220716418751700347782573663839401195, 1048577, 7086648016555563098336166210080554946834802833678981563951349760, 1048576, 3, [], [(524287, 262144), (160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w473 : WindowState := (1513060367652826926184037630558843158400859660900235274428593980015644818012144439165, 1073741825, 3024737672394238851731599061105871725789157697953489923275305532931716422169358499840, 1073741824, 4, [], [(164027263, 134217728), (1015423, 524288), (1048447, 524288), (131071, 65536), (5503, 4096), (127, 64), (47, 32), (13, 8)])
private def w474 : WindowState := (9224444400153326500266224832141734623718373334682998852627285380087362781955, 67108865, 18440456779150073805605872089080701399671933185165424226519473817058342338560, 67108864, 4, [], [(1281463, 1048576), (1015423, 524288), (1048447, 524288), (131071, 65536), (5503, 4096), (127, 64), (47, 32), (13, 8)])
private def w475 : WindowState := (7089035481793437217982169890517459839917762550915044641830578795, 1048577, 14171565894435209311150277692082476945684538576822396970294312960, 1048576, 3, [], [(1048447, 524288), (160183, 131072), (131071, 65536), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w476 : WindowState := (6865744931340484926939663041373489192137336653867870646147618155, 1048577, 13725190116048652846460157847795176365537229218646328307330580480, 1048576, 3, [], [(1015423, 524288), (160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (127, 64), (47, 32), (13, 8)])
private def w477 : WindowState := (6761462889200347960347227747818878627072005118918786206485, 524289, 13516708405600668141052563114319906133336644809110606315520, 524288, 3, [], [(160183, 131072), (131071, 65536), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w478 : WindowState := (3188538516650814908874505468188260708748940053550715157126881900687361704395, 2097153, 6374159995759328308153713524824294291799172390633109702093239685112439767040, 2097152, 3, [], [(1048573, 524288), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w479 : WindowState := (298965499020482505962984568053373441969801968335752650793666422604962292561953443780531804879568029053985, 536870913, 597657718276178793636507042662579950486809567678595446339540649511058979120150441239105795386020976394240, 536870912, 4, [], [(41007103, 33554432), (33554167, 16777216), (16777183, 8388608), (1015423, 524288), (524221, 262144), (5503, 4096), (127, 64), (47, 32), (13, 8)])
private def w480 : WindowState := (11623231139012472823477026250890347682232975583275646129779681256140580724798417835, 8388609, 23235835649862083722934807719009340550752733389862878228046248697296053781617704960, 8388608, 4, [], [(3764323, 2097152), (1015423, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (127, 64), (13, 8)])
private def w481 : WindowState := (3087734803578883327354487447248907089596980807246255470048580118162171717145, 2097153, 6172644982169994857757942121615817488280162225638090193098747264394896343040, 2097152, 3, [], [(1015423, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (47, 32), (13, 8)])
private def w482 : WindowState := (3459492871218352628162526464694826022265430424390453096294100134156159555520358770848020370631172255, 1073741825, 6915823492202625330514143654724972994026777872627147339275487896932909145628189182065351767223173120, 1073741824, 4, [], [(536866807, 268435456), (41007103, 33554432), (770047, 524288), (524287, 262144), (524221, 262144), (5503, 4096), (7933, 4096), (127, 64), (13, 8)])
private def w483 : WindowState := (2341586631671242791998350436509394762205392510980701920228810037049018826905, 33554433, 4681032675247030009362382428292040591137458206156403706250102551695411118080, 33554432, 4, [], [(770047, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (13, 8)])
private def w484 : WindowState := (4250361954363081729019665428845003139048618644759211965920186360307453447015, 2097153, 8496833436641143357227578524630074022332992043552593029597578128717795819520, 2097152, 3, [], [(1397761, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (7933, 4096), (47, 32), (13, 8)])
private def w485 : WindowState := (4535111918148355248075397782293055977800587505768026868405445350329288764845, 2097153, 9066072317562179947331977491123231935911488268905944971113785044580004003840, 2097152, 3, [], [(1491403, 1048576), (524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (13, 8)])
private def w486 : WindowState := (3040835990103516787934178610538570713482933523513112732377127677984615, 1048577, 6078884271171446467444084561341683364072704826395761960618172570664960, 1048576, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w487 : WindowState := (5799945430848975442713968895926411895551355504739031737153749145, 524289, 11594551603644268927467507479365698555131349232474826737629265920, 524288, 3, [], [(524221, 262144), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w488 : WindowState := (8632909097518493538914265994889276721008926110302339131904897659642759359791856985, 2097153, 17257916791376575858680960900792916931153344747181664842647348959887400202571612160, 2097152, 3, [], [(1397761, 1048576), (1015423, 524288), (1048573, 524288), (262111, 131072), (131071, 65536), (20023, 16384), (47, 32), (13, 8)])
private def w489 : WindowState := (6082431868717229773081401676369814846694314141460786876387786640915495, 1048577, 12159276023820687243484084080455025336210941911314499776989976927928320, 1048576, 3, [], [(1048573, 524288), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w490 : WindowState := (3370991610734850942563487661544404488477832217282237289843354112112087569195, 2097153, 6738898396167413990700816393638938728921327612498877717060196337392119971840, 2097152, 3, [], [(1015423, 524288), (572311, 524288), (524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (127, 64), (47, 32)])
private def w491 : WindowState := (4535684229154323023265647494647637461343376705010973016999507792038903142515, 2097153, 9067213743852871875325316020437938555068582321093277422571552001733542543360, 2097152, 3, [], [(770047, 524288), (1015423, 524288), (524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (13, 8)])
private def w492 : WindowState := (5890139470908039409627785699636044892510946351340857138589602702223245, 1048577, 11774868246983138551525769848682080279500215987955656559813871345336320, 1048576, 3, [], [(1015423, 524288), (524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (127, 64), (47, 32), (13, 8)])
private def w493 : WindowState := (4466792882527107445139264616467853752912211664509246902029506710049805, 1048577, 8929485361635013428208626170385906335746035470003936702866538511728640, 1048576, 3, [], [(770047, 524288), (524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (13, 8)])
private def w494 : WindowState := (5800675650352650481255383913537555178985453698942073538406755315, 1048577, 11596011367648527660884290551220062042555834792121967335629127680, 1048576, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w495 : WindowState := (5800675650352650481255383913537555178985453698942073538406755315, 524289, 11596011367648527660884290551220062042555834792121967335629127680, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w496 : WindowState := (11063931873864220324469963805201264153002942470330322015245, 524289, 22117636428162627527016240217628597340690297683948454543360, 524288, 3, [], [(262111, 131072), (131071, 65536), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w497 : WindowState := (22130607453913229438121192599843406720761256486534611437165, 524289, 44240673329143754047446475366332186403353661000343240048640, 524288, 3, [], [(524287, 262144), (131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w498 : WindowState := (42210864381365987404076760628898688544177628830267795, 524289, 84382387789046772093670798046745655829150506973921280, 524288, 3, [], [(131071, 65536), (20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w499 : WindowState := (5070543877605054867894917386485812443386791392382271561111328557630410259305057185753915, 134217729, 10136452800754963366201952721768136399117289208557894126677301158465913437685691375943680, 134217728, 4, [], [(1281463, 1048576), (1015423, 524288), (1048573, 524288), (524221, 262144), (5503, 4096), (127, 64), (47, 32), (13, 8)])
private def w500 : WindowState := (3716231900288787219458618095321618608218726801480883924059215561356895, 524289, 7429046616312614295509820872298860229420640181818990584561625328517120, 524288, 3, [], [(524287, 262144), (524221, 262144), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w501 : WindowState := (7089055761384582493754767732161852745728856343948227797168017995, 524289, 14171565894435209311150277692082476945684538576822396970294312960, 524288, 3, [], [(524287, 262144), (262111, 131072), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w502 : WindowState := (13521326604292272159627775878787482325003016179970565352885, 262145, 27030116833563250181484752067723230258339955476422113361920, 262144, 3, [], [(262111, 131072), (160183, 131072), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w503 : WindowState := (27046006315586078011814718696131992727237148932888080993045, 524289, 54066833622402672564210252457279624533346579236442425262080, 524288, 3, [], [(524287, 262144), (160183, 131072), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w504 : WindowState := (84411745343090541191186180048990731382250402227268595, 262145, 168744174409199733940248414746311930394670850249850880, 262144, 3, [], [(262111, 131072), (20023, 16384), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w505 : WindowState := (322045794884955386043264800214377616285659137645, 131073, 643786527931570221661917099355664488442615562240, 131072, 3, [], [(20023, 16384), (8191, 4096), (5503, 4096), (7933, 4096), (127, 64), (47, 32), (13, 8)])
private def w506 : WindowState := (16083793381858631875506407641930660554645115, 8193, 32150745501976139715437330171577331624181760, 8192, 2, [], [(8191, 4096), (5503, 4096), (7933, 4096), (2503, 2048), (127, 64), (47, 32), (13, 8)])
private def w507 : WindowState := (4529930534502862120366735, 2049, 9045331642006298783907840, 2048, 2, [], [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)])
private def w508 : WindowState := (4529930534502862120366735, 1025, 9045331642006298783907840, 1024, 2, [], [(313, 256), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)])
private def w509 : WindowState := (14472621515983585049095, 513, 28806788668809868738560, 512, 2, [547], [(157, 128), (127, 64), (43, 32), (47, 32), (31, 16), (13, 8)])
private def w510 : WindowState := (9187910161424995, 65, 17804828835053568, 64, 1, [137, 547], [(43, 32), (47, 32), (31, 16), (5, 4), (13, 8)])
private def w511 : WindowState := (1981520419828612669359455598306863414827465, 262145, 3961201663527571646073095892465045177630720, 262144, 3, [], [(210943, 131072), (131071, 65536), (15607, 8192), (191, 128), (127, 64), (79, 64), (43, 32)])
private def w512 : WindowState := (71668253486246477051133678440905, 65537, 143268214829033571469881287639040, 65536, 3, [], [(15607, 8192), (191, 128), (127, 64), (103, 64), (79, 64), (43, 32)])
private def w513 : WindowState := (74726564296898117578849128549295, 65537, 149381530505362143907025120133120, 65536, 3, [], [(16273, 8192), (1951, 1024), (191, 128), (127, 64), (43, 32)])
private def w514 : WindowState := (60537104229460325941250418586945, 131073, 121017948763837686203159590993920, 131072, 3, [], [(13183, 8192), (1951, 1024), (191, 128), (127, 64), (79, 64), (43, 32)])
private def w515 : WindowState := (2353694656202825476205665, 4097, 4702434768012304648765440, 4096, 2, [], [(191, 128), (127, 64), (103, 64), (79, 64), (43, 32), (61, 32)])
private def w516 : WindowState := (682314056344007436076740418646028553765, 65537, 1363971033214642015061550368727729438720, 65536, 3, [], [(16381, 8192), (1951, 1024), (823, 512), (257, 256), (127, 64), (79, 64)])
private def w517 : WindowState := (22333418212423871900246831157049343042241171307855, 262145, 44645975088513170949706986354329310628763161067520, 262144, 3, [], [(262111, 131072), (131071, 65536), (15607, 8192), (823, 512), (257, 256), (127, 64), (79, 64)])
private def w518 : WindowState := (85205955539538103705097577579915925093724305, 262145, 170331671531685580781143123375996942638120960, 262144, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (823, 512), (257, 256), (127, 64), (79, 64)])
private def w519 : WindowState := (650074810900489839133733454234086297455, 65537, 1299527523282513281106133448608375111680, 65536, 3, [], [(15607, 8192), (8191, 4096), (823, 512), (257, 256), (127, 64), (79, 64)])
private def w520 : WindowState := (685063139288803510234671245068752312055, 65537, 1369466216232110356716663439435581358080, 65536, 3, [], [(16447, 16384), (8191, 4096), (1951, 1024), (823, 512), (127, 64), (79, 64)])
private def w521 : WindowState := (2606451887058198006794431465, 4097, 5206770896881624322345533440, 4096, 2, [], [(823, 512), (257, 256), (127, 64), (79, 64), (61, 32)])
private def w522 : WindowState := (1998385347185568581151016105, 4097, 3993542726734449722964049920, 4096, 2, [], [(631, 512), (257, 256), (127, 64), (103, 64), (61, 32)])
private def w523 : WindowState := (955754187249026545747610718240127720849508295698835415, 524289, 1910631331494001865119544020521841059782054253774766080, 524288, 3, [], [(524287, 262144), (210943, 131072), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (79, 64), (43, 32)])
private def w524 : WindowState := (1818177093046937397607038215491512554180686893881752735, 524289, 3634677572021792610598507570289596078569767271829340160, 524288, 3, [], [(524287, 262144), (401287, 262144), (131071, 65536), (6121, 4096), (127, 64), (79, 64), (43, 32)])
private def w525 : WindowState := (8641955027539964792286678027169040344313815, 262145, 17275864959106734159208545013917167533424640, 262144, 3, [], [(131071, 65536), (6121, 4096), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)])
private def w526 : WindowState := (10771669246568787986978415055654465, 8193, 21529629147602486520632675621928960, 8192, 2, [], [(3061, 2048), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)])
private def w527 : WindowState := (10771669246568787986978415055654465, 4097, 21529629147602486520632675621928960, 4096, 2, [], [(3061, 2048), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)])
private def w528 : WindowState := (9304060831218105035631284645643782640459095673541128075069350440793162485, 33554433, 18599616663532437742573573186157342673151468280828952807192059882042818560, 33554432, 4, [], [(1048573, 524288), (195967, 131072), (131071, 65536), (16273, 8192), (15583, 8192), (16381, 8192), (5503, 4096), (127, 64)])
private def w529 : WindowState := (658893501344331179171215109227360620970315089250855, 65537, 1317164157882337278034728679487027346703643867873280, 65536, 3, [], [(16273, 8192), (15583, 8192), (16381, 8192), (5503, 4096), (1531, 1024), (127, 64)])
private def w530 : WindowState := (160481219890473687602132069817374173633497749395451944285, 131073, 320812164442734234479118895505671490514747332613352980480, 131072, 3, [], [(131071, 65536), (48991, 32768), (10111, 8192), (15583, 8192), (8191, 4096), (5503, 4096), (127, 64), (103, 64)])
private def w531 : WindowState := (21142896371284144523808743776665696029433894685, 32769, 42265303007968923569000901970169467911033323520, 32768, 3, [], [(10111, 8192), (13183, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64)])
private def w532 : WindowState := (158619332773911505401690659280602441245, 8193, 317029540745358024478097297301244477440, 8192, 2, [], [(8191, 4096), (5503, 4096), (1531, 1024), (487, 256), (127, 64), (103, 64), (79, 64)])
private def w533 : WindowState := (3519003347457950992152373425565, 4097, 7031230943044574304582846382080, 4096, 2, [], [(1531, 1024), (487, 256), (127, 64), (103, 64), (79, 64), (43, 32)])
private def w534 : WindowState := (2451007964595392556015683406385, 4097, 4897755098536463734656561315840, 4096, 2, [], [(631, 512), (823, 512), (383, 256), (127, 64), (43, 32), (61, 32)])
private def w535 : WindowState := (22949737122308826108339083502432722954188813033875690031643026827405955, 8388609, 45878490108160647969321125125335599644697477409389360620952140570951680, 8388608, 4, [], [(1685503, 1048576), (524287, 262144), (131071, 65536), (16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (127, 64)])
private def w536 : WindowState := (13615957445527433714647249813517224801254470050706341093218479485, 2097153, 27219448964915329758529867105231194731485346465739245128431697920, 2097152, 3, [], [(524287, 262144), (131071, 65536), (16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64)])
private def w537 : WindowState := (198140148109185369718208137327512604280306529662823805, 65537, 396095113900305728872333814873581209852787236242718720, 65536, 3, [], [(16381, 8192), (6793, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64)])
private def w538 : WindowState := (188778053326418171368785446509400477077269031710377335, 131073, 377380816613110231732351738648935143656592795951431680, 131072, 3, [], [(15607, 8192), (8191, 4096), (6793, 4096), (6121, 4096), (823, 512), (127, 64)])
private def w539 : WindowState := (9798734064966537699142541012934928834690246045255, 65537, 19587790311394233751330469341859618561417659023360, 65536, 3, [], [(8191, 4096), (5503, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64), (79, 64)])
private def w540 : WindowState := (59469855704142130316634093477195070311362328219634960068850799937462254941085577639154390297046995, 134217729, 118885350297545510162087362919782959434837027471598836460306736967027016445659360724416149701263360, 134217728, 4, [], [(67108351, 33554432), (63926143, 33554432), (1685503, 1048576), (1048573, 524288), (12241, 8192), (5503, 4096), (127, 64), (79, 64)])
private def w541 : WindowState := (930290064647606384083489809125431989716043531980882376539607589612629295358638759719233965, 67108865, 1859729726503533674142575577838434294345002687344927866450176268523673451126026946415165440, 67108864, 4, [], [(67108351, 33554432), (1685503, 1048576), (1048573, 524288), (499423, 262144), (12241, 8192), (5503, 4096), (127, 64), (79, 64)])
private def w542 : WindowState := (8224552658441131446208260004227655486779880543151839584590093221350917695405, 1048577, 16441577035725851066268380858478026454578359387786136862018771426807046471680, 1048576, 3, [], [(1048573, 524288), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)])
private def w543 : WindowState := (22809892032708151874804738404474971968949386584233153525885461479847334555132660655, 2097153, 45598916258823912292479809477652697678421403984109932077975408844507345367030824960, 2097152, 3, [], [(2080543, 1048576), (1397761, 1048576), (524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192)])
private def w544 : WindowState := (10963432158195313374827984042855625655874157171581242745708914201651845001585, 2097153, 21916823801286544428995401912986554323494914783878606786482481910744182947840, 2097152, 3, [], [(1397761, 1048576), (524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (823, 512), (79, 64)])
private def w545 : WindowState := (7843567074911457233982049894692744793905508289028841658701962783087985, 1048577, 15679939647297998106255143517270146365042771790818899631326707916472320, 1048576, 3, [], [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)])
private def w546 : WindowState := (9192570364055481302183565305064481338599172032691459841585421966654035, 1048577, 18376707378138872683776959011222722167866428034287718265472504865751040, 1048576, 3, [], [(783421, 524288), (131071, 65536), (15607, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)])
private def w547 : WindowState := (15705258017575196244430172208113652743076526890088845845509643695, 524289, 31396047541363647134008665016639461389606370120016057761194311680, 524288, 3, [], [(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)])
private def w548 : WindowState := (29955459543294409825973507273904660506700579816186260283985, 262145, 59883208353736204402940111192015574244702091445953479311360, 262144, 3, [], [(131071, 65536), (15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)])
private def w549 : WindowState := (228543762871225593960323086524896128866801808303791535, 65537, 456872622327699313376923455749630540807358485763194880, 65536, 3, [], [(15607, 8192), (12241, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)])
private def w550 : WindowState := (2138915010371753564322848099608750805438046282929030758686848136726872532502984915, 16777217, 4275874556196755502797594776002859013835403730564388244366302169547602968245698560, 16777216, 4, [], [(11184127, 8388608), (524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (79, 64)])
private def w551 : WindowState := (191245593900333353181955828971608674100182006421156587249666257967821049645, 8388609, 382316310775123058569930063032438381770613116245127760015470331665338859520, 8388608, 4, [], [(524287, 262144), (499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w552 : WindowState := (254978683155390685269059500124850062001815653949904160476280094649138140845, 1048577, 509723968052477300500583025932652832726884332962559252305782099908304568320, 1048576, 3, [], [(699007, 524288), (499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (79, 64)])
private def w553 : WindowState := (364772717805960005077287495153625159693416022943839132478330109210835, 1048577, 729210492658849827899799467148663295308328850260024566679897940951040, 1048576, 3, [], [(499423, 262144), (131071, 65536), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w554 : WindowState := (1404752820740542689892142533423966138239096065421366727794426537785462734569779665, 16777217, 2808221342959360156356372308165783766003136834811338287378039934338471632484433920, 16777216, 4, [], [(6267367, 4194304), (131071, 65536), (15607, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w555 : WindowState := (286101132836273859131096008822424407623733155588257189641284372984595, 524289, 571939875737616501782626082999089344388367620685138765985047138795520, 524288, 3, [], [(391711, 262144), (131071, 65536), (15607, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w556 : WindowState := (4849467870348998827684124809926955406443239537932230245984091113424346351850275995, 16777217, 9694502490740818067950207965167672403120894691994543937936568709379008014193786880, 16777216, 4, [], [(9059551, 8388608), (2588671, 2097152), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (127, 64)])
private def w557 : WindowState := (1907198704920560786612186666295108542617765334504911374128337359931610905575587730104615, 16777217, 3812653724538279178839482223039595440192080529780883616449498275883169721061985086341120, 16777216, 4, [], [(4194271, 2097152), (1132447, 1048576), (1048573, 524288), (15607, 8192), (12241, 8192), (16381, 8192), (127, 64), (79, 64)])
private def w558 : WindowState := (676785584608286420041577126405211691299553293602922244170918638553019085017028185, 2097153, 1352951693157704222738672692765520636584531951626744324955602183259515026229166080, 2097152, 3, [], [(1685503, 1048576), (1048573, 524288), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (127, 64), (79, 64), (43, 32)])
private def w559 : WindowState := (401533301695865519101168687569948965560757408087035291050160479425441001895, 1048577, 802698595291203238164176823529057561764630609969922542429802707830723051520, 1048576, 3, [], [(1048573, 524288), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w560 : WindowState := (267672912251719116275500724119548487868492087393719157074518918798919329805, 1048577, 535100755595039923841965291015607356404002877635584724148006274421584035840, 1048576, 3, [], [(699007, 524288), (524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (79, 64)])
private def w561 : WindowState := (382933092589515006681622250019740128308431943304887014113619632992115, 1048577, 765514494247619374659467833008502558488605105571874319246712876564480, 1048576, 3, [], [(524287, 262144), (131071, 65536), (15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w562 : WindowState := (5572463044566734328575913840934794417907933079259264986995, 262145, 11139702026377481156079270775204387005776590457708142919680, 262144, 3, [], [(15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w563 : WindowState := (5572463044566734328575913840934794417907933079259264986995, 65537, 11139702026377481156079270775204387005776590457708142919680, 65536, 3, [], [(15607, 8192), (12241, 8192), (16381, 8192), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w564 : WindowState := (22963770040386664766216913067795569898541189232013329030594601562160750985, 262145, 45906182186204050899080699925838907137987938706671977913023823548283617280, 262144, 3, [], [(262111, 131072), (131071, 65536), (80263, 65536), (24481, 16384), (15607, 8192), (823, 512), (43, 32)])
private def w565 : WindowState := (8327908417925537091622425171840834023857158275645324836495, 65537, 16647673361602581715488506111497607293091349504676520263680, 65536, 3, [], [(24481, 16384), (15607, 8192), (8191, 4096), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w566 : WindowState := (220384713175006583284987474493409228810375654171161335, 65537, 440551269543603919933005136022339315904212175798927360, 65536, 3, [], [(10111, 8192), (12241, 8192), (8191, 4096), (1951, 1024), (823, 512), (127, 64), (43, 32)])
private def w567 : WindowState := (1780616766303205106149834819722865497853942585, 8193, 3558828181575987236796960272866936511885475840, 8192, 2, [], [(8191, 4096), (6121, 4096), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w568 : WindowState := (35514945532126992840689101925375506735, 4097, 70961657670497795572005298849877852160, 4096, 2, [], [(3061, 2048), (1951, 1024), (823, 512), (127, 64), (79, 64), (43, 32)])
private def w569 : WindowState := (3884323240246263955650845335, 1025, 7749612497684278061165445120, 1024, 2, [], [(823, 512), (383, 256), (127, 64), (79, 64), (43, 32), (61, 32)])
private def w570 : WindowState := (43519362594253193485393570754495718925886641937577023112154263285295811245, 134217729, 86998944297634829502407339134221863490592114828375478006983525995915509760, 134217728, 4, [], [(50145301, 33554432), (33554167, 16777216), (210943, 131072), (1951, 1024), (631, 512), (127, 64), (43, 32)])
private def w571 : WindowState := (867865218203659670631821927930908599509386571187936893870758962745, 67108865, 1734937089373493642583054722339130861961746981369769754442470522880, 67108864, 4, [], [(33554167, 16777216), (210943, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)])
private def w572 : WindowState := (25864603290663114081533358522382886140770133592883914950735, 16777217, 51705561269571447653926472631928494306929231008492588892160, 16777216, 4, [], [(4194271, 2097152), (210943, 131072), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (43, 32)])
private def w573 : WindowState := (24639758505000797466481426541080347898290254010769889718895, 33554433, 49256992029997247597560673823447745978442306083301558845440, 33554432, 4, [], [(3995647, 2097152), (210943, 131072), (131071, 65536), (8191, 4096), (3061, 2048), (631, 512), (127, 64), (43, 32)])
private def w574 : WindowState := (7969095671832000761439690642490961270536206877110179106295, 524289, 15930887734970919135858936536440557515323985206849453424640, 524288, 3, [], [(524287, 262144), (519943, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (127, 64), (43, 32)])
private def w575 : WindowState := (35332529241692866811247013082419259672874389775161214960710880939873895, 2097153, 70632709086735601457377140543159990867334644163201008319497894132449280, 2097152, 3, [], [(2096893, 1048576), (1048573, 524288), (131071, 65536), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)])
private def w576 : WindowState := (23553615501875411393512269411574243706596401560564801292844304357577805, 2097153, 47085688481023637152474007801827223349228433040711299749369700165877760, 2097152, 3, [], [(2096893, 1048576), (699007, 524288), (524287, 262144), (131071, 65536), (3061, 2048), (1951, 1024), (631, 512), (103, 64)])
private def w577 : WindowState := (11232626319929253134762846464542656066187641219921474912093418385, 2097153, 22454968387063741492166035956909230199155719383388621336781783040, 2097152, 3, [], [(699007, 524288), (1048447, 524288), (524287, 262144), (131071, 65536), (3061, 2048), (1951, 1024), (631, 512), (103, 64)])
private def w578 : WindowState := (15326864044389482619132656161331071426168266285170065, 524289, 30639622218875338759287416599557947616135555380674560, 524288, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)])
private def w579 : WindowState := (29233728939282268336107239281788546018055504495, 131073, 58440441549063375013899644087901969177504645120, 131072, 3, [], [(131071, 65536), (8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)])
private def w580 : WindowState := (223037353337368817939187457803698346835345, 131073, 445865185158259391890713837340560677928960, 131072, 3, [], [(8191, 4096), (3061, 2048), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)])
private def w581 : WindowState := (3515724475445921362085509785823057893807543164601782876449214679625214956425862241167278966913728505, 67108865, 7028235298327011221431124762274755475815637417626380229934037453693682268428281973010915946596925440, 67108864, 4, [], [(63926143, 33554432), (16777183, 8388608), (4534471, 4194304), (4194271, 2097152), (48991, 32768), (16381, 8192), (631, 512), (127, 64)])
private def w582 : WindowState := (3690065712638552222043601873865607570726960707333409548128881925409571461907819954358689385991068705, 33554433, 7376758295563139731905578472876183045464065300417085164008323647701330348634268866465967023859957760, 33554432, 4, [], [(33548287, 16777216), (33554167, 16777216), (4534471, 4194304), (524287, 262144), (499423, 262144), (48991, 32768), (631, 512), (127, 64)])
private def w583 : WindowState := (3278062946326540854811484158253380778600419951824147684361329225207795900529994541145, 16777217, 6553128988571763358563472133926286459536022498932789169040522769544316171259100528640, 16777216, 4, [], [(4534471, 4194304), (4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (631, 512), (127, 64)])
private def w584 : WindowState := (722920699311240683822100562172165348196166642553044816994381312662005314518495, 8388609, 1445180163990815988843568145073183043039194530020868839644510489764699433861120, 8388608, 4, [], [(4194271, 2097152), (524287, 262144), (499423, 262144), (48991, 32768), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)])
private def w585 : WindowState := (172359082021939136460686627586096689554911125807808989212757428564345345, 2097153, 344560430031913998148801066090416416255119965996689971381090804259880960, 2097152, 3, [], [(524287, 262144), (499423, 262144), (131071, 65536), (48991, 32768), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)])
private def w586 : WindowState := (33159589569412015784871989174960699110052998218868639103387947657798896261534510761618361228859645, 16777217, 66288862503545743644852305833898966603597215875919769248717553818424761437819385230234550334914560, 16777216, 4, [], [(5591041, 4194304), (4194271, 2097152), (1048573, 524288), (48991, 32768), (15607, 8192), (16381, 8192), (631, 512), (103, 64)])
private def w587 : WindowState := (658258603402820353327556083606203270365104775428098847237345, 262145, 1315909658211576196001186105080248858791345566786854668206080, 262144, 3, [], [(131071, 65536), (48991, 32768), (15607, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)])
private def w588 : WindowState := (1193127740655500542815692589409046134757323148259065120443471393499887951126679966649889045, 16777217, 2385164787472058290505073222446917753869655571026578283491624527464399387951341529139773440, 16777216, 4, [], [(2795521, 2097152), (1048573, 524288), (195967, 131072), (249727, 131072), (131071, 65536), (13183, 8192), (16381, 8192), (631, 512)])
private def w589 : WindowState := (86590141337402665505188117348402253300132415360505, 32769, 173097548469136726476843194018829055829636976476160, 32768, 3, [], [(13183, 8192), (16381, 8192), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64)])
private def w590 : WindowState := (23314067203774603886129726086936617115500294902977271280694364384567657483103163986496256444202692113044088620501407174281855, 137438953473, 46606823559551175516074218622557137605999434199853832848769198347430760483197657348102348577849309982230019333257235718471680, 137438953472, 5, [], [(2147483647, 1073741824), (82706431, 67108864), (100335583, 67108864), (63926143, 33554432), (16777183, 8388608), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (127, 64)])
private def w591 : WindowState := (10856458551544259506125927713263102261705043336694275316497608880077147094151150007102362090398117063307299131438465, 1073741825, 21702993456065270824392427980227925631217395048520449944198689585286546723543506743434047595527633085022689464156160, 1073741824, 4, [], [(82706431, 67108864), (100335583, 67108864), (63926143, 33554432), (16777183, 8388608), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (127, 64)])
private def w592 : WindowState := (1219821759663476595969204082282355743533041300914321408826083606162796088152405962945, 8388609, 2438528270136190180205364723608345415502453064062183859587099251159138515176831057920, 8388608, 4, [], [(3135487, 2097152), (524287, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)])
private def w593 : WindowState := (389037415770971653197479078140765929992068632692248894294916102717949743740735, 2097153, 777718897388920059718093235760540437565843997509218296988251669647320772771840, 2097152, 3, [], [(524287, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)])
private def w594 : WindowState := (27356010198574782994557309939908330440341118421840476953942047476785605628972515325292318356870880620456982081705, 67108865, 54687014158862971149587958951107235305456324585656280478138124199927204448404036423421333238272602494084401070080, 67108864, 4, [], [(63926143, 33554432), (33554167, 16777216), (2795521, 2097152), (1048573, 524288), (262111, 131072), (13183, 8192), (1531, 1024), (631, 512)])
private def w595 : WindowState := (1087698542631174043988594831742685455445117232121655840766333508669569087549469625855, 2097153, 2174401420620934498668228062812212943519394857438108480830053498121583752920810127360, 2097152, 3, [], [(1397761, 1048576), (1048573, 524288), (499423, 262144), (262111, 131072), (131071, 65536), (13183, 8192), (1531, 1024), (631, 512)])
private def w596 : WindowState := (2834257658303466262035201831132687902529463536669254612009035, 262145, 5665889266447230753781723582422599919759993452814465037762560, 262144, 3, [], [(262111, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (5503, 4096), (1531, 1024), (631, 512), (127, 64)])
private def w597 : WindowState := (49465451045948162061932020519979662533014642785813448821918185374977558496350697175785702070007822603646609335, 68719476737, 98885686870409491694397745407764612414468675460273577877463147539385432955700139680713400946189073244340879360, 68719476736, 5, [], [(398204941, 268435456), (63926143, 33554432), (16777183, 8388608), (1048447, 524288), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512)])
private def w598 : WindowState := (9759783346812798703173481674002596072120709188509377909137251785140991798949692372395, 33554433, 19510645049843657702413558451899364663940614618966318684699863875876575263251297730560, 33554432, 4, [], [(16777183, 8388608), (1048447, 524288), (499423, 262144), (195967, 131072), (131071, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64)])
private def w599 : WindowState := (554848803712941057217282841607075074034541835184529256627708743109576395, 524289, 1109189283247650873298447870915895502846417197338630346157563463157678080, 524288, 3, [], [(524287, 262144), (499423, 262144), (195967, 131072), (131071, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64)])
private def w600 : WindowState := (2119029611594917317366506545858737138826647416134629292748395, 262145, 4236101314579763293390217948816506154146038323163934060707840, 262144, 3, [], [(195967, 131072), (131071, 65536), (13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64)])
private def w601 : WindowState := (10813196158510960097192417834935153055497340961154833685, 262145, 21616290999447681730640808442278872847332413063173242880, 262144, 3, [], [(131071, 65536), (13183, 8192), (15607, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (631, 512), (127, 64)])
private def w602 : WindowState := (3774934202128663170702052553376227973657176420250644052084935356905691836339316795, 2097153, 7546414592579775004350171809905746710180491536868983958435499067654742895272919040, 2097152, 3, [], [(524287, 262144), (499423, 262144), (262111, 131072), (131071, 65536), (48991, 32768), (52321, 32768), (5503, 4096), (631, 512)])
private def w603 : WindowState := (14416895742775304007788741088276160086177021292203881763228537375928795, 262145, 28820488314124537591077243868182555568314058210971606270539548506193920, 262144, 3, [], [(262111, 131072), (131071, 65536), (48991, 32768), (52321, 32768), (15607, 8192), (5503, 4096), (631, 512)])
private def w604 : WindowState := (163714655024545744176615233913386165867860574810245, 32769, 327261561981422374223635515233208757831003243806720, 32768, 3, [], [(26161, 16384), (15607, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (631, 512)])
private def w605 : WindowState := (400971759364763346984432727962676250452435, 8193, 801450679004265085880629967577546038968320, 8192, 2, [], [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (631, 512), (127, 64), (103, 64)])
private def w606 : WindowState := (24114897728493350109500938971017850378905144907513477522235, 262145, 48207498034877318043142070050123867175944165615430711377920, 262144, 3, [], [(31231, 16384), (12241, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64), (103, 64)])
private def w607 : WindowState := (1398267538920081619295005755683355709796664993070342549197658450654721317195, 2097153, 2795256103649094124417980631422517680246881141620619304918672230310865797120, 2097152, 3, [], [(783487, 524288), (524287, 262144), (131071, 65536), (31231, 16384), (13183, 8192), (16381, 8192), (5503, 4096), (631, 512), (127, 64)])
private def w608 : WindowState := (2494545325536316753522913003112652743799317994273032062955822207191177292085, 2097153, 4986806130979370585809515197856765078440564601211403468696052950375470202880, 2097152, 3, [], [(1397761, 1048576), (524287, 262144), (131071, 65536), (31231, 16384), (13183, 8192), (16381, 8192), (6121, 4096), (631, 512)])
private def w609 : WindowState := (730288807502752354335406229123644749382392648180273805, 65537, 1459860729962148669146930247462375609316081730605547520, 65536, 3, [], [(15493, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (103, 64)])
private def w610 : WindowState := (541548510047519769431438242112086582449243451294063755990794783471964484514397706829429304072524736895, 16777217, 1082601953865740081730855551623472960578872473579936320842204912827900343657840148150617326970029998080, 16777216, 4, [], [(13393927, 8388608), (4194271, 2097152), (2096893, 1048576), (1048573, 524288), (97927, 65536), (5503, 4096), (631, 512), (61, 32)])
private def w611 : WindowState := (32279053305708135020462406821399490341675665441842568671209045853850802425943944960080536731735, 16777217, 64528597207437910663093353961275816195210543902489891025320062267534171821584302839123054428160, 16777216, 4, [], [(3348481, 2097152), (2096893, 1048576), (1048573, 524288), (131071, 65536), (97927, 65536), (5503, 4096), (631, 512), (61, 32)])
private def w612 : WindowState := (4597234742853238908229558773072793148803415553105746781397218802586312007853741795, 1048577, 9190259581474700119777695502153844850561396337745151825764633096870208013357547520, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (131071, 65536), (97927, 65536), (13183, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)])
private def w613 : WindowState := (287216684136532682263671396862868626885036500068850463343757113220405606540443893158142839064858121245, 8388609, 574170764664329082254741241089333504254736985007937055660607374434997631853124945442386863052092866560, 8388608, 4, [], [(7995391, 4194304), (2795521, 2097152), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512)])
private def w614 : WindowState := (35922781529575311859503981339107571710381205880844409403337136760466824766974359747777543220195, 4194305, 71812709703830541673846790887718013607680146890601118201660078009308065427326758393132802375680, 4194304, 3, [], [(2795521, 2097152), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)])
private def w615 : WindowState := (12850120435359030341572816422809047655296170510199855198131989264422204221314867514061795, 2097153, 25688479541148501665823696214058774571504050724909737144497549298237704953610366290493440, 2097152, 3, [], [(1397761, 1048576), (2096893, 1048576), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)])
private def w616 : WindowState := (6128171745224496596427579482028433332218749602483224083504494156078638357472158815, 2097153, 12250728716448471723331601985631498097426026649372708942129430146796979224324341760, 2097152, 3, [], [(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (631, 512), (61, 32)])
private def w617 : WindowState := (4181687051674940845984864817962579741118886424661788976825977581958945, 524289, 8359528790150349450019751703985045361443066570666032144223158675701760, 524288, 3, [], [(524287, 262144), (131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)])
private def w618 : WindowState := (7975950293779820682154745049872645595101321269956701151899584735, 262145, 15944535808850001239814284713716593478094227925617279327818219520, 262144, 3, [], [(131071, 65536), (97927, 65536), (13183, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)])
private def w619 : WindowState := (832176356228658565807567613652478449096489080927788442984000708911973190439047731984413984288249838000316253525334722195, 67108865, 1663592006256797058473085101408266558491273224501127828776337892679837848607786273199128321579420668614295260123082260480, 67108864, 4, [], [(33554167, 16777216), (6267367, 4194304), (1048573, 524288), (499711, 262144), (524221, 262144), (13183, 8192), (5503, 4096), (631, 512), (127, 64)])
private def w620 : WindowState := (24800983920377417380308312039231325548820481251338721744574994483158326965442108337376218705958334116901672854085, 16777217, 49579295372688038591005597319780557768300892589592083724929132281862505087528508327166041535567821816183767695360, 16777216, 4, [], [(6267367, 4194304), (4194271, 2097152), (1048573, 524288), (499711, 262144), (524221, 262144), (13183, 8192), (5503, 4096), (631, 512), (127, 64)])
private def w621 : WindowState := (1257655066005592120392610003409164954387604581882190038448194867161768003378296122612461210278785585, 2097153, 2514158814172652494257336222359931131178085834236138720676071923605822224143172771031719784564654080, 2097152, 3, [], [(1397761, 1048576), (783421, 524288), (524287, 262144), (499711, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (631, 512)])
private def w622 : WindowState := (21348395309290824581782985078345798498653103019490241665991524855, 262145, 42676805100985331314539271657561512026491241218440040837892014080, 262144, 3, [], [(262111, 131072), (131071, 65536), (13183, 8192), (12241, 8192), (5503, 4096), (631, 512), (127, 64), (61, 32)])
private def w623 : WindowState := (81447918283821833428520684283932374065388720883481584771305, 262145, 162818967086532975653687246892784428131833877191582380195840, 262144, 3, [], [(131071, 65536), (13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)])
private def w624 : WindowState := (621403043265267171445405042182728247021757069706354455, 65537, 1242210137073768429975030875341678071074172036678942720, 65536, 3, [], [(13183, 8192), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (61, 32)])
private def w625 : WindowState := (30188575353777792925245993360724065857809314011764646297785, 32769, 60348392955182497425568525750696878782450167732041909534720, 32768, 3, [], [(26161, 16384), (24481, 16384), (8191, 4096), (5503, 4096), (631, 512), (61, 32)])
private def w626 : WindowState := (2015001579340544987485679464291592168270540524041022961437657735, 65537, 4028125087051362762092485372925860307433221588889894966358179840, 65536, 3, [], [(52321, 32768), (31231, 16384), (12241, 8192), (8191, 4096), (5503, 4096), (631, 512)])
private def w627 : WindowState := (47136694475101810774892288719011472883392025313385, 16385, 94221035882415687953203191394241358546281252782080, 16384, 2, [], [(12241, 8192), (8191, 4096), (5503, 4096), (631, 512), (127, 64), (103, 64), (61, 32)])
private def w628 : WindowState := (3850722528804984133231949082510536139481416985, 8193, 7696539444732534549354941299970704014563082240, 8192, 2, [], [(8191, 4096), (5503, 4096), (6121, 4096), (631, 512), (127, 64), (103, 64), (61, 32)])
private def w629 : WindowState := (13956721344116848500581888911946545, 4097, 27882634469845843198852153674301440, 4096, 2, [], [(3061, 2048), (631, 512), (127, 64), (103, 64), (43, 32), (61, 32)])
private def w630 : WindowState := (2978138474599504928330113495, 1025, 5943877546767553076039516160, 1024, 2, [], [(631, 512), (383, 256), (127, 64), (103, 64), (43, 32), (61, 32)])
private def w631 : WindowState := (4719712321076869933962145, 1025, 9404869536024609297530880, 1024, 2, [], [(383, 256), (127, 64), (103, 64), (79, 64), (43, 32), (61, 32)])
private def w632 : WindowState := (4746514512658922334698142031851595, 4097, 9485727187090496138096095128453120, 4096, 2, [], [(1523, 1024), (631, 512), (823, 512), (487, 256), (43, 32)])
private def w633 : WindowState := (6001305222883644015246905, 513, 11952021702031274315612160, 512, 2, [547], [(487, 256), (127, 64), (103, 64), (79, 64), (43, 32)])
private def w634 : WindowState := (12323008671218981550815, 257, 24491847750064086712320, 256, 2, [547], [(127, 64), (103, 64), (79, 64), (43, 32), (61, 32)])
private def w635 : WindowState := (12323008671218981550815, 129, 24491847750064086712320, 128, 2, [137, 547], [(127, 64), (103, 64), (79, 64), (43, 32), (61, 32)])
private def w636 : WindowState := (2909685519872784250112515, 257, 5804567916765188550819840, 256, 2, [547], [(157, 128), (191, 128), (103, 64), (43, 32), (61, 32)])
private def w637 : WindowState := (182127971973878983789432292345166317290030111106635, 262145, 364087943728196202362648264233158354343371598725120, 262144, 3, [], [(262111, 131072), (131071, 65536), (40063, 32768), (13183, 8192), (257, 256), (61, 32)])
private def w638 : WindowState := (694850547950597204197581529753296570117355285, 262145, 1389054845746078784499176932888072100260085760, 262144, 3, [], [(131071, 65536), (40063, 32768), (13183, 8192), (8191, 4096), (257, 256), (61, 32)])
private def w639 : WindowState := (10037534993179966757792130939115, 16385, 20063558659113875408171386798080, 16384, 2, [], [(8191, 4096), (313, 256), (257, 256), (103, 64), (61, 32)])
private def w640 : WindowState := (10037534993179966757792130939115, 8193, 20063558659113875408171386798080, 8192, 2, [], [(8191, 4096), (313, 256), (257, 256), (103, 64), (61, 32)])
private def w641 : WindowState := (84513390124314439401986301528392611599484080079883450107192855, 262145, 168948704151992334024021649613973897243280241665507054866923520, 262144, 3, [], [(249727, 131072), (262111, 131072), (131071, 65536), (40063, 32768), (5503, 4096), (1531, 1024), (103, 64)])
private def w642 : WindowState := (1380651835128816672661995132692777490645519510160829963837694160168374993689893241512645, 16777217, 2760041565160450578026152249327190412242378781958655410300587653693264153767616320634880, 16777216, 4, [], [(16777183, 8388608), (4194271, 2097152), (524221, 262144), (210943, 131072), (40063, 32768), (5503, 4096), (1951, 1024), (1531, 1024)])
private def w643 : WindowState := (34732719625656534243721563802016718088471285658035823061392957459408348215, 1048577, 69433640155102857058623369262506939137332121223731266774706460279145758720, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (195967, 131072), (249727, 131072), (131071, 65536), (40063, 32768), (5503, 4096), (103, 64)])
private def w644 : WindowState := (1291144280639524449523634229849260457212192915084215, 131073, 2581075579171542832595601800346218653348148879032320, 131072, 3, [], [(131071, 65536), (40063, 32768), (8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (103, 64)])
private def w645 : WindowState := (245880844390778736840186289539337305158455, 32769, 491514674233084447200230097303416906711040, 32768, 3, [], [(8191, 4096), (5503, 4096), (1951, 1024), (1531, 1024), (313, 256), (103, 64)])
private def w646 : WindowState := (150591089671858479574132128615627422721685021659085, 32769, 301036693648572988263889944985041967228428264407040, 32768, 3, [], [(13183, 8192), (15607, 8192), (16381, 8192), (1531, 1024), (313, 256), (43, 32)])
private def w647 : WindowState := (5454918384508855633804215681233335, 4097, 10901044673322731887467630459617280, 4096, 2, [], [(1951, 1024), (1531, 1024), (313, 256), (103, 64), (43, 32)])
private def w648 : WindowState := (4851363584297514301857907852398561781885762393447765, 524289, 9698283246909504953786176007958355368433798160056320, 524288, 3, [], [(210943, 131072), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (43, 32), (61, 32)])
private def w649 : WindowState := (55560474168961131982052251397922764681500258578848639927484524899234255447135, 8388609, 111070147078072360097000180907698647985184334341480540809933917313121669611520, 8388608, 4, [], [(4194271, 2097152), (2096893, 1048576), (524287, 262144), (499711, 262144), (2503, 2048), (3061, 2048), (103, 64), (43, 32)])
private def w650 : WindowState := (3415872000378572218808112248634078662567587838022081888539856085, 33554433, 6828621374056845449529101391214086853376212214900219659325276160, 33554432, 4, [], [(566911, 524288), (524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048)])
private def w651 : WindowState := (6025411396812854608233236343330926128735529629910306712235, 524289, 12045293403662024175761143512951016830436138615693828423680, 524288, 3, [], [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32)])
private def w652 : WindowState := (12057792197515873391286636362479365330632164650988885, 524289, 24104470982610031729798651048906203634165556591984640, 524288, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)])
private def w653 : WindowState := (22998457328745273850556348645835897763309341355, 131073, 45975629773349822482678701494038016575175393280, 131072, 3, [], [(131071, 65536), (8191, 4096), (2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)])
private def w654 : WindowState := (9701579757870206004183061738294812942694105230821365, 262145, 19394198748885682391714494062789767779013974787358720, 262144, 3, [], [(210943, 131072), (262111, 131072), (2503, 2048), (3061, 2048), (43, 32), (61, 32)])
private def w655 : WindowState := (282403073519539550699604137958138347076565, 16385, 564514382678870167221534997688044989972480, 16384, 2, [], [(13183, 8192), (2503, 2048), (3061, 2048), (43, 32), (61, 32)])
private def w656 : WindowState := (21421760867749340112235768638256720555, 4097, 42818141890084205644837302615901470720, 4096, 2, [], [(2503, 2048), (3061, 2048), (103, 64), (43, 32), (61, 32)])
private def w657 : WindowState := (212890786215520517680620567441543374036552972659504836334727816333058865, 2097153, 425586867778453305310051458102260307552932886412601602831932509556572160, 2097152, 3, [], [(1048573, 524288), (131071, 65536), (40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)])
private def w658 : WindowState := (203029055884063882705944714809119988819617682945779489205546792005, 524289, 405872039339572891670069502106918832197758943491448007324168355840, 524288, 3, [], [(524287, 262144), (131071, 65536), (40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)])
private def w659 : WindowState := (2954489786287532978418602116955804447332986203317482565, 65537, 5906215510033840716206315877307771475138127330740797440, 65536, 3, [], [(40063, 32768), (31231, 16384), (8191, 4096), (5503, 4096), (6121, 4096), (103, 64)])
private def w660 : WindowState := (2361310702771575243534836715420470649391121605, 8193, 4720143331339874704096585094122658321431265280, 8192, 2, [], [(8191, 4096), (5503, 4096), (6121, 4096), (313, 256), (103, 64), (61, 32)])
private def w661 : WindowState := (3528849262925998358699784670182148848638349355, 16385, 7053710285920745376898241543243357320674017280, 16384, 2, [], [(12241, 8192), (5503, 4096), (313, 256), (103, 64), (61, 32)])
private def w662 : WindowState := (45443173255124304310211166859570737093415935640665325922815, 262145, 90844274237211367684038500995666753002282408985086740398080, 262144, 3, [], [(40063, 32768), (13183, 8192), (12241, 8192), (16381, 8192), (43, 32), (61, 32)])
private def w663 : WindowState := (1134292820186314162948635071252046454170080514206757505, 65537, 2267478889706753386682270891465324306167192716281118720, 65536, 3, [], [(13183, 8192), (12241, 8192), (16381, 8192), (313, 256), (43, 32), (61, 32)])
private def w664 : WindowState := (86042086034006991045182058048399184872189980596735, 16385, 171987173066349619742283896500707244096419350446080, 16384, 2, [], [(12241, 8192), (16381, 8192), (313, 256), (103, 64), (43, 32), (61, 32)])
private def w665 : WindowState := (1280729502051438813056943059337955386774393410760340313888259475477285, 262145, 2560273785658311632429461869792416352048322394253724506630064365895680, 262144, 3, [], [(167863, 131072), (131071, 65536), (40063, 32768), (13183, 8192), (12241, 8192), (8191, 4096)])
private def w666 : WindowState := (58209761578186513481543307137193869509257467648378031490045, 65537, 116364073409452041233174453967346547735312786603776105512960, 65536, 3, [], [(40063, 32768), (20983, 16384), (13183, 8192), (12241, 8192), (8191, 4096)])
private def w667 : WindowState := (69244418545040849944974975352667508343207405787605, 16385, 138412824423559601189248619916086210851373014056960, 16384, 2, [], [(13183, 8192), (12241, 8192), (8191, 4096), (313, 256), (43, 32), (61, 32)])
private def w668 : WindowState := (429095166776590086050306508344624868143035, 8193, 857584180839366770366385373205424840376320, 8192, 2, [], [(8191, 4096), (6121, 4096), (313, 256), (103, 64), (43, 32), (61, 32)])
private def w669 : WindowState := (8558434226028501842683087750002685, 4097, 17099896920960146024296047370567680, 4096, 2, [], [(3061, 2048), (313, 256), (103, 64), (43, 32), (61, 32)])
private def w670 : WindowState := (423536006130515532588173406963323697990723487647690768986245, 131073, 846678399083076010824028921434073601678487083724620703989760, 131072, 3, [], [(131071, 65536), (31231, 16384), (20023, 16384), (16381, 8192), (5503, 4096), (1531, 1024), (103, 64)])
private def w671 : WindowState := (5167359611609052926659285646943384235104577315, 16385, 10328991524994425764724159996351197601134018560, 16384, 2, [], [(16381, 8192), (5503, 4096), (2503, 2048), (1531, 1024), (103, 64), (61, 32)])
private def w672 : WindowState := (646227006988411007105385906848719543016315133620966716786192750960681174053832964335, 4194305, 1291863122019681042379242207553544994055356907423267950466381692039190401970266439680, 4194304, 3, [], [(2096893, 1048576), (1048573, 524288), (131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (5503, 4096), (61, 32)])
private def w673 : WindowState := (280326194883226895338231787479976203059080506151238306812521404745, 524289, 560394731123419152792502976465864242426251120455581960894792335360, 524288, 3, [], [(524287, 262144), (131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)])
private def w674 : WindowState := (534680804374754467187307309698650172632700231268824721598135, 131073, 1068868124243582063279157593662003025867941132460750505246720, 131072, 3, [], [(131071, 65536), (48991, 32768), (20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (61, 32)])
private def w675 : WindowState := (83266761805586915571199968806227748246029832040535, 65537, 166452004852454085085168933442027178855278869217280, 65536, 3, [], [(20023, 16384), (13183, 8192), (8191, 4096), (5503, 4096), (1531, 1024), (61, 32)])
private def w676 : WindowState := (4158555751165505447295608490547258065526136545, 16385, 8312625092511690225987261957752056474993950720, 16384, 2, [], [(13183, 8192), (8191, 4096), (5503, 4096), (2503, 2048), (1531, 1024), (61, 32)])
private def w677 : WindowState := (6998288424615922937679114223540255, 4097, 13983717142418094593349870220738560, 4096, 2, [], [(2503, 2048), (1531, 1024), (103, 64), (43, 32), (61, 32)])
private def w678 : WindowState := (1826231363543609963975069035, 1025, 3645268651728538409914859520, 1024, 2, [], [(313, 256), (383, 256), (103, 64), (43, 32), (61, 32)])
private def w679 : WindowState := (111025490749202279717138080772404195792826819262681952199009758045, 524289, 221948865467087880630379948696604383342599448900634715294353326080, 524288, 3, [], [(524287, 262144), (391711, 262144), (131071, 65536), (5023, 4096), (823, 512), (487, 256), (43, 32)])
private def w680 : WindowState := (4124594248248504249726093245140775225451355071235, 65537, 8245295204919077805218911928594979357357181501440, 65536, 3, [], [(12241, 8192), (5023, 4096), (823, 512), (487, 256), (43, 32)])
private def w681 : WindowState := (352614657041051492086621187129676323022659368454726013077153927024395, 262145, 704902704999145299624646760995129560054256390012152221416668329410560, 262144, 3, [], [(262111, 131072), (131071, 65536), (97927, 65536), (15583, 8192), (823, 512), (157, 128), (43, 32)])
private def w682 : WindowState := (1345287519566334461684634323357952634657299268076219666771535445, 131073, 2689318707266913760623881245403222897289160320825266380084346880, 131072, 3, [], [(131071, 65536), (97927, 65536), (15583, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)])
private def w683 : WindowState := (13737656821574585780067134940904476136890737672717633204035, 131073, 27462203938270093952943808159088543596204970190601935912960, 131072, 3, [], [(131071, 65536), (15583, 8192), (12241, 8192), (8191, 4096), (823, 512), (157, 128), (43, 32)])
private def w684 : WindowState := (549462530157265441147121082591162913024270195, 8193, 1098232134158214811355311959205031189214658560, 8192, 2, [], [(8191, 4096), (6121, 4096), (823, 512), (487, 256), (157, 128), (43, 32)])
private def w685 : WindowState := (10959198071011020980987936911465898245, 4097, 21898324046755179102298510191954493440, 4096, 2, [], [(3061, 2048), (823, 512), (487, 256), (157, 128), (43, 32)])
private def w686 : WindowState := (3587154581201850697207021348160665, 4097, 7168708779847657337631954519982080, 4096, 2, [], [(1877, 1024), (823, 512), (487, 256), (43, 32)])
private def w687 : WindowState := (664383847820618422812589612404899599104432024867148908665232017755, 524289, 1328157130691253995971427915413479496456328977951231050965487452160, 524288, 3, [], [(524287, 262144), (160183, 131072), (131071, 65536), (15583, 8192), (8191, 4096), (4937, 4096), (43, 32)])
private def w688 : WindowState := (2073570475356201879030090317147325803427095150977319269074205, 262145, 4145217381683755591242330099968703957472295020820711614709760, 262144, 3, [], [(262111, 131072), (131071, 65536), (20023, 16384), (15583, 8192), (4937, 4096), (43, 32)])
private def w689 : WindowState := (60356902012704680545340851566709374668896397415805, 65537, 120656432451244082013741620598097362079146930339840, 65536, 3, [], [(20023, 16384), (15583, 8192), (8191, 4096), (4937, 4096), (43, 32)])
private def w690 : WindowState := (3750247167171416355403009490675716931421526555, 16385, 7496296350577213447861333216050638177005731840, 16384, 2, [], [(16381, 8192), (5843, 4096), (2503, 2048), (823, 512), (43, 32)])
private def w691 : WindowState := (40726729486261175838919107182557614394568296156222200641576311795, 262145, 81415698045832329254070917173903170329973183795326557210237992960, 262144, 3, [], [(160183, 131072), (131071, 65536), (24571, 16384), (16381, 8192), (823, 512), (487, 256), (43, 32)])
private def w692 : WindowState := (20312308577850709132011253823739121123893473890122509089175372478110095, 524289, 40605988412774951428367150643063157501107063938914790971503927896309760, 524288, 3, [], [(524287, 262144), (160183, 131072), (131071, 65536), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)])
private def w693 : WindowState := (38742727891118240833763289617593266901322126793383221573633091185, 524289, 77449776483106520516142178808332743646825912359075147574432235520, 524288, 3, [], [(160183, 131072), (131071, 65536), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)])
private def w694 : WindowState := (17423785836977748568683460482747046289767536839730046169505648115704446221915, 524289, 34831573926224548054477159083882482471499363633116676267466139848454134824960, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (823, 512), (43, 32)])
private def w695 : WindowState := (63395585987707142600516469319197347913152107127101312810264155145, 262145, 126732481480922041561748107000759826841362642587661096495465103360, 262144, 3, [], [(262111, 131072), (131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (823, 512), (43, 32)])
private def w696 : WindowState := (241865415750224685726720623396947659247998394295170034108695, 262145, 483505072186401391625519270391129848466924988507436120801280, 262144, 3, [], [(131071, 65536), (20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)])
private def w697 : WindowState := (1845300758750789157988575835973996225312986047982925545, 131073, 3688850953570567257885126269463576114402198703822602240, 131072, 3, [], [(20023, 16384), (24571, 16384), (15583, 8192), (8191, 4096), (823, 512), (43, 32)])
private def w698 : WindowState := (240693360438901836222544858385521914863155, 8193, 481083902562402376989744917935662689157120, 8192, 2, [], [(8191, 4096), (6143, 4096), (2503, 2048), (823, 512), (487, 256), (43, 32)])
private def w699 : WindowState := (6613387530106261848206044650554197900089078364734902155, 131073, 13220534363309394229138684673369704010203289380328570880, 131072, 3, [], [(131071, 65536), (15583, 8192), (15017, 8192), (8191, 4096), (5503, 4096), (823, 512)])
private def w700 : WindowState := (67276490130831245096416995376058677091945893250795, 65537, 134486230095513857311387986993100016379834893598720, 65536, 3, [], [(20023, 16384), (15583, 8192), (8191, 4096), (5503, 4096), (823, 512)])
private def w701 : WindowState := (3359960551906869355062527861761907660787389165, 16385, 6716252002372845451028165550993808249092833280, 16384, 2, [], [(15583, 8192), (8191, 4096), (5503, 4096), (2503, 2048), (823, 512)])
private def w702 : WindowState := (215617053963092431179010964625675907128755, 8193, 430970996045485462719979822317364492369920, 8192, 2, [], [(8191, 4096), (5503, 4096), (2503, 2048), (823, 512), (487, 256)])
private def w703 : WindowState := (4783509811799804099685228787664435, 4097, 9558278373130209783509272693309440, 4096, 2, [], [(2503, 2048), (823, 512), (487, 256), (43, 32)])
private def w704 : WindowState := (2322127086281300398057072115, 513, 4632528911571684229266800640, 512, 2, [547], [(487, 256), (313, 256), (103, 64), (43, 32)])
private def w705 : WindowState := (15233955601428189791165, 257, 30232124566485357035520, 256, 2, [547], [(157, 128), (103, 64), (43, 32), (61, 32)])
private def w706 : WindowState := (1871457805462005021467397741463444194698427607570181787364269211345, 8388609, 3741204448070525526214349362611016648693146484429727565191074283520, 8388608, 4, [], [(3445471, 2097152), (524287, 262144), (249727, 131072), (131071, 65536), (16381, 8192), (191, 128), (127, 64), (13, 8)])
private def w707 : WindowState := (543164579084254379580439870619559472332934338315481914479695, 2097153, 1085832201820396603488389794667034487203247184835554479964160, 2097152, 3, [], [(524287, 262144), (249727, 131072), (131071, 65536), (107671, 65536), (16381, 8192), (191, 128), (127, 64), (13, 8)])
private def w708 : WindowState := (885157520506347400371212410066151825586230980448075107834916064355, 2097153, 1769504346892820325180224149621908930130102649833113938449253007360, 2097152, 3, [], [(1048573, 524288), (388111, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)])
private def w709 : WindowState := (9469179896000345176147297448170598021291891916993380245727311446016040501343235, 16777217, 18929703543248537902891356598562837355233922439527614704579473505949596747038720, 16777216, 4, [], [(3445471, 2097152), (4194271, 2097152), (776221, 524288), (524287, 262144), (16381, 8192), (1951, 1024), (13, 8)])
private def w710 : WindowState := (10981227310841998438540745403717084100252442717543943570762776641376361658847395, 8388609, 21952415257814875284028441737542607791549521147655135389033364414251659669012480, 8388608, 4, [], [(3995647, 2097152), (4194271, 2097152), (776221, 524288), (524287, 262144), (107671, 65536), (16381, 8192), (13, 8)])
private def w711 : WindowState := (844154408425877264025692450660232359202679241643714941959135, 524289, 1687534067116694029396326963687740617381417668026399604080640, 524288, 3, [], [(524287, 262144), (388111, 262144), (131071, 65536), (107671, 65536), (16381, 8192), (1951, 1024), (13, 8)])
private def w712 : WindowState := (293962202207985696743500465390321108855, 65537, 587642035012633687507456422645501788160, 65536, 3, [], [(16381, 8192), (1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])
private def w713 : WindowState := (2172658366925366553334037360991127888916102223084911502531565, 2097153, 4343328807281586413953559178668137948812988739342217919856640, 2097152, 3, [], [(1048447, 524288), (524287, 262144), (131071, 65536), (107671, 65536), (15607, 8192), (191, 128), (127, 64), (13, 8)])
private def w714 : WindowState := (3952536341678603367031195097940026919916026783085, 262145, 7901433607030277268267377850213823986810602127360, 262144, 3, [], [(131071, 65536), (107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)])
private def w715 : WindowState := (7904137856991404712986958048051501827300544713485, 262145, 15800938153121338160248557610132185614249424322560, 262144, 3, [], [(262111, 131072), (107671, 65536), (15607, 8192), (191, 128), (127, 64), (13, 8)])
private def w716 : WindowState := (30155689219420034691359607372645565532543635, 262145, 60283154350511758943690321733198730368122880, 262144, 3, [], [(107671, 65536), (15607, 8192), (8191, 4096), (191, 128), (127, 64), (13, 8)])
private def w717 : WindowState := (2149942549588347786716209604868434610084026109330812669399184413484970781877985, 8388609, 4297919241082007814319581830031967114406190363293574297079135783404001044725760, 8388608, 4, [], [(4194271, 2097152), (524287, 262144), (388111, 262144), (499423, 262144), (524221, 262144), (313, 256), (43, 32), (13, 8)])
private def w718 : WindowState := (512590280787375872163770439456209341285774359675570002367320665137033535, 2097153, 1024711616481241038807111658478984461285817983023889317879034975176622080, 2097152, 3, [], [(524287, 262144), (388111, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (313, 256), (43, 32), (13, 8)])
private def w719 : WindowState := (1320731133071146842433660575083440926141682043733802964531591903185, 524289, 2640247187619143543119284274845880728464510200725278573914321059840, 524288, 3, [], [(524287, 262144), (499423, 262144), (524221, 262144), (131071, 65536), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])
private def w720 : WindowState := (1026364986769483728550287911161899514611410286822132745923436976545, 524289, 2051786891461445663018020076085619556300494135291634598815905873920, 524288, 3, [], [(524287, 262144), (388111, 262144), (524221, 262144), (131071, 65536), (15607, 8192), (313, 256), (43, 32), (13, 8)])
private def w721 : WindowState := (794472962159676695238962916173115435929756109726569228957936022745, 524289, 1588216802024730637078905926333070483105873296441030843376882155520, 524288, 3, [], [(524287, 262144), (388111, 262144), (405781, 262144), (262111, 131072), (131071, 65536), (313, 256), (43, 32)])
private def w722 : WindowState := (50518799125109897964198975189261562777994435800310632450881682335199515477160898588102497810173898955776387435, 268435457, 100991419531534828255783740565986101085631315129551633351960579182116950451886041648137815446482374906515292160, 268435456, 4, [], [(164102143, 134217728), (90166183, 67108864), (67108351, 33554432), (63926143, 33554432), (776221, 524288), (1048573, 524288), (13, 8)])
private def w723 : WindowState := (3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115, 67108865, 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960, 67108864, 4, [], [(67108351, 33554432), (63926143, 33554432), (776221, 524288), (1048573, 524288), (262111, 131072), (313, 256), (43, 32), (13, 8)])
private def w724 : WindowState := (53409262231134847464354049420976306249049011014718156020965508276869583035913308939805, 67108865, 106769700095782523631182113509858608160086299458819826122031107925233576133915406499840, 67108864, 4, [], [(67108351, 33554432), (776221, 524288), (1048573, 524288), (499423, 262144), (262111, 131072), (313, 256), (43, 32), (13, 8)])
private def w725 : WindowState := (795866109586493154396746381400078005925805135857356352281186409674551279555555, 16777217, 1591004650148203961724199597538300570398246397986644436180329803438379415633920, 16777216, 4, [], [(776221, 524288), (1048573, 524288), (499423, 262144), (262111, 131072), (131071, 65536), (313, 256), (43, 32), (13, 8)])
private def w726 : WindowState := (1307566698891007748845477830635888760045019968665411481364450704388958032874785, 2097153, 2613937064100500938863912613757638835461035443015264230963704544965901324124160, 2097152, 3, [], [(1722751, 1048576), (776221, 524288), (524287, 262144), (499423, 262144), (262111, 131072), (131071, 65536), (13, 8)])
private def w727 : WindowState := (9621933975292515228203634946421584233508648532485, 262145, 19234903833920796821272930223969516985204143554560, 262144, 3, [], [(262111, 131072), (131071, 65536), (15607, 8192), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])
private def w728 : WindowState := (3031055400802242924711144958331071324476104054109019571700295, 524289, 6059305953274671274412869026725485605793986145010647522344960, 524288, 3, [], [(524287, 262144), (388111, 262144), (405781, 262144), (131071, 65536), (8191, 4096), (313, 256), (43, 32)])
private def w729 : WindowState := (36709386387036466337557885576803660409172635, 262145, 73384293103409217514928466548534660699258880, 262144, 3, [], [(131071, 65536), (15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])
private def w730 : WindowState := (73410090525688483556268243520088991718295035, 262145, 146750670119634985513862077514415870553620480, 262144, 3, [], [(262111, 131072), (15607, 8192), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])
private def w731 : WindowState := (280072528530616737017020436075132259685, 262145, 559877724482797374839236957920338903040, 262144, 3, [], [(15607, 8192), (8191, 4096), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])
private def w732 : WindowState := (17945314828642066830077557254765955, 32769, 35871202234930636522247370445946880, 32768, 3, [], [(8191, 4096), (1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])
private def w733 : WindowState := (2190857627718479652066604475005, 4097, 4378808866568681216094649712640, 4096, 2, [], [(1951, 1024), (313, 256), (191, 128), (127, 64), (43, 32), (13, 8)])
private def w734 : WindowState := (12859765619925743314665298471674461059265035, 131073, 25707629123334589154869476003086285836124160, 131072, 3, [], [(101503, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64)])
private def w735 : WindowState := (685982251623808098251630893755898890415753482403213282026749822466676950051805843365571135, 536870913, 1371337460069682906108022198716734844304436833983489418959157058673313643755152923783331840, 536870912, 4, [], [(99356671, 67108864), (82018303, 67108864), (16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (61, 32), (13, 8)])
private def w736 : WindowState := (752920455273718995890586167260692454917560376342997861914000369888633602562885543996693055, 536870913, 1505152679098620509222904028471548356959282939686540886769534465519986084484362923807866880, 536870912, 4, [], [(109051903, 67108864), (82018303, 67108864), (16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (191, 128), (127, 64), (61, 32)])
private def w737 : WindowState := (6904239491113868924328502247784639346619750196775546978891330029230517899012597185, 268435457, 13802167810830891216928262238058203522602254974718652200419485252820400866034974720, 268435456, 4, [], [(82018303, 67108864), (16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w738 : WindowState := (84179253149310696227505490424309795176081004709101905935451139841682872895, 67108865, 168281555917455830553729350927058958968503603472691317787057450649313607680, 67108864, 4, [], [(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w739 : WindowState := (84179253149310696227505490424309795176081004709101905935451139841682872895, 33554433, 168281555917455830553729350927058958968503603472691317787057450649313607680, 33554432, 4, [], [(16777183, 8388608), (4194271, 2097152), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w740 : WindowState := (5384336916273908097128770078885007296532640232641595274219530525696552381090127785, 67108865, 10763751889974267879437185266392244056615020544463661548091318258736395029294612480, 67108864, 4, [], [(31981567, 16777216), (33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)])
private def w741 : WindowState := (168357507819235627107601390478615613066509224912012449990944174989816864855, 67108865, 336561105758612832223772932784041234520303086592366626554749231142650511360, 67108864, 4, [], [(33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w742 : WindowState := (168357507819235627107601390478615613066509224912012449990944174989816864855, 33554433, 336561105758612832223772932784041234520303086592366626554749231142650511360, 33554432, 4, [], [(33554167, 16777216), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w743 : WindowState := (5017484350579635224072211075262741973791488398803416874897957532065, 16777217, 10030381494144418428845350383417083520601765080045096828350779883520, 16777216, 4, [], [(4194271, 2097152), (524287, 262144), (524221, 262144), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w744 : WindowState := (9564653599937929679276789645031532252583274237739347326581247508865, 8388609, 19120560601513285249655407110642772391478470568163420689125836062720, 8388608, 4, [], [(7995391, 4194304), (524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)])
private def w745 : WindowState := (1196270901565405579198914680349157690047087658094438073958015, 8388609, 2391447548977371622261348425523448055014497171391148887900160, 8388608, 4, [], [(524287, 262144), (524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w746 : WindowState := (43791390712390199186952311741756768953425204902005524786667514629712437495, 8388609, 87542742328570901097702437571671518033600219991484234204413145934630748160, 8388608, 4, [], [(7995391, 4194304), (4194271, 2097152), (572311, 524288), (524221, 262144), (2503, 2048), (191, 128), (127, 64)])
private def w747 : WindowState := (2281710020590641345673104006677941070534054168984617345, 524289, 4561324212984793896219918108984848127392763464720056320, 524288, 3, [], [(524221, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w748 : WindowState := (78748467687885210670847056922808033721246580589063704840048777636697157685382054898808376295, 1073741825, 157424953124116458645310920280058669704836735408852158604246579930367844909031987702210232320, 1073741824, 4, [], [(1073733343, 536870912), (397425151, 268435456), (262111, 131072), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w749 : WindowState := (5499761578375008786291653902075729176470124056932665049163464984945, 16777217, 10994495579433168751002230351991282561243784490474903166649871892480, 16777216, 4, [], [(4194271, 2097152), (776221, 524288), (262111, 131072), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w750 : WindowState := (1689281348517999857522941791984263100535923394100558395, 524289, 3377013293890669084185144570648174583322829285721374720, 524288, 3, [], [(388111, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w751 : WindowState := (1140339147977952785918665703647808726569748676062251883033365, 8388609, 2279635417045794201890540542776101106911584043611702280847360, 8388608, 4, [], [(524287, 262144), (499711, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)])
private def w752 : WindowState := (3508154546539443561080888780033065397810065433334057371263817529935873638530936442033345, 67108865, 7013102305359078536087558265233187794172657735151388839909033086211356593023913526558720, 67108864, 4, [], [(67108351, 33554432), (5591041, 4194304), (1048573, 524288), (262111, 131072), (2503, 2048), (191, 128), (61, 32), (13, 8)])
private def w753 : WindowState := (1195415424850619075144144487861379808278902341830192431470210707407546575558670224832445, 33554433, 2389738111334425964105501603904182062678824203679115327082345689087706498364830405099520, 33554432, 4, [], [(15990781, 8388608), (2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (13, 8)])
private def w754 : WindowState := (74756537835807961796496649404515002005149238291124894492033297648660598601073345, 8388609, 149444730803936040407873836558098413365826899752564654254078736680151508435599360, 8388608, 4, [], [(7995391, 4194304), (2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (13, 8)])
private def w755 : WindowState := (9349953971707945464642898565500424182525812470099948144128698352420863295, 4194305, 18691357572453738404305109312726432095615436960759979529969104289089454080, 4194304, 3, [], [(2795521, 2097152), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (61, 32), (13, 8)])
private def w756 : WindowState := (3344619472258639968951368480329936417049205665097829043004398232895, 2097153, 6686177956193418761971864042825072417822301867329242814032264560640, 2097152, 3, [], [(1397761, 1048576), (1048573, 524288), (262111, 131072), (131071, 65536), (2503, 2048), (191, 128), (61, 32), (13, 8)])
private def w757 : WindowState := (2392840744775852215758894746905899089364494835023891096549695, 1048577, 4783488144758133904035067517091659680133171360595897451806720, 1048576, 3, [], [(1048573, 524288), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w758 : WindowState := (24655221906035275757969918045350761419159216906248912311614880203558127871823009935636165, 67108865, 49287905584151148904746844115286057769080224912313311376843848872480069389477138325831680, 67108864, 4, [], [(33554167, 16777216), (16777183, 8388608), (7995391, 4194304), (572311, 524288), (262111, 131072), (2503, 2048), (191, 128), (127, 64)])
private def w759 : WindowState := (43796904096606050427452671041698884867802778603790711501117946901532072765, 8388609, 87553764035011465742971900434503925525445693120272110255890366020074864640, 8388608, 4, [], [(7995391, 4194304), (4194271, 2097152), (572311, 524288), (524287, 262144), (262111, 131072), (2503, 2048), (191, 128), (127, 64)])
private def w760 : WindowState := (2281997290389750847827375630409994429919991106984340715, 1048577, 4561898487620457787466661882796693109053983181535969280, 1048576, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w761 : WindowState := (2281997290389750847827375630409994429919991106984340715, 524289, 4561898487620457787466661882796693109053983181535969280, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w762 : WindowState := (4352572713780335670782177758384233120256636359445, 262145, 8701130843392291617329906240075479715450254786560, 262144, 3, [], [(262111, 131072), (131071, 65536), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w763 : WindowState := (279326841127552857837731998705965980279443449923296018357826580552570377427939042260504780812945, 134217729, 558398352131454727807231887071285760471095692777200970176155344078357262617548776030798516060160, 134217728, 4, [], [(127926013, 67108864), (6209773, 4194304), (1048573, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)])
private def w764 : WindowState := (179087215761445578255073328226539239351197614101943594477268535721617656017381429949293315704795, 536870913, 358010731095058600258824591472899211673940765036977337861889783901523780659451730023589619957760, 536870912, 4, [], [(82018303, 67108864), (63963007, 33554432), (6209773, 4194304), (1048573, 524288), (131071, 65536), (8191, 4096), (5503, 4096), (13, 8)])
private def w765 : WindowState := (34136967048075820180284802326922303211430616388088152554045158484822939735202395, 33554433, 68242728204849226882126986775912226071293654169124239065715478080103017800007680, 33554432, 4, [], [(6209773, 4194304), (1048573, 524288), (499711, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)])
private def w766 : WindowState := (1310660244759497044727210436366675225400635896784844403876655503665, 8388609, 2620121976399356132800081114216888598794110054359070910730647633920, 8388608, 4, [], [(776221, 524288), (524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)])
private def w767 : WindowState := (12948108073220328279265617231747117516845006727804135822795190641419744006193586748462005, 134217729, 25884380334406400206542585465376141877320144717420220629274159413455972844053254079774720, 134217728, 4, [], [(63963007, 33554432), (33554167, 16777216), (851863, 524288), (524287, 262144), (388111, 262144), (5503, 4096), (2503, 2048)])
private def w768 : WindowState := (202431197038943592493480133473823666808613402553199786601577231061381213772416715, 33554433, 404677346231221649340546733908701446269070784122913991619564849318155469549731840, 33554432, 4, [], [(33554167, 16777216), (851863, 524288), (524287, 262144), (499711, 262144), (388111, 262144), (5503, 4096), (2503, 2048)])
private def w769 : WindowState := (15934297799386911209125112617807811024770941940372194466336204019457662840334621090444655, 268435457, 31854030233546091303889612624508013772970928150233148533365534069830364746202664266629120, 268435456, 4, [], [(67108351, 33554432), (63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (5503, 4096), (2503, 2048), (13, 8)])
private def w770 : WindowState := (2491299874277097497574735331060212069452361522902471026328822138829488084476766059905738590767795, 1073741825, 4980322504357700720301643942064081640916952433134514913448071176164170849215592611614857478799360, 1073741824, 4, [], [(82018303, 67108864), (127926013, 67108864), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (13, 8)])
private def w771 : WindowState := (19474537006614108246887482775377452508055273503305938459356363578918762085368564248975215, 134217729, 38931272449071232066228874621733165553934576849510177917746043241558131008565565183754240, 134217728, 4, [], [(82018303, 67108864), (63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (13, 8)])
private def w772 : WindowState := (237441355091364280566588689056117785173576116337178281527677591414184247208437905, 67108865, 474665660595362128753953198321842470114165940928383229159993886749452061439426560, 67108864, 4, [], [(63963007, 33554432), (2096893, 1048576), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)])
private def w773 : WindowState := (249117396863266781831021681294749182519998503828505036768146375911590004521435665, 67108865, 498007070485898525971286600913265582709476829955106997678494639742870828498288640, 67108864, 4, [], [(67108351, 33554432), (2096893, 1048576), (524287, 262144), (499711, 262144), (388111, 262144), (5503, 4096), (2503, 2048), (13, 8)])
private def w774 : WindowState := (179065696049240569979197314597200562936529058932797674362117625069234918883525999702497326338505, 536870913, 357967711382460369343664944277254855337934992877459116787773318956968992922617619204531573227520, 536870912, 4, [], [(82018303, 67108864), (63963007, 33554432), (6209773, 4194304), (1048447, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (13, 8)])
private def w775 : WindowState := (34132865037201939627054158504228802415391961704375240713647008151017770528664905, 33554433, 68234527940724986721120564720498144718442083368756015502931849885776157721231360, 33554432, 4, [], [(6209773, 4194304), (1048447, 524288), (524287, 262144), (499711, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)])
private def w776 : WindowState := (1770317733786331982841368116009914109571398485838929584114920664155, 2097153, 3539015443921909117136565884551672611222674825336899982496922337280, 2097152, 3, [], [(1048447, 524288), (524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (13, 8)])
private def w777 : WindowState := (1688514282349352883685458698446286850524059381007270357123365, 524289, 3375480180153816991530877911495536842287528637888478954127360, 524288, 3, [], [(524287, 262144), (499711, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)])
private def w778 : WindowState := (3220591550714308925617951042933139388396163515416690395, 524289, 6438217506702074034749751875868867573332841182496030720, 524288, 3, [], [(499711, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (13, 8)])
private def w779 : WindowState := (74927179069916640601743198933130640601829559403598735594150694211597115316657995, 33554433, 149785865751624923699229565424766035092411407990376076907086538142557528580423680, 33554432, 4, [], [(31981567, 16777216), (851863, 524288), (776221, 524288), (1048573, 524288), (131071, 65536), (5503, 4096), (2503, 2048)])
private def w780 : WindowState := (371878415041211712320193467564285368009318520693856941083329426710013788439908424660638540450863264449572718261355, 2147483649, 743416904242732149994493872377240607638793592760869075560533976790109217487102521092808278732580024430590458593280, 2147483648, 5, [], [(2147483647, 1073741824), (1073733343, 536870912), (397425151, 268435456), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w781 : WindowState := (173169381550690668574946064566835496842932895541558897413727046979470567507380150336780907021669750786965, 1073741825, 346180472636004979719637833711337581108693775143879035283128720144792095519184377553317825651066389135360, 1073741824, 4, [], [(1073733343, 536870912), (397425151, 268435456), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w782 : WindowState := (161277828130825465643517847398015930704810845705067107535773942133666764139390379662244415391755, 1073741825, 322408235313222218159630733896010573281306028942581702373889135871701210313893705021530769981440, 1073741824, 4, [], [(397425151, 268435456), (33554167, 16777216), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w783 : WindowState := (178866767383588041683025527117560028241569892793331885048683976453954784201748033978873947883435, 536870913, 357570036020543815157886507624782012828165945524001931451647655959049944875111656185054741135360, 536870912, 4, [], [(440768287, 268435456), (33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (61, 32), (13, 8)])
private def w784 : WindowState := (405806798399695306761090838455807570932547360861585500248759903304828244600428873366005, 536870913, 811242654599833223840927747562415408678779416916676935368924853230480013287869875486720, 536870912, 4, [], [(33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w785 : WindowState := (405806798399695306761090838455807570932547360861585500248759903304828244600428873366005, 268435457, 811242654599833223840927747562415408678779416916676935368924853230480013287869875486720, 268435456, 4, [], [(33554167, 16777216), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w786 : WindowState := (153719139145384815983790154953196190354040536433023830964170835389893200835446481694017531152755, 1073741825, 307297767044315259707320568073247027854038040622468863183444060461938783084596014179759360573440, 1073741824, 4, [], [(397425151, 268435456), (31981567, 16777216), (4194271, 2097152), (1048447, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (13, 8)])
private def w787 : WindowState := (12094080547423373876666073649088280776946343530494602957920543916492644403910515, 67108865, 24177105347980412562782893247790122785305820037518943559230103790100830790615040, 67108864, 4, [], [(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w788 : WindowState := (12094080547423373876666073649088280776946343530494602957920543916492644403910515, 16777217, 24177105347980412562782893247790122785305820037518943559230103790100830790615040, 16777216, 4, [], [(4194271, 2097152), (1048447, 524288), (776221, 524288), (1048573, 524288), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w789 : WindowState := (2883476186308269989389353632392442161449830859878773440705320165648009965, 4194305, 5764315082088241430880709035510840209053161081951514722752864809459384320, 4194304, 3, [], [(1048447, 524288), (776221, 524288), (1048573, 524288), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w790 : WindowState := (7789458196488509307092451642365106356629130339508697750255276420125392845, 2097153, 15571779348872282577619770493890237289489758282782038531569764451106160640, 2097152, 3, [], [(2096893, 1048576), (1048573, 524288), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w791 : WindowState := (3714761886509473448140869201416145867542659706293405409935211963665, 1048577, 7426116603353475463051432496773912887103381612414379807262438850560, 1048576, 3, [], [(1048447, 524288), (1048573, 524288), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w792 : WindowState := (163981405429938134683872258542101641871722472233323520702580745177418373355503504276045, 16777217, 327812904202338716505819448089146671094454490113611779944183321416715476084441701416960, 16777216, 4, [], [(6209773, 4194304), (4194271, 2097152), (572311, 524288), (1048573, 524288), (8191, 4096), (2503, 2048), (61, 32)])
private def w793 : WindowState := (5766256646639296627760403811931344046860848201568971236528978829424515565, 2097153, 11527233852584882828455763248286213247059644005838061513114139490170961920, 2097152, 3, [], [(2096893, 1048576), (776221, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w794 : WindowState := (2749905048392691771950406535732316358946712207808873050045461942705, 1048577, 5497289730708792541948121005776263963299834901448552722795782471680, 1048576, 3, [], [(1048447, 524288), (776221, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w795 : WindowState := (50338411291721896216929335775125189488876716769329153056125848925829389476011065, 16777217, 100630802429759232039238560587472684834785604784142960731698011700225107904430080, 16777216, 4, [], [(7995391, 4194304), (4194271, 2097152), (572311, 524288), (776221, 524288), (524287, 262144), (8191, 4096), (2503, 2048)])
private def w796 : WindowState := (6295928653360654434152042817558914815907904537667908055544231536122422215, 4194305, 12586099897260726183186335402625998179299477096825641661059021458888458240, 4194304, 3, [], [(4194271, 2097152), (572311, 524288), (776221, 524288), (524287, 262144), (8191, 4096), (2503, 2048), (61, 32)])
private def w797 : WindowState := (598333918312186160598780508152469076503933981218842673556692798047983147801894699674655, 67108865, 1196120886875688167088920877561295495756294014127277859713567195376340178355169756446720, 67108864, 4, [], [(33554167, 16777216), (2096893, 1048576), (572311, 524288), (524287, 262144), (388111, 262144), (2503, 2048), (61, 32)])
private def w798 : WindowState := (33992286651654483305829558731183611817809557111927730303418496862483069434006265, 8388609, 67953490504174635597233316566467995440359162091840299354780668554762754918973440, 8388608, 4, [], [(7995391, 4194304), (2096893, 1048576), (572311, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (2503, 2048)])
private def w799 : WindowState := (26403815547181419058205655452023249107336015741942349859824649690140800075967435, 4194305, 52783485060332855381237387920849690156360712652850601393016035722114745059246080, 4194304, 3, [], [(4194271, 2097152), (3104887, 2097152), (572311, 524288), (1048447, 524288), (524287, 262144), (2503, 2048), (61, 32)])
private def w800 : WindowState := (2027516529636108557610151123032612758100015086377853657843021987155, 1048577, 4053176643230171880296375301212572152507987550105284449408416481280, 1048576, 3, [], [(572311, 524288), (1048447, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (2503, 2048), (61, 32)])
private def w801 : WindowState := (3542683138426674583592052438329182486620063368304739307549605, 1048577, 7082110183309404451237044306623960623764638082209152436797440, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w802 : WindowState := (1933828347676237861914003400298358198459259348710858687032365, 1048577, 3865882373975792676695816388807620552004474757074537267855360, 1048576, 3, [], [(572311, 524288), (524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (2503, 2048), (61, 32)])
private def w803 : WindowState := (3378981616072795843368384323031285784231404513823530715, 524289, 6754851154572667839737444591075533191693472716061409280, 524288, 3, [], [(524287, 262144), (388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w804 : WindowState := (6444908258401974192319062503993587070118855729445, 524289, 12883856114526115111803902799750391372096009666560, 524288, 3, [], [(388111, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (61, 32), (13, 8)])
private def w805 : WindowState := (4350596304534921410847563450781572412335799245595384715, 524289, 8697180659587482457462994989836791550602734875212513280, 524288, 3, [], [(524287, 262144), (499711, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (13, 8)])
private def w806 : WindowState := (8706224807008293615404830893819772653265185768565, 524289, 17404386245652460732307799272054286370154678845440, 524288, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w807 : WindowState := (33207747814393234741340019976838760063298795, 262145, 66384360072267849863662004395107114528276480, 262144, 3, [], [(262111, 131072), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w808 : WindowState := (126693453591773083698662093452158665845, 262145, 253267153248488622663830745616786391040, 262144, 3, [], [(8191, 4096), (5503, 4096), (2503, 2048), (191, 128), (127, 64), (61, 32), (13, 8)])
private def w809 : WindowState := (2575275114529496478480398011036754357588696297412785150224205215, 1048577, 5148189627737406115278129744108207412172617129455125537300152320, 1048576, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (127, 64), (43, 32)])
private def w810 : WindowState := (4911956837628048146302307726563417284023247376747440142945, 262145, 9819392447924434881740817535606779884667619952116252016640, 262144, 3, [], [(262111, 131072), (131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (127, 64), (43, 32)])
private def w811 : WindowState := (18739987400864702917093550925231742597690472268418495, 262145, 37462582590359979252154870954427038383086695580958720, 262144, 3, [], [(131071, 65536), (31231, 16384), (20023, 16384), (9931, 8192), (8191, 4096), (127, 64), (43, 32)])
private def w812 : WindowState := (142975848211005507832346979310692240065998369345, 131073, 285816822741393884675253837237755114617055477760, 131072, 3, [], [(31231, 16384), (20023, 16384), (9931, 8192), (8191, 4096), (127, 64), (43, 32)])
private def w813 : WindowState := (228637595424295565002982600413117883065, 16385, 457022050520346838716781788783779512320, 16384, 2, [], [(9931, 8192), (8191, 4096), (2503, 2048), (127, 64), (43, 32), (61, 32)])
private def w814 : WindowState := (23022615590000560366829382782511115, 8193, 46015107784972496850259946514677760, 8192, 2, [], [(8191, 4096), (2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)])
private def w815 : WindowState := (2810720985227757339376069195765, 4097, 5617078587032775494416497377280, 4096, 2, [], [(2503, 2048), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)])
private def w816 : WindowState := (167085533482398301753609097277497305615, 8193, 333980886592056482442479681320538603520, 8192, 2, [], [(8191, 4096), (5503, 4096), (3301, 2048), (313, 256), (191, 128), (61, 32)])
private def w817 : WindowState := (1122940865053039288604102755, 2049, 2243242247217562098409144320, 2048, 2, [], [(313, 256), (191, 128), (127, 64), (43, 32), (61, 32), (13, 8)])
private def w818 : WindowState := (9346726737536818491952959018042456125956523847479858779162945465, 524289, 18684879142517912239955693039707101413275549307703860856902123520, 524288, 3, [], [(524287, 262144), (262111, 131072), (20023, 16384), (8221, 8192), (1663, 1024), (1951, 1024), (127, 64)])
private def w819 : WindowState := (9336546827300797914184570296549743428800243857298083121381639288709735, 1048577, 18664549994010852751438621245679900086937905510057079056289814009610240, 1048576, 3, [], [(1048447, 524288), (524287, 262144), (249727, 131072), (20023, 16384), (8221, 8192), (1663, 1024), (127, 64)])
private def w820 : WindowState := (8905120456542674941303251663221644421511286557449335179920052505, 524289, 17802075061434475292469079292134564696520862751473682105635962880, 524288, 3, [], [(524287, 262144), (249727, 131072), (20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (127, 64)])
private def w821 : WindowState := (20701828247153649935531611371801833139308832124045878319895005279486351707715, 4194305, 41384723978036146891542261684642064676618681438203197818612383283251343523840, 4194304, 3, [], [(2104567, 2097152), (1048573, 524288), (20023, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)])
private def w822 : WindowState := (9835439141161541235358808188476366406347367132041245138991735892875655, 2097153, 19661874103121888835158496317367306331972901229905080333387821754613760, 2097152, 3, [], [(1048447, 524288), (524287, 262144), (263071, 262144), (20023, 16384), (1663, 1024), (1951, 1024), (127, 64)])
private def w823 : WindowState := (9380959782575124193553711526168100444130573249807806344995727865, 524289, 18753313567408101150613570074402646895194517257799223550798725120, 524288, 3, [], [(524287, 262144), (263071, 262144), (20023, 16384), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)])
private def w824 : WindowState := (35659421914901772500783862630879498097968127424945381075815, 524289, 71285859260613448601955244474526543665591614682669472808960, 524288, 3, [], [(524287, 262144), (20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)])
private def w825 : WindowState := (68015079364740633471331279682463036653527795701486745, 131073, 135966986199595353320990075062802398043807248463953920, 131072, 3, [], [(20023, 16384), (8221, 8192), (8191, 4096), (1663, 1024), (1951, 1024), (127, 64)])
private def w826 : WindowState := (413191533086546830901981755663282788918323515, 8193, 825857585587123676600181916599146932485488640, 8192, 2, [], [(8191, 4096), (4111, 4096), (2503, 2048), (1663, 1024), (1951, 1024), (127, 64)])
private def w827 : WindowState := (1510972787008539775765729885, 1025, 3014356769698599069737287680, 1024, 2, [], [(313, 256), (257, 256), (127, 64), (61, 32), (13, 8)])
private def w828 : WindowState := (2792021089672116846796245808805455465, 32769, 5581334872741238726383426795324047360, 32768, 3, [], [(1663, 1024), (1531, 1024), (487, 256), (313, 256), (127, 64), (43, 32)])
private def w829 : WindowState := (27742642587991611599157036139391634653344937816755, 131073, 55459505615552140138656061047436255588361321840640, 131072, 3, [], [(107671, 65536), (8191, 4096), (6121, 4096), (487, 256), (127, 64), (13, 8)])
private def w830 : WindowState := (266167790323194316976164698167045775824457796289623939062160519147597878227288391801865, 1073741825, 532092282278128677541216935859901705346308433987221087884804990063808279475435979407360, 1073741824, 4, [], [(67108351, 33554432), (1554733, 1048576), (1048573, 524288), (524221, 262144), (487, 256), (313, 256), (43, 32), (13, 8)])
private def w831 : WindowState := (432525961665327245263945853423472642648729613823618311066600934725895537195483549518345, 134217729, 864656555507955102859205145323314722746610050825935515489775651697710806067185419550720, 134217728, 4, [], [(109051903, 67108864), (1554733, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (43, 32)])
private def w832 : WindowState := (3966239467323438136278519169202142604047263749479165999208660620309354319066615, 67108865, 7928853360579152316856431459677354397650957573614996355219764449942211060039680, 67108864, 4, [], [(1554733, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (487, 256), (313, 256), (43, 32), (13, 8)])
private def w833 : WindowState := (60570072272232907240766598018253510473799182384546697975523133171736758906166601301835, 268435457, 121084778103491508617525800794561905370365469839354823639617371599937744449418108600320, 268435456, 4, [], [(13782007, 8388608), (1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (13, 8)])
private def w834 : WindowState := (4394865876372933727342222219031924049508840213515106905367493513226104072227405, 8388609, 8785713816411331978440717839850470654955756072653188391678293293686794003415040, 8388608, 4, [], [(1722751, 1048576), (1048573, 524288), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (127, 64), (13, 8)])
private def w835 : WindowState := (14588831291538746782387176465279942338409739062418383692293082643725509860841763436452741269184957995, 536870913, 29164327193099027919742689307998745820484034270423905823523805732409104938155878539476338873382993920, 536870912, 4, [], [(33554167, 16777216), (12535807, 8388608), (3241471, 2097152), (1048573, 524288), (524221, 262144), (313, 256), (127, 64), (43, 32)])
private def w836 : WindowState := (738571393852184594939915671043280291994527563354198497505031441429546472350320527524840698363648420185, 536870913, 1476467672929166898848928895195908074619330088782515701043952301833187022893416038926653028745179299840, 536870912, 4, [], [(164102143, 134217728), (33554167, 16777216), (16777183, 8388608), (783487, 524288), (524221, 262144), (487, 256), (127, 64), (43, 32), (13, 8)])
private def w837 : WindowState := (4500680980456084567645869627938254846522799908555724939588579543592837007316354957807228016295, 268435457, 8997247914866772848799153380932720017474787463974362827605423009178886918707265877809939087360, 268435456, 4, [], [(33554167, 16777216), (16777183, 8388608), (783487, 524288), (524221, 262144), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w838 : WindowState := (7994894307651825838094871776553529175644166439266535205078109840464584788438095, 8388609, 15982479100431654170216740424176272911601579341363058749192472556581741165281280, 8388608, 4, [], [(4194271, 2097152), (783487, 524288), (524287, 262144), (524221, 262144), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w839 : WindowState := (8269184447743085908176430441028828528717434015994016919915113635692441841730895, 8388609, 16530807904726809761745169682316612286121483223357216948396919417696291997614080, 8388608, 4, [], [(4194271, 2097152), (810367, 524288), (524287, 262144), (524221, 262144), (6121, 4096), (313, 256), (127, 64), (43, 32)])
private def w840 : WindowState := (1700614858136425319369131704290996608806130293538194248744560833719520145, 8388609, 3399674604131135993424629020930941877118302906769379452393627613753507840, 8388608, 4, [], [(699007, 524288), (524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (13, 8)])
private def w841 : WindowState := (2432901041243400022273212863806795366578775739782569056882922250735, 1048577, 4863570379925746190922892185684486983150840772593989557191945748480, 1048576, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w842 : WindowState := (2432901041243400022273212863806795366578775739782569056882922250735, 524289, 4863570379925746190922892185684486983150840772593989557191945748480, 524288, 3, [], [(524287, 262144), (524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w843 : WindowState := (4640399325643016176775721816117499321132844681982519224933905, 524289, 9276524314738743192525658007973646131803208871067027201064960, 524288, 3, [], [(524221, 262144), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w844 : WindowState := (1475865258016542471368063475481919980579978170811614639764846231245, 2097153, 2950380352940980528636736150304932521980826009612472256226362654720, 2097152, 3, [], [(524287, 262144), (318007, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (43, 32), (13, 8)])
private def w845 : WindowState := (3089742185857094655231169738954632629476634481440350115250217842588230968466095, 16777217, 6176659761697576408486252751898259203958086218761246571841441176065565723197440, 16777216, 4, [], [(810367, 524288), (783487, 524288), (1048573, 524288), (262111, 131072), (131071, 65536), (313, 256), (127, 64), (43, 32)])
private def w846 : WindowState := (4640983557017746374664908242529000872873798912639075994443035, 524289, 9277692237116615080868205046114979880948988734913814294691840, 524288, 3, [], [(524287, 262144), (262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w847 : WindowState := (8851990526215119533127672901538662741730767523587416805, 262145, 17695793604119520341621790020208320390603997678592327680, 262144, 3, [], [(262111, 131072), (131071, 65536), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w848 : WindowState := (3587111947990669051622169331932627077216811944216240618631835, 524289, 7170927793088180939687047509089725018470033900712899316285440, 524288, 3, [], [(524287, 262144), (202591, 131072), (131071, 65536), (8191, 4096), (6121, 4096), (313, 256), (127, 64), (43, 32)])
private def w849 : WindowState := (5630687983398416973603028775907611586617799980968424216323795, 524289, 11256181910561059885227445329877809951397974948161367111106560, 524288, 3, [], [(524287, 262144), (318007, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (43, 32), (13, 8)])
private def w850 : WindowState := (17706176226933422766175048901148753287247764926458927685, 524289, 35395907997789552103178050017225384114229751918698168320, 524288, 3, [], [(524287, 262144), (131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w851 : WindowState := (33771915433595383380047662637350827480459681293755, 262145, 67512336726740936476093387636614578464946273648640, 262144, 3, [], [(131071, 65536), (8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w852 : WindowState := (257661232718109905166266089656375761842510405, 131073, 515078252614905826386210537999073627204485120, 131072, 3, [], [(8191, 4096), (6121, 4096), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w853 : WindowState := (1235562785231971245785661840324117790502862001751596405, 131073, 2469974474321646070622569290275405281049883936534036480, 131072, 3, [], [(131071, 65536), (24481, 16384), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w854 : WindowState := (102407757889543542225253499172220014371524070690416855947805, 262145, 204720898624170310519055169409249108140338052205153175470080, 262144, 3, [], [(131071, 65536), (40063, 32768), (50647, 32768), (12241, 8192), (127, 64), (43, 32)])
private def w855 : WindowState := (19502162817601832436077024840292850220250343216285, 65537, 38985036551413503797491360283745193660514052341760, 65536, 3, [], [(50647, 32768), (12241, 8192), (313, 256), (127, 64), (43, 32)])
private def w856 : WindowState := (385060572543326010150196948294920730156778155, 32769, 769725093812460586745604175559650798857093120, 32768, 3, [], [(12241, 8192), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w857 : WindowState := (5139132023744046703573847516989476355, 4097, 10270461166065909242900272143799418880, 4096, 2, [], [(3061, 2048), (487, 256), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w858 : WindowState := (23125269763880664159244203810402058222495, 32769, 46227191416753435088242794608163909795840, 32768, 3, [], [(5503, 4096), (2503, 2048), (1531, 1024), (487, 256), (127, 64), (13, 8)])
private def w859 : WindowState := (28557379750230723052216430316211821028329680933605, 65537, 57087135113118029059099650420763725978955960811520, 65536, 3, [], [(50647, 32768), (16381, 8192), (2503, 2048), (1531, 1024), (127, 64), (43, 32)])
private def w860 : WindowState := (26277956885308529700754151841746584120442284275295, 65537, 52530693602957814480497545587822590707643669544960, 65536, 3, [], [(48991, 32768), (15583, 8192), (8191, 4096), (2503, 2048), (127, 64), (43, 32), (13, 8)])
private def w861 : WindowState := (536383353785563260614279190907443900317247745, 65537, 1072230029452927304059796407328188085965946880, 65536, 3, [], [(15583, 8192), (8191, 4096), (2503, 2048), (1531, 1024), (127, 64), (43, 32), (13, 8)])
private def w862 : WindowState := (173221913586706131155445737648882653878342604698784587526045, 131073, 346282906496240380590267721314094884021348685600971785502720, 131072, 3, [], [(101293, 65536), (48991, 32768), (20023, 16384), (8191, 4096), (127, 64), (43, 32)])
private def w863 : WindowState := (41384553565491859289782018774961536681469418025230500199729788706572256733764338965, 8388609, 82731268553147202003589545740904758664273225898515870504962964084118873972345405440, 8388608, 4, [], [(2096893, 1048576), (524287, 262144), (160183, 131072), (131071, 65536), (50647, 32768), (48991, 32768), (127, 64), (43, 32)])
private def w864 : WindowState := (35904297526210526184662514962291546977894487427994135445540231545, 262145, 71775527572987202664350516278499161395194863373937296233715466240, 262144, 3, [], [(160183, 131072), (131071, 65536), (50647, 32768), (48991, 32768), (8191, 4096), (127, 64), (43, 32)])
private def w865 : WindowState := (1710107446582746400594767038678710808035526686925894065, 65537, 3418592478293288650761819271764318558072034726646906880, 65536, 3, [], [(50647, 32768), (48991, 32768), (20023, 16384), (8191, 4096), (127, 64), (43, 32)])
private def w866 : WindowState := (33765226895625533607020495561014686122288125395895, 65537, 67497087314272797558873386348213523891802928578560, 65536, 3, [], [(48991, 32768), (20023, 16384), (8191, 4096), (487, 256), (127, 64), (43, 32), (13, 8)])
private def w867 : WindowState := (3813096138494663616237625633934481034721043431993501694098413994681254132795, 262145, 7622668096667027878840085672413949772710737639232174122772621902853575802880, 262144, 3, [], [(195967, 131072), (262111, 131072), (160183, 131072), (131071, 65536), (101293, 65536), (127, 64), (43, 32)])
private def w868 : WindowState := (463439599839218618045670190022181591036889296819301395595645, 131073, 926436828875637229848293002287741766787357424050673045995520, 131072, 3, [], [(131071, 65536), (101293, 65536), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43, 32)])
private def w869 : WindowState := (34906563380676989663300749906691245494795507071215, 65537, 69778585856737603093603430596103824258491891056640, 65536, 3, [], [(50647, 32768), (20023, 16384), (8191, 4096), (1531, 1024), (127, 64), (43, 32)])
private def w870 : WindowState := (689212853291942062971168083138018944750834345, 65537, 1377716511150244888122007396069021960560967680, 65536, 3, [], [(20023, 16384), (8191, 4096), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)])
private def w871 : WindowState := (4202302337612332211383645976813021665, 4097, 8398835649846190968067368206425128960, 4096, 2, [], [(2503, 2048), (1531, 1024), (487, 256), (127, 64), (43, 32), (13, 8)])
private def w872 : WindowState := (211563676615288996914994243069711863755203921368907738027788329240455, 262145, 422932460405961373999678337274264891388351706951175856424946153553920, 262144, 3, [], [(131071, 65536), (107671, 65536), (48991, 32768), (26407, 16384), (15583, 8192), (16381, 8192)])
private def w873 : WindowState := (165090299447371628126306368331713833151383635640799714985021723953317491185, 1048577, 330029267053128449267413367207962480187856580069236223126805088676431790080, 1048576, 3, [], [(524287, 262144), (195967, 131072), (131071, 65536), (40063, 32768), (26407, 16384), (15583, 8192), (16381, 8192), (43, 32)])
private def w874 : WindowState := (305998601688839950079590617639022425537481143949880305, 32769, 611692482864335641363812629953878966159227363147120640, 32768, 3, [], [(26407, 16384), (15583, 8192), (16381, 8192), (1531, 1024), (313, 256), (43, 32)])
private def w875 : WindowState := (5542069523155536807741676136420209555, 4097, 11075461388095895597667112546971156480, 4096, 2, [], [(3301, 2048), (1531, 1024), (487, 256), (313, 256), (43, 32)])
private def w876 : WindowState := (37388778705419520351108065119577720928595, 8193, 74731480009693573124620569776413621616640, 8192, 2, [], [(8191, 4096), (2503, 2048), (1663, 1024), (487, 256), (383, 256), (127, 64), (43, 32)])
private def w877 : WindowState := (1096607607803968278270815968405, 1025, 2189404433284340608047324856320, 1024, 2, [], [(487, 256), (313, 256), (383, 256), (127, 64), (43, 32), (13, 8)])
private def w878 : WindowState := (37874176758166364784865380915526586728049917487378637921601788126580709149772236227762693951556313188615, 8388609, 75713720868430653956123861436252908511035659532425748588503966742372346620269027178177700498916937564160, 8388608, 4, [], [(4194271, 2097152), (1134871, 1048576), (1048573, 524288), (499423, 262144), (24481, 16384), (16381, 8192), (2503, 2048)])
private def w879 : WindowState := (18202054369162903332719841976689581653783360011429665893628881325395696784152315423783673933130715, 8388609, 36387461399429481298192669071423765515475559541502310169032515922087379469770920079276865623162880, 8388608, 4, [], [(4194271, 2097152), (571903, 524288), (524287, 262144), (499423, 262144), (24481, 16384), (16381, 8192), (2503, 2048), (127, 64)])
private def w880 : WindowState := (180841165410373934887167997881994127222027464746433228963229152754515, 262145, 361515333870493979914127322157331792432957969208362068505753687162880, 262144, 3, [], [(20023, 16384), (15607, 8192), (12241, 8192), (16381, 8192), (1117, 1024), (127, 64)])
private def w881 : WindowState := (1487285432053715161839139036708491997770542280136830158305879394480524256647765156345, 262145, 2973189974832377834004268348179788390543926612541007994856220245884883719016027258880, 262144, 3, [], [(262111, 131072), (160183, 131072), (131071, 65536), (24481, 16384), (15607, 8192), (1117, 1024), (127, 64)])
private def w882 : WindowState := (35423596604382389973855661681107286118714768085208476510222218064800642065, 131073, 70813591467779188069229927977388927898111978514650237929635164070462095360, 131072, 3, [], [(131071, 65536), (20023, 16384), (24481, 16384), (15607, 8192), (8191, 4096), (1117, 1024), (127, 64)])
private def w883 : WindowState := (551350457718919423869948368612388187568873857289967306668905, 16385, 1102069452533208409931666794613073371998035177980423212892160, 16384, 2, [], [(15607, 8192), (12241, 8192), (8191, 4096), (2503, 2048), (1117, 1024), (127, 64)])
private def w884 : WindowState := (2885967334639976875587348923254977693162741341480815, 8193, 5767788584017422574420230348933370581189577471426560, 8192, 2, [], [(8191, 4096), (6121, 4096), (2503, 2048), (1951, 1024), (1117, 1024), (127, 64)])
private def w885 : WindowState := (6725967328472084131001314480744015, 2049, 13416670367166439246114006719528960, 2048, 2, [], [(1951, 1024), (1531, 1024), (313, 256), (127, 64), (43, 32), (13, 8)])
private def w886 : WindowState := (2251761001650858887619745315, 1025, 4486484494435124196818288640, 1024, 2, [], [(313, 256), (383, 256), (127, 64), (43, 32), (61, 32), (13, 8)])
private def w887 : WindowState := (18783615159042525276485, 257, 37208768697212747120640, 256, 2, [547], [(157, 128), (127, 64), (43, 32), (61, 32), (13, 8)])
private def w888 : WindowState := (119640860885621180105, 129, 235498536058308526080, 128, 2, [137, 547], [(127, 64), (79, 64), (43, 32), (61, 32), (13, 8)])
private def w889 : WindowState := (11924734464828185, 65, 22997903911944192, 64, 1, [137, 547], [(43, 32), (61, 32), (5, 4), (13, 8)])
private def w890 : WindowState := (277319406158795, 65, 522679634362368, 64, 1, [137, 547], [(61, 32), (11, 8), (5, 4), (13, 8)])
private def w891 : WindowState := (4546219773095, 33, 8430316683264, 32, 1, [137, 547], [(31, 16), (11, 8), (5, 4), (13, 8)])
private def w892 : WindowState := (7852561426255, 33, 14050527805440, 32, 1, [137, 547], [(31, 16), (19, 16), (13, 8)])
private def w893 : WindowState := (13332022795, 9, 21953949696, 8, 1, [13, 17, 23, 137, 547], [(5, 4), (13, 8)])
private def w894 : WindowState := (13332022795, 3, 21953949696, 2, 1, [5, 7, 13, 17, 23, 137, 547], [(5, 4), (13, 8)])

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ X, Inv P X 3 (2 ^ Nat.log2 3) 1 (keepGe 3 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have c0 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w0 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c1 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w1 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c2 := close_window C [w0, w1] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c0
    · exact c1) 47 w2 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c3 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w3 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c4 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w4 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c5 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 20 w5 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c6 := close_window C [w4, w5] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c4
    · exact c5) 34 w6 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c7 := close_window C [w2, w3, w6] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c2
    · exact c3
    · exact c6) 47 w7 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c8 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w8 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c9 := close_window C [w8] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c8) 54 w9 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c10 := close_window C [w7, w9] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c7
    · exact c9) 52 w10 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c11 := close_window C [w10] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c10) 35 w11 (by change 1 ≤ 33; decide) (by decide +kernel)
  have c12 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w12 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c13 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 47 w13 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c14 := close_window C [w12, w13] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c12
    · exact c13) 41 w14 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c15 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w15 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c16 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w16 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c17 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w17 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c18 := close_window C [w16, w17] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c16
    · exact c17) 36 w18 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c19 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w19 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c20 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w20 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c21 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w21 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c22 := close_window C [w20, w21] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c20
    · exact c21) 39 w22 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c23 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w23 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c24 := close_window C [w22, w23] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c22
    · exact c23) 47 w24 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c25 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w25 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c26 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w26 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c27 := close_window C [w26] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c26) 36 w27 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c28 := close_window C [w27] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c27) 43 w28 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c29 := close_window C [w19, w24, w25, w28] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c19
    · exact c24
    · exact c25
    · exact c28) 46 w29 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c30 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w30 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c31 := close_window C [w30] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c30) 52 w31 (by change 1 ≤ 2049; decide) (by decide +kernel)
  have c32 := close_window C [w14, w15, w18, w29, w31] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c14
    · exact c15
    · exact c18
    · exact c29
    · exact c31) 58 w32 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c33 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w33 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c34 := close_window C [w33] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c33) 35 w34 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c35 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w35 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c36 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w36 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c37 := close_window C [w36] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c36) 26 w37 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c38 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w38 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c39 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 51 w39 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c40 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 48 w40 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c41 := close_window C [w40] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c40) 43 w41 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c42 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w42 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c43 := close_window C [w42] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c42) 37 w43 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c44 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w44 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c45 := close_window C [w41, w43, w44] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c41
    · exact c43
    · exact c44) 23 w45 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c46 := close_window C [w39, w45] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c39
    · exact c45) 56 w46 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c47 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w47 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c48 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w48 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c49 := close_window C [w48] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c48) 22 w49 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c50 := close_window C [w47, w49] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c47
    · exact c49) 33 w50 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c51 := close_window C [w38, w46, w50] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c38
    · exact c46
    · exact c50) 38 w51 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c52 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w52 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c53 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 47 w53 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c54 := close_window C [w52, w53] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c52
    · exact c53) 41 w54 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c55 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w55 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c56 := close_window C [w55] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c55) 43 w56 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c57 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w57 (by change 1 ≤ 2049; decide) (by decide +kernel)
  have c58 := close_window C [w37, w51, w54, w56, w57] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c37
    · exact c51
    · exact c54
    · exact c56
    · exact c57) 43 w58 (by change 1 ≤ 257; decide) (by decide +kernel)
  have c59 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w59 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c60 := close_window C [w59] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c59) 42 w60 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c61 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w61 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c62 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w62 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c63 := close_window C [w62] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c62) 30 w63 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c64 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 19 w64 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c65 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w65 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c66 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w66 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c67 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w67 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c68 := close_window C [w66, w67] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c66
    · exact c67) 32 w68 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c69 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w69 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c70 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w70 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c71 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 47 w71 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c72 := close_window C [w70, w71] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c70
    · exact c71) 28 w72 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c73 := close_window C [w69, w72] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c69
    · exact c72) 33 w73 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c74 := close_window C [w73] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c73) 29 w74 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c75 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w75 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c76 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w76 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c77 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w77 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c78 := close_window C [w77] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c77) 26 w78 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c79 := close_window C [w75, w76, w78] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c75
    · exact c76
    · exact c78) 38 w79 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c80 := close_window C [w65, w68, w74, w79] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c65
    · exact c68
    · exact c74
    · exact c79) 47 w80 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c81 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w81 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c82 := close_window C [w81] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c81) 33 w82 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c83 := close_window C [w82] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c82) 29 w83 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c84 := close_window C [w83] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c83) 44 w84 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c85 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 28 w85 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c86 := close_window C [w85] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c85) 47 w86 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c87 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w87 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c88 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w88 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c89 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w89 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c90 := close_window C [w84, w86, w87, w88, w89] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c84
    · exact c86
    · exact c87
    · exact c88
    · exact c89) 37 w90 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c91 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w91 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c92 := close_window C [w91] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c91) 44 w92 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c93 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w93 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c94 := close_window C [w93] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c93) 55 w94 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c95 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 28 w95 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c96 := close_window C [w95] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c95) 49 w96 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c97 := close_window C [w96] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c96) 47 w97 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c98 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w98 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c99 := close_window C [w92, w94, w97, w98] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c92
    · exact c94
    · exact c97
    · exact c98) 36 w99 (by change 1 ≤ 2049; decide) (by decide +kernel)
  have c100 := close_window C [w60, w61, w63, w64, w80, w90, w99] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c60
    · exact c61
    · exact c63
    · exact c64
    · exact c80
    · exact c90
    · exact c99) 46 w100 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c101 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w101 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c102 := close_window C [w101] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c101) 41 w102 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c103 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w103 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c104 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w104 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c105 := close_window C [w104] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c104) 46 w105 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c106 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w106 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c107 := close_window C [w106] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c106) 50 w107 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c108 := close_window C [w107] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c107) 31 w108 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c109 := close_window C [w108] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c108) 38 w109 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c110 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w110 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c111 := close_window C [w110] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c110) 36 w111 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c112 := close_window C [w111] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c111) 29 w112 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c113 := close_window C [w103, w105, w109, w112] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c103
    · exact c105
    · exact c109
    · exact c112) 51 w113 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c114 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w114 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c115 := close_window C [w114] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c114) 39 w115 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c116 := close_window C [w113, w115] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c113
    · exact c115) 34 w116 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c117 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w117 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c118 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w118 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c119 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w119 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c120 := close_window C [w119] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c119) 46 w120 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c121 := close_window C [w116, w117, w118, w120] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c116
    · exact c117
    · exact c118
    · exact c120) 44 w121 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c122 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w122 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c123 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w123 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c124 := close_window C [w123] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c123) 39 w124 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c125 := close_window C [w124] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c124) 38 w125 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c126 := close_window C [w125] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c125) 33 w126 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c127 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w127 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c128 := close_window C [w127] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c127) 62 w128 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c129 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w129 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c130 := close_window C [w129] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c129) 30 w130 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c131 := close_window C [w130] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c130) 28 w131 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c132 := close_window C [w122, w126, w128, w131] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c122
    · exact c126
    · exact c128
    · exact c131) 32 w132 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c133 := close_window C [w102, w121, w132] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c102
    · exact c121
    · exact c132) 34 w133 (by change 1 ≤ 257; decide) (by decide +kernel)
  have c134 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 47 w134 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c135 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w135 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c136 := close_window C [w135] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c135) 44 w136 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c137 := close_window C [w136] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c136) 40 w137 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c138 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w138 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c139 := close_window C [w138] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c138) 29 w139 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c140 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 50 w140 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c141 := close_window C [w139, w140] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c139
    · exact c140) 47 w141 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c142 := close_window C [w141] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c141) 45 w142 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c143 := close_window C [w137, w142] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c137
    · exact c142) 48 w143 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c144 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w144 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c145 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 57 w145 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c146 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w146 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c147 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w147 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c148 := close_window C [w147] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c147) 39 w148 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c149 := close_window C [w148] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c148) 56 w149 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c150 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w150 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c151 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w151 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c152 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w152 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c153 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w153 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c154 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w154 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c155 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w155 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c156 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w156 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c157 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w157 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c158 := close_window C [w157] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c157) 23 w158 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c159 := close_window C [w154, w155, w156, w158] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c154
    · exact c155
    · exact c156
    · exact c158) 40 w159 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c160 := close_window C [w150, w151, w152, w153, w159] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c150
    · exact c151
    · exact c152
    · exact c153
    · exact c159) 42 w160 (by change 1 ≤ 2049; decide) (by decide +kernel)
  have c161 := close_window C [w134, w143, w144, w145, w146, w149, w160] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c134
    · exact c143
    · exact c144
    · exact c145
    · exact c146
    · exact c149
    · exact c160) 53 w161 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c162 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w162 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c163 := close_window C [w162] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c162) 34 w163 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c164 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w164 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c165 := close_window C [w164] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c164) 41 w165 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c166 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 45 w166 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c167 := close_window C [w166] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c166) 47 w167 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c168 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w168 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c169 := close_window C [w167, w168] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c167
    · exact c168) 43 w169 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c170 := close_window C [w169] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c169) 46 w170 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c171 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w171 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c172 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w172 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c173 := close_window C [w170, w171, w172] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c170
    · exact c171
    · exact c172) 33 w173 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c174 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w174 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c175 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w175 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c176 := close_window C [w174, w175] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c174
    · exact c175) 48 w176 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c177 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w177 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c178 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 28 w178 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c179 := close_window C [w178] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c178) 36 w179 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c180 := close_window C [w176, w177, w179] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c176
    · exact c177
    · exact c179) 50 w180 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c181 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w181 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c182 := close_window C [w180, w181] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c180
    · exact c181) 30 w182 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c183 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 26 w183 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c184 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 45 w184 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c185 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w185 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c186 := close_window C [w185] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c185) 40 w186 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c187 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w187 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c188 := close_window C [w187] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c187) 55 w188 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c189 := close_window C [w188] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c188) 49 w189 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c190 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w190 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c191 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 19 w191 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c192 := close_window C [w189, w190, w191] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c189
    · exact c190
    · exact c191) 26 w192 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c193 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w193 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c194 := close_window C [w193] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c193) 34 w194 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c195 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w195 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c196 := close_window C [w195] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c195) 44 w196 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c197 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w197 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c198 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w198 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c199 := close_window C [w198] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c198) 34 w199 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c200 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w200 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c201 := close_window C [w200] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c200) 52 w201 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c202 := close_window C [w201] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c201) 46 w202 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c203 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w203 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c204 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w204 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c205 := close_window C [w203, w204] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c203
    · exact c204) 28 w205 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c206 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w206 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c207 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w207 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c208 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w208 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c209 := close_window C [w208] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c208) 38 w209 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c210 := close_window C [w209] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c209) 47 w210 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c211 := close_window C [w194, w196, w197, w199, w202, w205, w206, w207, w210] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c194
    · exact c196
    · exact c197
    · exact c199
    · exact c202
    · exact c205
    · exact c206
    · exact c207
    · exact c210) 63 w211 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c212 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w212 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c213 := close_window C [w212] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c212) 45 w213 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c214 := close_window C [w213] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c213) 41 w214 (by change 1 ≤ 2049; decide) (by decide +kernel)
  have c215 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w215 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c216 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w216 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c217 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w217 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c218 := close_window C [w217] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c217) 46 w218 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c219 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w219 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c220 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w220 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c221 := close_window C [w220] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c220) 45 w221 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c222 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w222 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c223 := close_window C [w221, w222] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c221
    · exact c222) 51 w223 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c224 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w224 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c225 := close_window C [w216, w218, w219, w223, w224] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c216
    · exact c218
    · exact c219
    · exact c223
    · exact c224) 42 w225 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c226 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w226 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c227 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 49 w227 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c228 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 52 w228 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c229 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w229 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c230 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w230 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c231 := close_window C [w230] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c230) 30 w231 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c232 := close_window C [w231] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c231) 32 w232 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c233 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w233 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c234 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w234 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c235 := close_window C [w233, w234] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c233
    · exact c234) 37 w235 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c236 := close_window C [w227, w228, w229, w232, w235] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c227
    · exact c228
    · exact c229
    · exact c232
    · exact c235) 44 w236 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c237 := close_window C [w226, w236] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c226
    · exact c236) 38 w237 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c238 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w238 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c239 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w239 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c240 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 48 w240 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c241 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w241 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c242 := close_window C [w238, w239, w240, w241] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c238
    · exact c239
    · exact c240
    · exact c241) 34 w242 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c243 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w243 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c244 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 45 w244 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c245 := close_window C [w243, w244] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c243
    · exact c244) 28 w245 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c246 := close_window C [w245] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c245) 40 w246 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c247 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w247 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c248 := close_window C [w246, w247] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c246
    · exact c247) 33 w248 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c249 := close_window C [w215, w225, w237, w242, w248] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c215
    · exact c225
    · exact c237
    · exact c242
    · exact c248) 38 w249 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c250 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w250 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c251 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w251 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c252 := close_window C [w251] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c251) 36 w252 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c253 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w253 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c254 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w254 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c255 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w255 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c256 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w256 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c257 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w257 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c258 := close_window C [w255, w256, w257] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c255
    · exact c256
    · exact c257) 40 w258 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c259 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w259 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c260 := close_window C [w250, w252, w253, w254, w258, w259] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c250
    · exact c252
    · exact c253
    · exact c254
    · exact c258
    · exact c259) 54 w260 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c261 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w261 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c262 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w262 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c263 := close_window C [w262] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c262) 33 w263 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c264 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w264 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c265 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w265 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c266 := close_window C [w265] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c265) 34 w266 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c267 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w267 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c268 := close_window C [w267] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c267) 47 w268 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c269 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 20 w269 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c270 := close_window C [w261, w263, w264, w266, w268, w269] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c261
    · exact c263
    · exact c264
    · exact c266
    · exact c268
    · exact c269) 57 w270 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c271 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 50 w271 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c272 := close_window C [w249, w260, w270, w271] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c249
    · exact c260
    · exact c270
    · exact c271) 37 w272 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c273 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w273 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c274 := close_window C [w273] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c273) 38 w274 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c275 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w275 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c276 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w276 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c277 := close_window C [w276] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c276) 33 w277 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c278 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w278 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c279 := close_window C [w272, w274, w275, w277, w278] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c272
    · exact c274
    · exact c275
    · exact c277
    · exact c278) 50 w279 (by change 1 ≤ 2049; decide) (by decide +kernel)
  have c280 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w280 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c281 := close_window C [w182, w183, w184, w186, w192, w211, w214, w279, w280] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c182
    · exact c183
    · exact c184
    · exact c186
    · exact c192
    · exact c211
    · exact c214
    · exact c279
    · exact c280) 36 w281 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c282 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w282 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c283 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w283 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c284 := close_window C [w283] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c283) 50 w284 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c285 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w285 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c286 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w286 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c287 := close_window C [w284, w285, w286] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c284
    · exact c285
    · exact c286) 38 w287 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c288 := close_window C [w287] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c287) 45 w288 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c289 := close_window C [w288] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c288) 37 w289 (by change 1 ≤ 129; decide) (by decide +kernel)
  have c290 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w290 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c291 := close_window C [w290] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c290) 40 w291 (by change 1 ≤ 129; decide) (by decide +kernel)
  have c292 := close_window C [w32, w34, w35, w58, w100, w133, w161, w163, w165, w173, w281, w282, w289, w291] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c32
    · exact c34
    · exact c35
    · exact c58
    · exact c100
    · exact c133
    · exact c161
    · exact c163
    · exact c165
    · exact c173
    · exact c281
    · exact c282
    · exact c289
    · exact c291) 53 w292 (by change 1 ≤ 33; decide) (by decide +kernel)
  have c293 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w293 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c294 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w294 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c295 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w295 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c296 := close_window C [w294, w295] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c294
    · exact c295) 66 w296 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c297 := close_window C [w293, w296] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c293
    · exact c296) 45 w297 (by change 1 ≤ 65; decide) (by decide +kernel)
  have c298 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w298 (by change 1 ≤ 129; decide) (by decide +kernel)
  have c299 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 59 w299 (by change 1 ≤ 129; decide) (by decide +kernel)
  have c300 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w300 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c301 := close_window C [w300] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c300) 53 w301 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c302 := close_window C [w297, w298, w299, w301] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c297
    · exact c298
    · exact c299
    · exact c301) 77 w302 (by change 1 ≤ 33; decide) (by decide +kernel)
  have c303 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w303 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c304 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w304 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c305 := close_window C [w304] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c304) 32 w305 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c306 := close_window C [w305] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c305) 66 w306 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c307 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w307 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c308 := close_window C [w303, w306, w307] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c303
    · exact c306
    · exact c307) 46 w308 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c309 := close_window C [w308] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c308) 40 w309 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c310 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w310 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c311 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 49 w311 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c312 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w312 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c313 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w313 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c314 := close_window C [w312, w313] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c312
    · exact c313) 25 w314 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c315 := close_window C [w310, w311, w314] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c310
    · exact c311
    · exact c314) 39 w315 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c316 := close_window C [w315] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c315) 37 w316 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c317 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w317 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c318 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w318 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c319 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w319 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c320 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w320 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c321 := close_window C [w318, w319, w320] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c318
    · exact c319
    · exact c320) 36 w321 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c322 := close_window C [w321] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c321) 32 w322 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c323 := close_window C [w322] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c322) 44 w323 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c324 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w324 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c325 := close_window C [w317, w323, w324] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c317
    · exact c323
    · exact c324) 29 w325 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c326 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w326 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c327 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 48 w327 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c328 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 48 w328 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c329 := close_window C [w325, w326, w327, w328] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c325
    · exact c326
    · exact c327
    · exact c328) 47 w329 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c330 := close_window C [w329] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c329) 36 w330 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c331 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w331 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c332 := close_window C [w331] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c331) 29 w332 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c333 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w333 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c334 := close_window C [w333] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c333) 54 w334 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c335 := close_window C [w334] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c334) 57 w335 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c336 := close_window C [w332, w335] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c332
    · exact c335) 35 w336 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c337 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w337 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c338 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w338 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c339 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w339 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c340 := close_window C [w339] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c339) 34 w340 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c341 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w341 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c342 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w342 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c343 := close_window C [w340, w341, w342] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c340
    · exact c341
    · exact c342) 57 w343 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c344 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w344 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c345 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w345 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c346 := close_window C [w345] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c345) 37 w346 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c347 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w347 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c348 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w348 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c349 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w349 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c350 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w350 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c351 := close_window C [w346, w347, w348, w349, w350] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c346
    · exact c347
    · exact c348
    · exact c349
    · exact c350) 44 w351 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c352 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 49 w352 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c353 := close_window C [w352] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c352) 49 w353 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c354 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w354 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c355 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w355 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c356 := close_window C [w355] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c355) 24 w356 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c357 := close_window C [w343, w344, w351, w353, w354, w356] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c343
    · exact c344
    · exact c351
    · exact c353
    · exact c354
    · exact c356) 43 w357 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c358 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w358 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c359 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w359 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c360 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w360 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c361 := close_window C [w360] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c360) 54 w361 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c362 := close_window C [w359, w361] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c359
    · exact c361) 45 w362 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c363 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w363 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c364 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w364 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c365 := close_window C [w364] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c364) 37 w365 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c366 := close_window C [w363, w365] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c363
    · exact c365) 44 w366 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c367 := close_window C [w357, w358, w362, w366] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c357
    · exact c358
    · exact c362
    · exact c366) 33 w367 (by change 1 ≤ 65; decide) (by decide +kernel)
  have c368 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w368 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c369 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w369 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c370 := close_window C [w369] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c369) 45 w370 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c371 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w371 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c372 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 48 w372 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c373 := close_window C [w372] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c372) 35 w373 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c374 := close_window C [w370, w371, w373] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c370
    · exact c371
    · exact c373) 36 w374 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c375 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w375 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c376 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w376 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c377 := close_window C [w376] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c376) 39 w377 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c378 := close_window C [w368, w374, w375, w377] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c368
    · exact c374
    · exact c375
    · exact c377) 32 w378 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c379 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w379 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c380 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w380 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c381 := close_window C [w378, w379, w380] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c378
    · exact c379
    · exact c380) 53 w381 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c382 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 50 w382 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c383 := close_window C [w382] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c382) 46 w383 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c384 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w384 (by change 1 ≤ 2049; decide) (by decide +kernel)
  have c385 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w385 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c386 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 49 w386 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c387 := close_window C [w385, w386] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c385
    · exact c386) 38 w387 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c388 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 56 w388 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c389 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w389 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c390 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w390 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c391 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w391 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c392 := close_window C [w390, w391] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c390
    · exact c391) 42 w392 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c393 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w393 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c394 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w394 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c395 := close_window C [w394] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c394) 33 w395 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c396 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w396 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c397 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w397 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c398 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 57 w398 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c399 := close_window C [w397, w398] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c397
    · exact c398) 32 w399 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c400 := close_window C [w399] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c399) 41 w400 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c401 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 28 w401 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c402 := close_window C [w392, w393, w395, w396, w400, w401] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c392
    · exact c393
    · exact c395
    · exact c396
    · exact c400
    · exact c401) 48 w402 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c403 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w403 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c404 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w404 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c405 := close_window C [w404] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c404) 52 w405 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c406 := close_window C [w402, w403, w405] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c402
    · exact c403
    · exact c405) 47 w406 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c407 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w407 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c408 := close_window C [w407] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c407) 60 w408 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c409 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w409 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c410 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w410 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c411 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w411 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c412 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w412 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c413 := close_window C [w408, w409, w410, w411, w412] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c408
    · exact c409
    · exact c410
    · exact c411
    · exact c412) 43 w413 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c414 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w414 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c415 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w415 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c416 := close_window C [w415] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c415) 29 w416 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c417 := close_window C [w387, w388, w389, w406, w413, w414, w416] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c387
    · exact c388
    · exact c389
    · exact c406
    · exact c413
    · exact c414
    · exact c416) 52 w417 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c418 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w418 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c419 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w419 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c420 := close_window C [w419] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c419) 47 w420 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c421 := close_window C [w420] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c420) 35 w421 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c422 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w422 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c423 := close_window C [w421, w422] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c421
    · exact c422) 28 w423 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c424 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w424 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c425 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w425 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c426 := close_window C [w424, w425] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c424
    · exact c425) 43 w426 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c427 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 26 w427 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c428 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w428 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c429 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w429 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c430 := close_window C [w423, w426, w427, w428, w429] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c423
    · exact c426
    · exact c427
    · exact c428
    · exact c429) 47 w430 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c431 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w431 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c432 := close_window C [w431] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c431) 55 w432 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c433 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w433 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c434 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w434 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c435 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w435 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c436 := close_window C [w434, w435] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c434
    · exact c435) 25 w436 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c437 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w437 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c438 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w438 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c439 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w439 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c440 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w440 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c441 := close_window C [w440] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c440) 57 w441 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c442 := close_window C [w441] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c441) 36 w442 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c443 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w443 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c444 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w444 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c445 := close_window C [w443, w444] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c443
    · exact c444) 33 w445 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c446 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w446 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c447 := close_window C [w446] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c446) 37 w447 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c448 := close_window C [w447] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c447) 41 w448 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c449 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w449 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c450 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 19 w450 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c451 := close_window C [w450] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c450) 42 w451 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c452 := close_window C [w451] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c451) 38 w452 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c453 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w453 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c454 := close_window C [w452, w453] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c452
    · exact c453) 45 w454 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c455 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w455 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c456 := close_window C [w449, w454, w455] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c449
    · exact c454
    · exact c455) 24 w456 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c457 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w457 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c458 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w458 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c459 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w459 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c460 := close_window C [w458, w459] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c458
    · exact c459) 31 w460 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c461 := close_window C [w457, w460] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c457
    · exact c460) 42 w461 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c462 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w462 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c463 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w463 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c464 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w464 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c465 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w465 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c466 := close_window C [w463, w464, w465] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c463
    · exact c464
    · exact c465) 36 w466 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c467 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 51 w467 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c468 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w468 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c469 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 26 w469 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c470 := close_window C [w469] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c469) 35 w470 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c471 := close_window C [w470] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c470) 48 w471 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c472 := close_window C [w471] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c471) 47 w472 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c473 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w473 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c474 := close_window C [w473] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c473) 41 w474 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c475 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 48 w475 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c476 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 47 w476 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c477 := close_window C [w474, w475, w476] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c474
    · exact c475
    · exact c476) 46 w477 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c478 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w478 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c479 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w479 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c480 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w480 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c481 := close_window C [w479, w480] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c479
    · exact c480) 51 w481 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c482 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 54 w482 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c483 := close_window C [w482] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c482) 39 w483 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c484 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 45 w484 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c485 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w485 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c486 := close_window C [w484, w485] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c484
    · exact c485) 31 w486 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c487 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w487 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c488 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w488 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c489 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w489 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c490 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w490 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c491 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w491 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c492 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w492 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c493 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w493 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c494 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 20 w494 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c495 := close_window C [w488, w489, w490, w491, w492, w493, w494] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c488
    · exact c489
    · exact c490
    · exact c491
    · exact c492
    · exact c493
    · exact c494) 50 w495 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c496 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w496 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c497 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w497 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c498 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w498 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c499 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w499 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c500 := close_window C [w499] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c499) 35 w500 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c501 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w501 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c502 := close_window C [w500, w501] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c500
    · exact c501) 27 w502 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c503 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w503 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c504 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w504 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c505 := close_window C [w502, w503, w504] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c502
    · exact c503
    · exact c504) 25 w505 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c506 := close_window C [w468, w472, w477, w478, w481, w483, w486, w487, w495, w496, w497, w498, w505] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c468
    · exact c472
    · exact c477
    · exact c478
    · exact c481
    · exact c483
    · exact c486
    · exact c487
    · exact c495
    · exact c496
    · exact c497
    · exact c498
    · exact c505) 54 w506 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c507 := close_window C [w445, w448, w456, w461, w462, w466, w467, w506] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c445
    · exact c448
    · exact c456
    · exact c461
    · exact c462
    · exact c466
    · exact c467
    · exact c506) 42 w507 (by change 1 ≤ 2049; decide) (by decide +kernel)
  have c508 := close_window C [w418, w430, w432, w433, w436, w437, w438, w439, w442, w507] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c418
    · exact c430
    · exact c432
    · exact c433
    · exact c436
    · exact c437
    · exact c438
    · exact c439
    · exact c442
    · exact c507) 43 w508 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c509 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w509 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c510 := close_window C [w381, w383, w384, w417, w508, w509] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c381
    · exact c383
    · exact c384
    · exact c417
    · exact c508
    · exact c509) 41 w510 (by change 1 ≤ 65; decide) (by decide +kernel)
  have c511 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 54 w511 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c512 := close_window C [w511] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c511) 42 w512 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c513 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w513 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c514 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w514 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c515 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w515 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c516 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w516 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c517 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w517 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c518 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w518 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c519 := close_window C [w517, w518] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c517
    · exact c518) 30 w519 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c520 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w520 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c521 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 46 w521 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c522 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w522 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c523 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w523 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c524 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w524 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c525 := close_window C [w524] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c524) 23 w525 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c526 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w526 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c527 := close_window C [w523, w525, w526] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c523
    · exact c525
    · exact c526) 60 w527 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c528 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w528 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c529 := close_window C [w528] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c528) 44 w529 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c530 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w530 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c531 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w531 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c532 := close_window C [w529, w530, w531] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c529
    · exact c530
    · exact c531) 70 w532 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c533 := close_window C [w532] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c532) 27 w533 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c534 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w534 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c535 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w535 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c536 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w536 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c537 := close_window C [w535, w536] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c535
    · exact c536) 54 w537 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c538 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w538 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c539 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w539 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c540 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 48 w540 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c541 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w541 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c542 := close_window C [w540, w541] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c540
    · exact c541) 49 w542 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c543 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w543 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c544 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w544 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c545 := close_window C [w543, w544] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c543
    · exact c544) 42 w545 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c546 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w546 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c547 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w547 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c548 := close_window C [w542, w545, w546, w547] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c542
    · exact c545
    · exact c546
    · exact c547) 47 w548 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c549 := close_window C [w548] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c548) 39 w549 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c550 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w550 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c551 := close_window C [w550] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c550) 33 w551 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c552 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w552 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c553 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w553 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c554 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w554 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c555 := close_window C [w554] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c554) 52 w555 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c556 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w556 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c557 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w557 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c558 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w558 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c559 := close_window C [w557, w558] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c557
    · exact c558) 39 w559 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c560 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w560 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c561 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w561 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c562 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w562 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c563 := close_window C [w551, w552, w553, w555, w556, w559, w560, w561, w562] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c551
    · exact c552
    · exact c553
    · exact c555
    · exact c556
    · exact c559
    · exact c560
    · exact c561
    · exact c562) 40 w563 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c564 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w564 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c565 := close_window C [w564] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c564) 24 w565 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c566 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w566 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c567 := close_window C [w563, w565, w566] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c563
    · exact c565
    · exact c566) 28 w567 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c568 := close_window C [w537, w538, w539, w549, w567] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c537
    · exact c538
    · exact c539
    · exact c549
    · exact c567) 28 w568 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c569 := close_window C [w568] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c568) 25 w569 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c570 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w570 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c571 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w571 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c572 := close_window C [w570, w571] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c570
    · exact c571) 32 w572 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c573 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w573 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c574 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w574 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c575 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w575 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c576 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 51 w576 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c577 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w577 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c578 := close_window C [w575, w576, w577] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c575
    · exact c576
    · exact c577) 36 w578 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c579 := close_window C [w572, w573, w574, w578] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c572
    · exact c573
    · exact c574
    · exact c578) 46 w579 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c580 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w580 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c581 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w581 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c582 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w582 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c583 := close_window C [w582] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c582) 38 w583 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c584 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 20 w584 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c585 := close_window C [w581, w583, w584] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c581
    · exact c583
    · exact c584) 32 w585 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c586 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w586 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c587 := close_window C [w585, w586] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c585
    · exact c586) 29 w587 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c588 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w588 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c589 := close_window C [w588] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c588) 45 w589 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c590 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w590 (by change 1 ≤ 137438953473; decide) (by decide +kernel)
  have c591 := close_window C [w590] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c590) 45 w591 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c592 := close_window C [w591] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c591) 35 w592 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c593 := close_window C [w592] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c592) 42 w593 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c594 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 45 w594 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c595 := close_window C [w594] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c594) 31 w595 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c596 := close_window C [w593, w595] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c593
    · exact c595) 32 w596 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c597 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w597 (by change 1 ≤ 68719476737; decide) (by decide +kernel)
  have c598 := close_window C [w597] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c597) 29 w598 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c599 := close_window C [w598] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c598) 39 w599 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c600 := close_window C [w599] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c599) 33 w600 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c601 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w601 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c602 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w602 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c603 := close_window C [w602] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c602) 56 w603 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c604 := close_window C [w603] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c603) 27 w604 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c605 := close_window C [w587, w589, w596, w600, w601, w604] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c587
    · exact c589
    · exact c596
    · exact c600
    · exact c601
    · exact c604) 41 w605 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c606 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w606 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c607 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w607 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c608 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w608 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c609 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w609 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c610 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w610 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c611 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w611 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c612 := close_window C [w610, w611] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c610
    · exact c611) 30 w612 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c613 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w613 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c614 := close_window C [w613] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c613) 44 w614 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c615 := close_window C [w614] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c614) 50 w615 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c616 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w616 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c617 := close_window C [w612, w615, w616] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c612
    · exact c615
    · exact c616) 26 w617 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c618 := close_window C [w617] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c617) 48 w618 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c619 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w619 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c620 := close_window C [w619] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c619) 36 w620 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c621 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w621 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c622 := close_window C [w620, w621] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c620
    · exact c621) 31 w622 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c623 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w623 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c624 := close_window C [w618, w622, w623] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c618
    · exact c622
    · exact c623) 35 w624 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c625 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 51 w625 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c626 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 54 w626 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c627 := close_window C [w625, w626] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c625
    · exact c626) 26 w627 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c628 := close_window C [w606, w607, w608, w609, w624, w627] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c606
    · exact c607
    · exact c608
    · exact c609
    · exact c624
    · exact c627) 45 w628 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c629 := close_window C [w628] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c628) 25 w629 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c630 := close_window C [w579, w580, w605, w629] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c579
    · exact c580
    · exact c605
    · exact c629) 48 w630 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c631 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w631 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c632 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w632 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c633 := close_window C [w632] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c632) 33 w633 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c634 := close_window C [w516, w519, w520, w521, w522, w527, w533, w534, w569, w630, w631, w633] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c516
    · exact c519
    · exact c520
    · exact c521
    · exact c522
    · exact c527
    · exact c533
    · exact c534
    · exact c569
    · exact c630
    · exact c631
    · exact c633) 33 w634 (by change 1 ≤ 257; decide) (by decide +kernel)
  have c635 := close_window C [w512, w513, w514, w515, w634] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c512
    · exact c513
    · exact c514
    · exact c515
    · exact c634) 91 w635 (by change 1 ≤ 129; decide) (by decide +kernel)
  have c636 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 57 w636 (by change 1 ≤ 257; decide) (by decide +kernel)
  have c637 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 45 w637 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c638 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w638 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c639 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w639 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c640 := close_window C [w637, w638, w639] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c637
    · exact c638
    · exact c639) 59 w640 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c641 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w641 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c642 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 47 w642 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c643 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w643 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c644 := close_window C [w641, w642, w643] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c641
    · exact c642
    · exact c643) 45 w644 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c645 := close_window C [w644] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c644) 31 w645 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c646 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w646 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c647 := close_window C [w645, w646] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c645
    · exact c646) 49 w647 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c648 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 61 w648 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c649 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w649 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c650 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 47 w650 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c651 := close_window C [w649, w650] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c649
    · exact c650) 29 w651 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c652 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 47 w652 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c653 := close_window C [w648, w651, w652] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c648
    · exact c651
    · exact c652) 54 w653 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c654 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 57 w654 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c655 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 51 w655 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c656 := close_window C [w653, w654, w655] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c653
    · exact c654
    · exact c655) 37 w656 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c657 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w657 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c658 := close_window C [w657] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c657) 49 w658 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c659 := close_window C [w658] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c658) 37 w659 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c660 := close_window C [w659] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c659) 61 w660 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c661 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 57 w661 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c662 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w662 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c663 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w663 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c664 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w664 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c665 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w665 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c666 := close_window C [w665] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c665) 38 w666 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c667 := close_window C [w666] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c666) 38 w667 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c668 := close_window C [w662, w663, w664, w667] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c662
    · exact c663
    · exact c664
    · exact c667) 24 w668 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c669 := close_window C [w660, w661, w668] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c660
    · exact c661
    · exact c668) 42 w669 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c670 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 54 w670 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c671 := close_window C [w670] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c670) 34 w671 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c672 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 52 w672 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c673 := close_window C [w672] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c672) 33 w673 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c674 := close_window C [w673] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c673) 43 w674 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c675 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w675 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c676 := close_window C [w674, w675] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c674
    · exact c675) 51 w676 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c677 := close_window C [w671, w676] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c671
    · exact c676) 42 w677 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c678 := close_window C [w647, w656, w669, w677] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c647
    · exact c656
    · exact c669
    · exact c677) 40 w678 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c679 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w679 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c680 := close_window C [w679] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c679) 52 w680 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c681 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w681 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c682 := close_window C [w681] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c681) 37 w682 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c683 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 23 w683 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c684 := close_window C [w682, w683] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c682
    · exact c683) 30 w684 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c685 := close_window C [w680, w684] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c680
    · exact c684) 36 w685 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c686 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 51 w686 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c687 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w687 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c688 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w688 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c689 := close_window C [w687, w688] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c687
    · exact c688) 34 w689 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c690 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w690 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c691 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 65 w691 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c692 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 51 w692 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c693 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w693 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c694 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 57 w694 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c695 := close_window C [w694] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c694) 34 w695 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c696 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w696 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c697 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w697 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c698 := close_window C [w691, w692, w693, w695, w696, w697] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c691
    · exact c692
    · exact c693
    · exact c695
    · exact c696
    · exact c697) 41 w698 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c699 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 28 w699 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c700 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w700 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c701 := close_window C [w700] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c700) 36 w701 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c702 := close_window C [w699, w701] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c699
    · exact c701) 40 w702 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c703 := close_window C [w689, w690, w698, w702] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c689
    · exact c690
    · exact c698
    · exact c702) 39 w703 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c704 := close_window C [w686, w703] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c686
    · exact c703) 53 w704 (by change 1 ≤ 513; decide) (by decide +kernel)
  have c705 := close_window C [w640, w678, w685, w704] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c640
    · exact c678
    · exact c685
    · exact c704) 36 w705 (by change 1 ≤ 257; decide) (by decide +kernel)
  have c706 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w706 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c707 := close_window C [w706] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c706) 34 w707 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c708 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w708 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c709 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 50 w709 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c710 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w710 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c711 := close_window C [w708, w709, w710] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c708
    · exact c709
    · exact c710) 42 w711 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c712 := close_window C [w707, w711] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c707
    · exact c711) 29 w712 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c713 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w713 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c714 := close_window C [w713] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c713) 40 w714 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c715 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w715 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c716 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 28 w716 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c717 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w717 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c718 := close_window C [w717] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c717) 60 w718 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c719 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 55 w719 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c720 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w720 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c721 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w721 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c722 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w722 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c723 := close_window C [w722] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c722) 36 w723 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c724 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w724 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c725 := close_window C [w723, w724] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c723
    · exact c724) 29 w725 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c726 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w726 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c727 := close_window C [w718, w719, w720, w721, w725, w726] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c718
    · exact c719
    · exact c720
    · exact c721
    · exact c725
    · exact c726) 44 w727 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c728 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w728 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c729 := close_window C [w728] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c728) 36 w729 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c730 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 20 w730 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c731 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w731 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c732 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w732 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c733 := close_window C [w712, w714, w715, w716, w727, w729, w730, w731, w732] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c712
    · exact c714
    · exact c715
    · exact c716
    · exact c727
    · exact c729
    · exact c730
    · exact c731
    · exact c732) 51 w733 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c734 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w734 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c735 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w735 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c736 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w736 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c737 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w737 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c738 := close_window C [w735, w736, w737] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c735
    · exact c736
    · exact c737) 41 w738 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c739 := close_window C [w738] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c738) 45 w739 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c740 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 60 w740 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c741 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w741 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c742 := close_window C [w741] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c741) 41 w742 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c743 := close_window C [w740, w742] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c740
    · exact c742) 34 w743 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c744 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w744 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c745 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w745 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c746 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w746 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c747 := close_window C [w746] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c746) 30 w747 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c748 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w748 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c749 := close_window C [w748] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c748) 40 w749 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c750 := close_window C [w749] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c749) 38 w750 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c751 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 29 w751 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c752 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 51 w752 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c753 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w753 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c754 := close_window C [w753] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c753) 37 w754 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c755 := close_window C [w752, w754] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c752
    · exact c754) 47 w755 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c756 := close_window C [w755] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c755) 42 w756 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c757 := close_window C [w756] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c756) 35 w757 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c758 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w758 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c759 := close_window C [w758] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c758) 37 w759 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c760 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w760 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c761 := close_window C [w757, w759, w760] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c757
    · exact c759
    · exact c760) 37 w761 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c762 := close_window C [w739, w743, w744, w745, w747, w750, w751, w761] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c739
    · exact c743
    · exact c744
    · exact c745
    · exact c747
    · exact c750
    · exact c751
    · exact c761) 48 w762 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c763 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w763 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c764 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w764 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c765 := close_window C [w763, w764] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c763
    · exact c764) 40 w765 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c766 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w766 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c767 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w767 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c768 := close_window C [w767] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c767) 41 w768 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c769 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w769 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c770 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w770 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c771 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w771 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c772 := close_window C [w770, w771] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c770
    · exact c771) 35 w772 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c773 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w773 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c774 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w774 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c775 := close_window C [w774] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c774) 38 w775 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c776 := close_window C [w775] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c775) 40 w776 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c777 := close_window C [w765, w766, w768, w769, w772, w773, w776] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c765
    · exact c766
    · exact c768
    · exact c769
    · exact c772
    · exact c773
    · exact c776) 55 w777 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c778 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w778 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c779 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 30 w779 (by change 1 ≤ 33554433; decide) (by decide +kernel)
  have c780 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w780 (by change 1 ≤ 2147483649; decide) (by decide +kernel)
  have c781 := close_window C [w780] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c780) 48 w781 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c782 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 26 w782 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c783 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w783 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c784 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w784 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c785 := close_window C [w781, w782, w783, w784] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c781
    · exact c782
    · exact c783
    · exact c784) 51 w785 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c786 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w786 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c787 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w787 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c788 := close_window C [w785, w786, w787] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c785
    · exact c786
    · exact c787) 53 w788 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c789 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 33 w789 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c790 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w790 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c791 := close_window C [w790] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c790) 34 w791 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c792 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w792 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c793 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w793 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c794 := close_window C [w793] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c793) 37 w794 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c795 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w795 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c796 := close_window C [w795] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c795) 54 w796 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c797 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w797 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c798 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 26 w798 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c799 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 36 w799 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c800 := close_window C [w797, w798, w799] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c797
    · exact c798
    · exact c799) 38 w800 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c801 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w801 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c802 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w802 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c803 := close_window C [w779, w788, w789, w791, w792, w794, w796, w800, w801, w802] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c779
    · exact c788
    · exact c789
    · exact c791
    · exact c792
    · exact c794
    · exact c796
    · exact c800
    · exact c801
    · exact c802) 42 w803 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c804 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w804 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c805 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 48 w805 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c806 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w806 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c807 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 28 w807 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c808 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w808 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c809 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 31 w809 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c810 := close_window C [w809] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c809) 42 w810 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c811 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 26 w811 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c812 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 34 w812 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c813 := close_window C [w810, w811, w812] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c810
    · exact c811
    · exact c812) 37 w813 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c814 := close_window C [w813] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c813) 42 w814 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c815 := close_window C [w734, w762, w777, w778, w803, w804, w805, w806, w807, w808, w814] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c734
    · exact c762
    · exact c777
    · exact c778
    · exact c803
    · exact c804
    · exact c805
    · exact c806
    · exact c807
    · exact c808
    · exact c814) 40 w815 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c816 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w816 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c817 := close_window C [w815, w816] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c815
    · exact c816) 33 w817 (by change 1 ≤ 2049; decide) (by decide +kernel)
  have c818 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 44 w818 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c819 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w819 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c820 := close_window C [w819] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c819) 37 w820 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c821 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w821 (by change 1 ≤ 4194305; decide) (by decide +kernel)
  have c822 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w822 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c823 := close_window C [w821, w822] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c821
    · exact c822) 41 w823 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c824 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w824 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c825 := close_window C [w818, w820, w823, w824] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c818
    · exact c820
    · exact c823
    · exact c824) 41 w825 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c826 := close_window C [w825] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c825) 42 w826 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c827 := close_window C [w826] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c826) 26 w827 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c828 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w828 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c829 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w829 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c830 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 41 w830 (by change 1 ≤ 1073741825; decide) (by decide +kernel)
  have c831 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w831 (by change 1 ≤ 134217729; decide) (by decide +kernel)
  have c832 := close_window C [w831] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c831) 28 w832 (by change 1 ≤ 67108865; decide) (by decide +kernel)
  have c833 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 39 w833 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c834 := close_window C [w833] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c833) 52 w834 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c835 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w835 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c836 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 28 w836 (by change 1 ≤ 536870913; decide) (by decide +kernel)
  have c837 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 26 w837 (by change 1 ≤ 268435457; decide) (by decide +kernel)
  have c838 := close_window C [w836, w837] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c836
    · exact c837) 56 w838 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c839 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 48 w839 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c840 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 28 w840 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c841 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w841 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c842 := close_window C [w830, w832, w834, w835, w838, w839, w840, w841] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c830
    · exact c832
    · exact c834
    · exact c835
    · exact c838
    · exact c839
    · exact c840
    · exact c841) 50 w842 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c843 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 54 w843 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c844 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w844 (by change 1 ≤ 2097153; decide) (by decide +kernel)
  have c845 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 51 w845 (by change 1 ≤ 16777217; decide) (by decide +kernel)
  have c846 := close_window C [w845] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c845) 53 w846 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c847 := close_window C [w842, w843, w844, w846] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c842
    · exact c843
    · exact c844
    · exact c846) 55 w847 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c848 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 70 w848 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c849 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 45 w849 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c850 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w850 (by change 1 ≤ 524289; decide) (by decide +kernel)
  have c851 := close_window C [w849, w850] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c849
    · exact c850) 23 w851 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c852 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w852 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c853 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 32 w853 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c854 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 42 w854 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c855 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 26 w855 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c856 := close_window C [w854, w855] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c854
    · exact c855) 46 w856 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c857 := close_window C [w829, w847, w848, w851, w852, w853, w856] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c829
    · exact c847
    · exact c848
    · exact c851
    · exact c852
    · exact c853
    · exact c856) 55 w857 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c858 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 53 w858 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c859 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 43 w859 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c860 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 59 w860 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c861 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 21 w861 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c862 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 51 w862 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c863 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 45 w863 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c864 := close_window C [w863] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c863) 41 w864 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c865 := close_window C [w862, w864] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c862
    · exact c864) 34 w865 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c866 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w866 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c867 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 49 w867 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c868 := close_window C [w867] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c867) 25 w868 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c869 := close_window C [w868] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c868) 21 w869 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c870 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w870 (by change 1 ≤ 65537; decide) (by decide +kernel)
  have c871 := close_window C [w858, w859, w860, w861, w865, w866, w869, w870] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c858
    · exact c859
    · exact c860
    · exact c861
    · exact c865
    · exact c866
    · exact c869
    · exact c870) 30 w871 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c872 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 40 w872 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c873 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 25 w873 (by change 1 ≤ 1048577; decide) (by decide +kernel)
  have c874 := close_window C [w872, w873] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c872
    · exact c873) 46 w874 (by change 1 ≤ 32769; decide) (by decide +kernel)
  have c875 := close_window C [w874] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c874) 40 w875 (by change 1 ≤ 4097; decide) (by decide +kernel)
  have c876 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w876 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c877 := close_window C [w828, w857, w871, w875, w876] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c828
    · exact c857
    · exact c871
    · exact c875
    · exact c876) 34 w877 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c878 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 38 w878 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c879 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 35 w879 (by change 1 ≤ 8388609; decide) (by decide +kernel)
  have c880 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 37 w880 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c881 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 28 w881 (by change 1 ≤ 262145; decide) (by decide +kernel)
  have c882 := close_window C [w881] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c881) 22 w882 (by change 1 ≤ 131073; decide) (by decide +kernel)
  have c883 := close_window C [w882] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c882) 24 w883 (by change 1 ≤ 16385; decide) (by decide +kernel)
  have c884 := close_window C [w878, w879, w880, w883] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c878
    · exact c879
    · exact c880
    · exact c883) 38 w884 (by change 1 ≤ 8193; decide) (by decide +kernel)
  have c885 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 22 w885 (by change 1 ≤ 2049; decide) (by decide +kernel)
  have c886 := close_window C [w884, w885] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact c884
    · exact c885) 31 w886 (by change 1 ≤ 1025; decide) (by decide +kernel)
  have c887 := close_window C [w827, w877, w886] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c827
    · exact c877
    · exact c886) 48 w887 (by change 1 ≤ 257; decide) (by decide +kernel)
  have c888 := close_window C [w733, w817, w887] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact c733
    · exact c817
    · exact c887) 36 w888 (by change 1 ≤ 129; decide) (by decide +kernel)
  have c889 := close_window C [w635, w636, w705, w888] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact c635
    · exact c636
    · exact c705
    · exact c888) 26 w889 (by change 1 ≤ 65; decide) (by decide +kernel)
  have c890 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 24 w890 (by change 1 ≤ 65; decide) (by decide +kernel)
  have c891 := close_window C [w309, w316, w330, w336, w337, w338, w367, w510, w889, w890] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c309
    · exact c316
    · exact c330
    · exact c336
    · exact c337
    · exact c338
    · exact c367
    · exact c510
    · exact c889
    · exact c890) 34 w891 (by change 1 ≤ 33; decide) (by decide +kernel)
  have c892 := close_window C [] (fun _ h => False.elim (List.not_mem_nil h)) 27 w892 (by change 1 ≤ 33; decide) (by decide +kernel)
  have c893 := close_window C [w11, w292, w302, w891, w892] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact c11
    · exact c292
    · exact c302
    · exact c891
    · exact c892) 25 w893 (by change 1 ≤ 9; decide) (by decide +kernel)
  have c894 := close_window C [w893] (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    exact c893) 5 w894 (by change 1 ≤ 3; decide) (by decide +kernel)
  exact c894

-- Section 9. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2.H1 := by
  refine ⟨63, ?_⟩
  intro n h hS he hcls h5 h7 h13 _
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
  have h5P' : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) := by
    simp [Nat.mem_primeFactors, h5, hn0, show Nat.Prime 5 by norm_num]
  have h7P' : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) := by
    simp [Nat.mem_primeFactors, h7, hn0, show Nat.Prime 7 by norm_num]
  have h13P' : 13 ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) := by
    simp [Nat.mem_primeFactors, h13, hn0, show Nat.Prime 13 by norm_num]
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h5P' h7P' h13P'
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
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z3_e7_even_with_5_7_13

theorem solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2.H1 :=
  OMA.P_Erdos1052_z3_e7_even_with_5_7_13.step_proof
end ChildH1

namespace ChildH2
theorem solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2.H2 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2.low_valuation_bound
end ChildH2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.H1 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R2.main ChildH1.solution ChildH2.solution
