import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2

/-!
The balance with ternary valuation four has no solution with d at least 19.

Step H1 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R2` asks for a bound `L`
on the odd numbers `d ≥ 13`, all of whose prime factors are `1` modulo `3`, for which a set `T` of primes above
`3` that avoids `7, 17, 67, 83, 331, 661` satisfies
`(2 ^ d + 1) * ∏ (r + 1) = 2 ^ (d - 6) * 3 ^ 4 * ∏ r`.
The bound `L = 13` works, and it is sharp: `d = 13`, `T = {5, 19, 683, 2731}` is a solution.

Proof. The conditions on `d` leave `d = 13` or `d ≥ 19`. Let `d ≥ 19`. The balance says that every prime
`c > 3` that divides some `r + 1` is in `T`, divides only this `r + 1` and divides it once (`facts` of the
reduction `...R1.H2.R1.H1.R1`), that the sum of the `v_3 (r + 1)` over `T` is at most `3` (a 3-adic ledger),
and that the sum of the `v_2 (r + 1)` over `T` is exactly `d - 6` (a 2-adic count). In rational form the
balance is `(1 + 2 ^ (-d)) * ∏ (1 + 1 / r) = 81 / 64`.

Then a certified frontier search. The state `St T d X N b m` says: the members of the list `X` are in `T`,
every member of `T` below `N` is in `X`, the members of `T` outside `X` have at most `b` units of the 3-adic
ledger left, and `m` plus the sum of the `v_2 (r + 1)` over the members outside `X` is at most `d`; in
particular `m ≤ d`. The least member `p` of `T` outside `X` has all its children below `N`, so it is
`2 ^ i * 3 ^ j * e - 1` with `j ≤ b` and `e` a product of distinct open members of `X` (members that divide no
`x + 1` with `x` in `X`). A state dies when the weight of `X` is already at least `81 / 64` (`up_kill`), or when
the weight of `X`, times `1 + 2 ^ (-max m 19)`, times the largest possible weight of everything above `N`, is
below `81 / 64` (`low_kill`: the unknown primes lie on disjoint Graham paths that start above an open member
of `X`, at one of at most `b` primes `2 ^ k * 3 ^ j - 1` with `j ≥ 1`, or at a Mersenne prime). The count `m` is
what makes the search end: `d` is not known, so the factor `1 + 2 ^ (-d)` is only known to lie in
`(1, 1 + 2 ^ (-m)]`, and `m` grows by `v_2 (y + 1)` with every prime `y` that enters `X`. Without it every state
whose weight lies in a fixed window stays alive for ever.

The search is run by the kernel, so its functions are written for the kernel: recursors, binary operations on
numerals, small bodies. Its state does not contain `X`, only the open members `O`, the families `F` (the
numbers `3 ^ j * e` up to `2 ^ 52`), the two products `S = ∏ (x + 1)` and `Pi = ∏ x`, the scan position `lo`
(the `N` above), the end `hi` of the current window, `b`, `m` and the live candidates `l` of the window. The
tree of the search is cut into chunks; a chunk is evaluated with the roots of its sub-chunks as an oracle.

Credit. The frontier search with the kills `up_kill` and `low_kill` is due to @aroth01 (merged proof of the
step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2`), in the form with a 3-adic ledger
that was used for the step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1.R1.H4`; the proofs of
`up_kill`, `low_kill`, `balance_q`, `weight_list`, `final_ineq`, `pow_window`, `dvd_of_primes` and the core of
`cand_mem` are taken from there, adapted to the constants `K`, `K'` of the balance. New here: the 2-adic count
`m` in the state and in `low_kill`, the search without the list of members (families, scan position, arbitrary
windows), the oracle for cutting the tree, and the application to this balance. The base lemmas (`facts`,
`path_bound`, `tail_bound`, `exists_child`, ...) are those of reduction `...R1.H2.R1.H1.R1` by @adammcarter.
-/

namespace S19E1052Fr

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime)

-- Section 1. The checks, as functions that the kernel evaluates cheaply (recursors and binary operations on
-- numerals; small bodies, so that little is copied at each step).

/-- The odd primes below 1000. -/
def PL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

/-- The product of the odd primes below 1000. -/
def PR : ℕ := 9795170322499541715631254099103190523061986195294684111941302664484333158189935330925975824394741160798114779557718009574594764862607633364146141495426324511681365696202008969571005479130696817479735741878598360836121705033559258113830566567596244424494957446078594154339948437568719759669451984047452774875193203553016918293330341769600505817958950019952247532601649874771492996567334907402659237040290603945562955

/-- `powModF v f b e` is `b ^ e % v` when `e < 256 ^ f`. -/
noncomputable def powModF (v : ℕ) (f b e : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => Nat.mod 1 v)
    (fun _ ih e => Nat.mod (Nat.mul (Nat.pow (ih (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v) f e

/-- Membership in a list, as a computation on numerals. -/
noncomputable def memF (v : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => cond (Nat.beq v x) true ih) l

/-- The number `v` has a proper divisor in the list `L`. -/
noncomputable def compL (v : ℕ) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q _ ih => cond (Nat.beq (Nat.mod v q) 0) (cond (Nat.blt q v) true ih) ih) L

/-- Fermat's test to the base 3 fails for the number `v` below `2 ^ 64`. -/
noncomputable def fermatF (v : ℕ) : Bool :=
  cond (Nat.blt v 18446744073709551616) (cond (Nat.beq (powModF v 8 3 (Nat.pred v)) 1) false true) false

/-- A certificate that the number `v` is not prime. -/
noncomputable def compF (v : ℕ) : Bool :=
  cond (Nat.ble v 997) (compL v [3, 5, 7, 11, 13, 17, 19, 23, 29, 31])
    (cond (Nat.beq (Nat.gcd v PR) 1) (fermatF v) true)

/-- A candidate that needs no attention: certainly not prime, or one of the excluded primes. -/
noncomputable def deadF (v : ℕ) : Bool :=
  cond (compF v) true (cond (Nat.ble v 661) (memF v [3, 7, 17, 67, 83, 331, 661]) false)

/-- The least `2 ^ i * w` with `i ≥ 1` above `lo` (when `0 < w`). -/
noncomputable def tOf (lo w : ℕ) : ℕ :=
  Nat.mul (Nat.pow 2 (Nat.succ (Nat.log2 (Nat.div lo w)))) w

/-- One family: its candidate `t - 1` is kept when `lo < t < 2 * lo` and the candidate is not dead. -/
noncomputable def liveT (lo t : ℕ) (ih : List ℕ) : List ℕ :=
  cond (Nat.blt lo t) (cond (Nat.blt t (Nat.mul 2 lo)) (cond (deadF (Nat.pred t)) ih (Nat.pred t :: ih)) ih) ih

/-- The candidates `2 ^ i * w - 1` in `[lo, 2 * lo - 1)` with `w` in `F` that are not dead. -/
noncomputable def liveC (lo : ℕ) (F : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) []
    (fun w _ ih => cond (Nat.ble w lo) (liveT lo (tOf lo w) ih) ih) F

/-- The least member of a list, if any. -/
noncomputable def minF (l : List ℕ) : Option ℕ :=
  List.rec (motive := fun _ => Option ℕ) none
    (fun v _ ih => Option.rec (motive := fun _ => Option ℕ) (some v)
      (fun u => some (cond (Nat.ble v u) v u)) ih) l

/-- The list without the number `y`. -/
noncomputable def remF (y : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun v _ ih => cond (Nat.beq v y) ih (v :: ih)) l

/-- The open members that do not divide `y1`. -/
noncomputable def keepO (y1 : ℕ) (O : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun c _ ih => cond (Nat.beq (Nat.mod y1 c) 0) ih (c :: ih)) O

/-- The product of the open members that divide `y1`. -/
noncomputable def closedG (y1 : ℕ) (O : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun c _ ih => cond (Nat.beq (Nat.mod y1 c) 0) (Nat.mul c ih) ih) O

/-- One family `w` that stays: it is followed by `y * w` when this is at most `2 ^ 52`. -/
noncomputable def famK (yw w : ℕ) (ih : List ℕ) : List ℕ :=
  cond (Nat.ble yw 4503599627370496) (w :: yw :: ih) (w :: ih)

/-- One family `w`: it stays when it is coprime to `G` and not divisible by `t3`. -/
noncomputable def famT (y G t3 w : ℕ) (ih : List ℕ) : List ℕ :=
  cond (Nat.beq (Nat.gcd w G) 1) (cond (Nat.beq (Nat.mod w t3) 0) ih (famK (Nat.mul y w) w ih)) ih

/-- The families after `y` has entered: those coprime to `G` and not divisible by `t3`, and their multiples
by `y` up to `2 ^ 52`. -/
noncomputable def famUpd (y G t3 : ℕ) (F : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun w _ ih => famT y G t3 w ih) F

/-- The length of a list. -/
noncomputable def lenF (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

/-- A lower bound for the exponent of `2` in `t` (exact up to 64). -/
noncomputable def v2F (t : ℕ) : ℕ := Nat.log2 (Nat.gcd t 18446744073709551616)

/-- A lower bound for the exponent of `3` in `t` (exact up to 3). -/
noncomputable def v3F (t : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod t 27) 0) 3 (cond (Nat.beq (Nat.mod t 9) 0) 2 (cond (Nat.beq (Nat.mod t 3) 0) 1 0))

/-- The weight of the known members alone is already too large. -/
noncomputable def upF (K K' Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 K) Pi) (Nat.mul K' S)

/-- The comparison of `lowF`, with `p2 = 2 ^ max m m0` and `E` the number of open members plus the ledger. -/
noncomputable def lowG (K K' S Pi N E p2 : ℕ) : Bool :=
  Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.succ p2) K') S) (Nat.pow (Nat.succ N) (Nat.succ E)))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p2) K) Pi) (Nat.pow (Nat.pred N) E)) (Nat.sub N 3))

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
noncomputable def lowF (K K' m0 nO S Pi N b m : ℕ) : Bool :=
  cond (Nat.ble 5 N) (lowG K K' S Pi N (Nat.add nO b) (Nat.pow 2 (cond (Nat.ble m m0) m0 m))) false

/-- Equality of two lists of numbers, as a computation on numerals. -/
noncomputable def eqF (s : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun t => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) t)
    (fun a _ ih t => List.rec (motive := fun _ => Bool) false (fun b t' _ => cond (Nat.beq a b) (ih t') false) t) s

/-- The lists of a listed state are those of the current state. -/
noncomputable def inChL (s : List ℕ × List ℕ × List ℕ) (O F l : List ℕ) : Bool :=
  cond (eqF s.1 O) (cond (eqF s.2.1 F) (eqF s.2.2 l) false) false

/-- The numbers of a listed state are those of the current state. A state is `(lo, hi, b, m, S, Pi, O, F, l)`. -/
noncomputable def inChN (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) (S Pi lo hi b m : ℕ) : Bool :=
  cond (Nat.beq s.1 lo) (cond (Nat.beq s.2.1 hi) (cond (Nat.beq s.2.2.1 b) (cond (Nat.beq s.2.2.2.1 m)
    (cond (Nat.beq s.2.2.2.2.1 S) (Nat.beq s.2.2.2.2.2.1 Pi) false) false) false) false) false

/-- The state is one of the listed states. -/
noncomputable def inChF (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ))
    (O F : List ℕ) (S Pi lo hi b m : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun s _ ih => cond (inChN s S Pi lo hi b m) (cond (inChL s.2.2.2.2.2.2 O F l) true ih) ih) Ch

/-- The branch in which `y` is a member: the last step, with the new families `F'`. -/
noncomputable def inB3 (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F' : List ℕ) (S Pi m y y1 b' : ℕ) : Bool :=
  ih (y :: keepO y1 O) F' (Nat.mul y1 S) (Nat.mul y Pi) y1 (Nat.succ (Nat.mul 2 y)) b' (Nat.add m (v2F y1))
    (liveC y1 F')

/-- The branch in which `y` is a member, with `y1 = y + 1` and the new ledger `b'`. -/
noncomputable def inB2 (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F : List ℕ) (S Pi m y y1 b' : ℕ) : Bool :=
  inB3 ih O (famUpd y (closedG y1 O) (Nat.pow 3 (Nat.succ b')) F) S Pi m y y1 b'

/-- The two branches for the least live candidate `y`. -/
noncomputable def splitB (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F : List ℕ) (S Pi hi b m : ℕ) (l : List ℕ) (y y1 : ℕ) : Bool :=
  cond (inB2 ih O F S Pi m y y1 (Nat.sub b (v3F y1))) (ih O F S Pi y1 hi b m (remF y l)) false

/-- The step of the search after the three kills: a new window, or the two branches. -/
noncomputable def stepB (ih : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (O F : List ℕ) (S Pi hi b m : ℕ) (l : List ℕ) : Bool :=
  cond (Nat.ble hi 4503599627370496)
    (Option.rec (motive := fun _ => Bool)
      (ih O F S Pi hi (Nat.pred (Nat.mul 2 hi)) b m (liveC hi F))
      (fun y => splitB ih O F S Pi hi b m l y (Nat.succ y)) (minF l))
    false

/-- The search with fuel `f` from the state `(O, F, S, Pi, lo, hi, b, m, l)`. `O` holds the open members,
`F` the families `3 ^ j * e` up to `2 ^ 52`, `S` and `Pi` the products of the `x + 1` and of the known members
`x`, `lo` is the scan position, `hi` the end of the current window, `l` the live candidates of the window that
are still to be looked at. A state listed in `Ch` is accepted without search. -/
noncomputable def searchF (K K' m0 : ℕ) (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ))
    (f : ℕ) : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool)
    (fun _ _ _ _ _ _ _ _ _ => false)
    (fun _ ih O F S Pi lo hi b m l =>
      cond (inChF Ch O F S Pi lo hi b m l) true
        (cond (upF K K' Pi S) true
          (cond (lowF K K' m0 (lenF O) S Pi lo b m) true (stepB ih O F S Pi hi b m l)))) f

-- Section 2. What the functions of Section 1 compute.

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [h]
  exact Nat.beq_refl b

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem cond_tt {c a b : Bool} (h : cond c a b = true) : (c = true ∧ a = true) ∨ (c = false ∧ b = true) := by
  cases c
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

theorem cond_ff {c a : Bool} (h : cond c a false = true) : c = true ∧ a = true := by
  cases c
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

theorem powModF_succ (v f b e : ℕ) :
    powModF v (f + 1) b e = (powModF v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl

theorem powModF_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powModF v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powModF_succ, powModF_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem memF_iff (v : ℕ) : ∀ l : List ℕ, memF v l = true ↔ v ∈ l
  | [] => ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h List.not_mem_nil⟩
  | x :: t => by
    have ih := memF_iff v t
    show cond (Nat.beq v x) true (memF v t) = true ↔ v ∈ x :: t
    rw [List.mem_cons]
    cases hb : Nat.beq v x
    · show memF v t = true ↔ _
      rw [ih]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · rw [beq_of_eq h] at hb
          exact absurd hb.symm Bool.false_ne_true
        · exact h
    · exact ⟨fun _ => Or.inl (Nat.eq_of_beq_eq_true hb), fun _ => rfl⟩

theorem compL_prime {p : ℕ} (hp : p.Prime) : ∀ L : List ℕ, (∀ q ∈ L, 1 < q) → compL p L = false
  | [], _ => rfl
  | q :: t, hL => by
    have ih := compL_prime hp t (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    show cond (Nat.beq (Nat.mod p q) 0) (cond (Nat.blt q p) true (compL p t)) (compL p t) = false
    rw [ih]
    cases hb : Nat.beq (Nat.mod p q) 0
    · rfl
    · have hq1 : 1 < q := hL q List.mem_cons_self
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
      have hqp : q = p := by
        rcases (Nat.dvd_prime hp).mp hdvd with h | h
        · omega
        · exact h
      have hbl : Nat.blt q p = false := by
        cases h : Nat.blt q p
        · rfl
        · rw [Nat.blt_eq] at h
          omega
      show cond (Nat.blt q p) true false = false
      rw [hbl]
      rfl

theorem PR_eq : PR = PL.prod := by
  decide +kernel

theorem PL_le : ∀ q ∈ PL, q ≤ 997 := by
  decide +kernel

theorem PL_pos : ∀ q ∈ PL, 0 < q := by
  decide +kernel

theorem not_compF {p : ℕ} (hp : p.Prime) : compF p = false := by
  show cond (Nat.ble p 997) (compL p [3, 5, 7, 11, 13, 17, 19, 23, 29, 31])
    (cond (Nat.beq (Nat.gcd p PR) 1) (fermatF p) true) = false
  cases hle : Nat.ble p 997
  · have hgt : 997 < p := by
      by_contra hc
      have hb : Nat.ble p 997 = true := Nat.ble_eq_true_of_le (by omega)
      rw [hb] at hle
      exact absurd hle.symm Bool.false_ne_true
    have hcop : Nat.gcd p PR = 1 := by
      have hc : Nat.Coprime p PR := by
        rw [Nat.Prime.coprime_iff_not_dvd hp, PR_eq]
        intro hd
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
        have h1 := Nat.le_of_dvd (PL_pos q hq) hpq
        have h2 := PL_le q hq
        omega
      exact hc
    show cond (Nat.beq (Nat.gcd p PR) 1) (fermatF p) true = false
    rw [beq_of_eq hcop]
    show cond (Nat.blt p 18446744073709551616) (cond (Nat.beq (powModF p 8 3 (Nat.pred p)) 1) false true)
      false = false
    cases hlt : Nat.blt p 18446744073709551616
    · rfl
    · have hlt' : p < 18446744073709551616 := by
        rw [Nat.blt_eq] at hlt
        exact hlt
      have hfuel : p - 1 < 256 ^ 8 := by
        have e : (256 : ℕ) ^ 8 = 18446744073709551616 := by norm_num
        rw [e]
        omega
      have hfer : 3 ^ (p - 1) % p = 1 := by
        have hcop3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
        have h := Nat.ModEq.pow_totient hcop3
        rw [Nat.totient_prime hp] at h
        have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
        have h' : 3 ^ (p - 1) % p = 1 % p := h
        rw [h', h1]
      have hpm : powModF p 8 3 (Nat.pred p) = 1 := by
        show powModF p 8 3 (p - 1) = 1
        rw [powModF_eq p 8 3 (p - 1) hfuel, hfer]
      show cond (Nat.beq (powModF p 8 3 (Nat.pred p)) 1) false true = false
      rw [hpm]
      rfl
  · show compL p [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] = false
    exact compL_prime hp _ (by decide)

theorem not_deadF {p : ℕ} (hp : p.Prime) (hY : p ∉ ([3, 7, 17, 67, 83, 331, 661] : List ℕ)) :
    deadF p = false := by
  show cond (compF p) true (cond (Nat.ble p 661) (memF p [3, 7, 17, 67, 83, 331, 661]) false) = false
  rw [not_compF hp]
  have hm : memF p [3, 7, 17, 67, 83, 331, 661] = false := by
    cases h : memF p [3, 7, 17, 67, 83, 331, 661]
    · rfl
    · exact absurd ((memF_iff p _).mp h) hY
  show cond (Nat.ble p 661) (memF p [3, 7, 17, 67, 83, 331, 661]) false = false
  rw [hm]
  cases Nat.ble p 661 <;> rfl

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

theorem tOf_eq {lo w i t : ℕ} (hw : 0 < w) (hwN : w ≤ lo) (ht : t = 2 ^ i * w) (h1 : lo < t) (h2 : t < 2 * lo) :
    tOf lo w = t :=
  pow_window hw hwN ht h1 h2

theorem liveT_sub {lo t v : ℕ} {ih : List ℕ} (h : v ∈ liveT lo t ih) :
    v ∈ ih ∨ (v = Nat.pred t ∧ lo < t ∧ t < 2 * lo) := by
  unfold liveT at h
  cases h1 : Nat.blt lo t
  · rw [h1] at h
    exact Or.inl h
  · rw [h1] at h
    cases h2 : Nat.blt t (Nat.mul 2 lo)
    · rw [h2] at h
      exact Or.inl h
    · rw [h2] at h
      cases h3 : deadF (Nat.pred t)
      · rw [h3] at h
        rcases List.mem_cons.mp h with h | h
        · rw [Nat.blt_eq] at h1 h2
          exact Or.inr ⟨h, h1, h2⟩
        · exact Or.inl h
      · rw [h3] at h
        exact Or.inl h

theorem liveT_mem {lo t : ℕ} {ih : List ℕ} (h1 : lo < t) (h2 : t < 2 * lo) (h3 : deadF (Nat.pred t) = false) :
    Nat.pred t ∈ liveT lo t ih := by
  have e1 : Nat.blt lo t = true := by
    rw [Nat.blt_eq]
    exact h1
  have e2 : Nat.blt t (Nat.mul 2 lo) = true := by
    rw [Nat.blt_eq]
    exact h2
  unfold liveT
  rw [e1, e2, h3]
  exact List.mem_cons_self

theorem liveT_mono {lo t v : ℕ} {ih : List ℕ} (h : v ∈ ih) : v ∈ liveT lo t ih := by
  unfold liveT
  cases Nat.blt lo t
  · exact h
  · cases Nat.blt t (Nat.mul 2 lo)
    · exact h
    · cases deadF (Nat.pred t)
      · exact List.mem_cons_of_mem _ h
      · exact h

theorem liveC_cons (lo w : ℕ) (t : List ℕ) :
    liveC lo (w :: t) = cond (Nat.ble w lo) (liveT lo (tOf lo w) (liveC lo t)) (liveC lo t) := rfl

theorem liveC_mem {lo : ℕ} : ∀ (F : List ℕ) {w : ℕ}, w ∈ F → w ≤ lo → lo < tOf lo w → tOf lo w < 2 * lo →
    deadF (Nat.pred (tOf lo w)) = false → Nat.pred (tOf lo w) ∈ liveC lo F
  | [], _, h, _, _, _, _ => absurd h List.not_mem_nil
  | x :: t, w, h, hw, h1, h2, h3 => by
    rw [liveC_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h, Nat.ble_eq_true_of_le hw]
      exact liveT_mem h1 h2 h3
    · have ih := liveC_mem t h hw h1 h2 h3
      cases Nat.ble x lo
      · exact ih
      · exact liveT_mono ih

theorem liveC_sub {lo : ℕ} : ∀ (F : List ℕ) {v : ℕ}, v ∈ liveC lo F → lo ≤ v ∧ v + 1 < 2 * lo
  | [], _, h => absurd h List.not_mem_nil
  | x :: t, v, h => by
    rw [liveC_cons] at h
    cases hx : Nat.ble x lo
    · rw [hx] at h
      exact liveC_sub t h
    · rw [hx] at h
      rcases liveT_sub h with h | ⟨hv, h1, h2⟩
      · exact liveC_sub t h
      · rw [hv, Nat.pred_eq_sub_one]
        omega

theorem minF_cons (v : ℕ) (t : List ℕ) : minF (v :: t) =
    Option.rec (motive := fun _ => Option ℕ) (some v) (fun u => some (cond (Nat.ble v u) v u)) (minF t) := rfl

theorem minF_none : ∀ l : List ℕ, minF l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    rw [minF_cons] at h
    cases hm : minF t with
    | none =>
      rw [hm] at h
      have h' : some v = none := h
      exact absurd h' (by simp)
    | some u =>
      rw [hm] at h
      have h' : some (cond (Nat.ble v u) v u) = none := h
      exact absurd h' (by simp)

theorem minF_some : ∀ (l : List ℕ) (y : ℕ), minF l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by
    have h' : (none : Option ℕ) = some y := h
    exact absurd h' (by simp)
  | v :: t, y, h => by
    rw [minF_cons] at h
    cases hm : minF t with
    | none =>
      rw [hm] at h
      have ht := minF_none t hm
      have e : v = y := Option.some.inj h
      rw [← e, ht]
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    | some u =>
      rw [hm] at h
      obtain ⟨hut, hmin⟩ := minF_some t u hm
      have e : cond (Nat.ble v u) v u = y := Option.some.inj h
      cases hb : Nat.ble v u
      · rw [hb] at e
        have e' : u = y := e
        have huv : ¬ v ≤ u := fun hle => by
          rw [Nat.ble_eq_true_of_le hle] at hb
          exact absurd hb Bool.false_ne_true.symm
        rw [← e']
        refine ⟨List.mem_cons_of_mem _ hut, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with h1 | h1
        · omega
        · exact hmin w h1
      · rw [hb] at e
        have e' : v = y := e
        have hvu : v ≤ u := Nat.le_of_ble_eq_true hb
        rw [← e']
        refine ⟨List.mem_cons_self, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with h1 | h1
        · omega
        · exact hvu.trans (hmin w h1)

theorem remF_cons (y v : ℕ) (t : List ℕ) :
    remF y (v :: t) = cond (Nat.beq v y) (remF y t) (v :: remF y t) := rfl

theorem mem_remF {y : ℕ} : ∀ (l : List ℕ) {v : ℕ}, v ∈ l → v ≠ y → v ∈ remF y l
  | [], _, h, _ => absurd h List.not_mem_nil
  | x :: t, v, h, hne => by
    rw [remF_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h, beq_false_of_ne hne]
      exact List.mem_cons_self
    · have ih := mem_remF t h hne
      cases Nat.beq x y
      · exact List.mem_cons_of_mem _ ih
      · exact ih

theorem remF_sub {y : ℕ} : ∀ (l : List ℕ) {v : ℕ}, v ∈ remF y l → v ∈ l ∧ v ≠ y
  | [], _, h => absurd h List.not_mem_nil
  | x :: t, v, h => by
    rw [remF_cons] at h
    cases hb : Nat.beq x y
    · rw [hb] at h
      rcases List.mem_cons.mp h with h | h
      · refine ⟨by rw [h]; exact List.mem_cons_self, fun e => ?_⟩
        rw [← h, e, Nat.beq_refl] at hb
        exact absurd hb Bool.false_ne_true.symm
      · exact ⟨List.mem_cons_of_mem _ (remF_sub t h).1, (remF_sub t h).2⟩
    · rw [hb] at h
      exact ⟨List.mem_cons_of_mem _ (remF_sub t h).1, (remF_sub t h).2⟩

theorem keepO_eq (y1 : ℕ) : ∀ O : List ℕ, keepO y1 O = O.filter (fun c => (y1 % c != 0))
  | [] => rfl
  | c :: t => by
    show cond (Nat.beq (Nat.mod y1 c) 0) (keepO y1 t) (c :: keepO y1 t) = _
    rw [keepO_eq y1 t, List.filter_cons]
    cases hb : Nat.beq (Nat.mod y1 c) 0
    · have hne : (y1 % c != 0) = true := by
        rw [bne_iff_ne]
        intro h0
        rw [beq_of_eq (show Nat.mod y1 c = 0 from h0)] at hb
        exact absurd hb Bool.false_ne_true.symm
      rw [if_pos hne]
      rfl
    · have h0 : y1 % c = 0 := Nat.eq_of_beq_eq_true hb
      have hne : ¬ ((y1 % c != 0) = true) := by
        rw [bne_iff_ne]
        exact fun h => h h0
      rw [if_neg hne]
      rfl

theorem closedG_dvd {y1 c : ℕ} (hc : c.Prime) : ∀ O : List ℕ, (∀ x ∈ O, x.Prime) → c ∣ closedG y1 O →
    c ∈ O ∧ c ∣ y1
  | [], _, h => absurd (show c ∣ 1 from h) hc.not_dvd_one
  | x :: t, hO, h => by
    have hx : x.Prime := hO x List.mem_cons_self
    have ht : ∀ z ∈ t, z.Prime := fun z hz => hO z (List.mem_cons_of_mem _ hz)
    have h' : c ∣ cond (Nat.beq (Nat.mod y1 x) 0) (Nat.mul x (closedG y1 t)) (closedG y1 t) := h
    cases hb : Nat.beq (Nat.mod y1 x) 0
    · rw [hb] at h'
      obtain ⟨h1, h2⟩ := closedG_dvd hc t ht h'
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rw [hb] at h'
      have hx0 : y1 % x = 0 := Nat.eq_of_beq_eq_true hb
      rcases (Nat.Prime.dvd_mul hc).mp (show c ∣ x * closedG y1 t from h') with h1 | h1
      · have e := (Nat.prime_dvd_prime_iff_eq hc hx).mp h1
        rw [e]
        exact ⟨List.mem_cons_self, Nat.dvd_of_mod_eq_zero hx0⟩
      · obtain ⟨h2, h3⟩ := closedG_dvd hc t ht h1
        exact ⟨List.mem_cons_of_mem _ h2, h3⟩

theorem famT_mono {y G t3 w v : ℕ} {ih : List ℕ} (h : v ∈ ih) : v ∈ famT y G t3 w ih := by
  unfold famT
  cases Nat.beq (Nat.gcd w G) 1
  · exact h
  · cases Nat.beq (Nat.mod w t3) 0
    · unfold famK
      cases Nat.ble (Nat.mul y w) 4503599627370496
      · exact List.mem_cons_of_mem _ h
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · exact h

theorem famT_mem {y G t3 w : ℕ} {ih : List ℕ} (h1 : Nat.gcd w G = 1) (h2 : w % t3 ≠ 0) :
    w ∈ famT y G t3 w ih ∧ (y * w ≤ 4503599627370496 → y * w ∈ famT y G t3 w ih) := by
  unfold famT
  rw [beq_of_eq h1, beq_false_of_ne (show Nat.mod w t3 ≠ 0 from h2)]
  unfold famK
  cases hb : Nat.ble (Nat.mul y w) 4503599627370496
  · refine ⟨List.mem_cons_self, fun hle => ?_⟩
    have hb' : Nat.ble (Nat.mul y w) 4503599627370496 = true := Nat.ble_eq_true_of_le hle
    rw [hb'] at hb
    exact absurd hb Bool.false_ne_true.symm
  · exact ⟨List.mem_cons_self, fun _ => List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem famUpd_cons (y G t3 w : ℕ) (t : List ℕ) :
    famUpd y G t3 (w :: t) = famT y G t3 w (famUpd y G t3 t) := rfl

theorem famUpd_mem {y G t3 : ℕ} : ∀ (F : List ℕ) {w : ℕ}, w ∈ F → Nat.gcd w G = 1 → w % t3 ≠ 0 →
    w ∈ famUpd y G t3 F ∧ (y * w ≤ 4503599627370496 → y * w ∈ famUpd y G t3 F)
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | x :: t, w, h, h1, h2 => by
    rw [famUpd_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [← h]
      exact famT_mem h1 h2
    · obtain ⟨a, b⟩ := famUpd_mem t h h1 h2
      exact ⟨famT_mono a, fun hle => famT_mono (b hle)⟩

theorem lenF_eq : ∀ l : List ℕ, lenF l = l.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (lenF_eq t)

theorem v2F_le {t : ℕ} (ht : t ≠ 0) : v2F t ≤ t.factorization 2 := by
  have hg : Nat.gcd t 18446744073709551616 ∣ 2 ^ 64 := by
    have e : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    rw [e]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg
  have hv : v2F t = k := by
    show Nat.log2 (Nat.gcd t 18446744073709551616) = k
    rw [hk, Nat.log2_two_pow]
  rw [hv]
  refine (Nat.prime_two.pow_dvd_iff_le_factorization ht).mp ?_
  rw [← hk]
  exact Nat.gcd_dvd_left _ _

theorem v3F_le {t : ℕ} (ht : t ≠ 0) : v3F t ≤ t.factorization 3 := by
  have key : ∀ k : ℕ, 3 ^ k ∣ t → k ≤ t.factorization 3 := fun k h =>
    (Nat.prime_three.pow_dvd_iff_le_factorization ht).mp h
  show cond (Nat.beq (Nat.mod t 27) 0) 3 (cond (Nat.beq (Nat.mod t 9) 0) 2
    (cond (Nat.beq (Nat.mod t 3) 0) 1 0)) ≤ _
  cases h27 : Nat.beq (Nat.mod t 27) 0
  · cases h9 : Nat.beq (Nat.mod t 9) 0
    · cases h3 : Nat.beq (Nat.mod t 3) 0
      · exact Nat.zero_le _
      · have hd : 3 ∣ t := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3)
        exact key 1 (by rw [pow_one]; exact hd)
    · have hd : 9 ∣ t := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h9)
      exact key 2 (by rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact hd)
  · have hd : 27 ∣ t := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h27)
    exact key 3 (by rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact hd)

theorem eqF_eq : ∀ (s t : List ℕ), eqF s t = true → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | a :: s, b :: t, h => by
    have h' : cond (Nat.beq a b) (eqF s t) false = true := h
    obtain ⟨hb, hr⟩ := cond_ff h'
    rw [Nat.eq_of_beq_eq_true hb, eqF_eq s t hr]

theorem inChF_mem : ∀ (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ))
    {O F : List ℕ} {S Pi lo hi b m : ℕ} {l : List ℕ},
    inChF Ch O F S Pi lo hi b m l = true → (lo, hi, b, m, S, Pi, O, F, l) ∈ Ch
  | [], _, _, _, _, _, _, _, _, _, h => absurd h Bool.false_ne_true
  | (s1, s2, s3, s4, s5, s6, s7, s8, s9) :: t, O, F, S, Pi, lo, hi, b, m, l, h => by
    have h' : cond (inChN (s1, s2, s3, s4, s5, s6, s7, s8, s9) S Pi lo hi b m)
        (cond (inChL (s7, s8, s9) O F l) true (inChF t O F S Pi lo hi b m l))
        (inChF t O F S Pi lo hi b m l) = true := h
    rcases cond_tt h' with ⟨hn, h2⟩ | ⟨-, h2⟩
    · rcases cond_tt h2 with ⟨hl, -⟩ | ⟨-, h3⟩
      · have hn' : cond (Nat.beq s1 lo) (cond (Nat.beq s2 hi) (cond (Nat.beq s3 b) (cond (Nat.beq s4 m)
            (cond (Nat.beq s5 S) (Nat.beq s6 Pi) false) false) false) false) false = true := hn
        obtain ⟨e1, hn'⟩ := cond_ff hn'
        obtain ⟨e2, hn'⟩ := cond_ff hn'
        obtain ⟨e3, hn'⟩ := cond_ff hn'
        obtain ⟨e4, hn'⟩ := cond_ff hn'
        obtain ⟨e5, e6⟩ := cond_ff hn'
        have hl' : cond (eqF s7 O) (cond (eqF s8 F) (eqF s9 l) false) false = true := hl
        obtain ⟨f1, hl'⟩ := cond_ff hl'
        obtain ⟨f2, f3⟩ := cond_ff hl'
        rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2, Nat.eq_of_beq_eq_true e3,
          Nat.eq_of_beq_eq_true e4, Nat.eq_of_beq_eq_true e5, Nat.eq_of_beq_eq_true e6,
          eqF_eq _ _ f1, eqF_eq _ _ f2, eqF_eq _ _ f3]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (inChF_mem t h3)
    · exact List.mem_cons_of_mem _ (inChF_mem t h2)

theorem searchF_succ (K K' m0 : ℕ) (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ)) (f : ℕ)
    (O F : List ℕ) (S Pi lo hi b m : ℕ) (l : List ℕ) :
    searchF K K' m0 Ch (f + 1) O F S Pi lo hi b m l =
      cond (inChF Ch O F S Pi lo hi b m l) true
        (cond (upF K K' Pi S) true
          (cond (lowF K K' m0 (lenF O) S Pi lo b m) true
            (stepB (searchF K K' m0 Ch f) O F S Pi hi b m l))) := rfl

-- Section 3. The setting and the state of the search. The list `X` of the known members does not occur in
-- the functions of Section 1: it is only used in the proofs.

/-- The open members of `X`: those dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The weight of `X` alone is already too large. -/
def upOkA (K K' Pi S : ℕ) : Bool := Nat.ble (2 * K * Pi) (K' * S)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (K K' m0 : ℕ) (O : List ℕ) (S Pi N b m : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ (max m m0) + 1) * K' * S * (N + 1) ^ (O.length + b + 1))
      (2 * 2 ^ (max m m0) * K * Pi * (N - 1) ^ (O.length + b) * (N - 3))

/-- What is known about the set `P` of primes: the balance with exponent `d ≥ m0` and constants `K`, `K'`. -/
structure Ctx (P : Finset ℕ) (d K K' m0 : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ d + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (d + 1) * K * ∏ p ∈ P, p
  hK0 : 0 < K
  hK'0 : 0 < K'
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hY0 : ∀ y ∈ ([3, 7, 17, 67, 83, 331, 661] : List ℕ), y ∉ P
  hm : m0 ≤ d

/-- The state: the members of `X` are in `P`, every member of `P` below `N` is in `X`, the members of `P`
outside `X` use at most `b` units of the 3-adic ledger, and `m` plus their 2-adic count is at most `d`. -/
def St (P : Finset ℕ) (d : ℕ) (X : List ℕ) (N b m : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ p ∈ P, p < N → p ∈ X) ∧
    ∑ p ∈ P.filter (fun p => p ∉ X), (p + 1).factorization 3 ≤ b ∧
    m + ∑ p ∈ P.filter (fun p => p ∉ X), (p + 1).factorization 2 ≤ d

theorem st_incl {P : Finset ℕ} {d : ℕ} {X : List ℕ} {b m y : ℕ} (h : St P d X y b m) (hy : y ∈ P)
    (hyX : y ∉ X) : St P d (y :: X) (y + 1) (b - v3F (y + 1)) (m + v2F (y + 1)) := by
  classical
  obtain ⟨hXP, hXn, hcl, hb, hm⟩ := h
  have hmem : y ∈ P.filter (fun p => p ∉ X) := Finset.mem_filter.mpr ⟨hy, hyX⟩
  have hset : P.filter (fun p => p ∉ y :: X) = (P.filter (fun p => p ∉ X)).erase y := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
    tauto
  have hsum3 := Finset.add_sum_erase (P.filter (fun p => p ∉ X)) (fun p => (p + 1).factorization 3) hmem
  have hsum2 := Finset.add_sum_erase (P.filter (fun p => p ∉ X)) (fun p => (p + 1).factorization 2) hmem
  have hv3 : v3F (y + 1) ≤ (y + 1).factorization 3 := v3F_le (by omega)
  have hv2 : v2F (y + 1) ≤ (y + 1).factorization 2 := v2F_le (by omega)
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, fun p hp hpN => ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]
      exact hy
    · exact hXP x h1
  · by_cases hpy : p = y
    · rw [hpy]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hcl p hp (by omega))
  · rw [hset]
    omega
  · rw [hset]
    omega

theorem st_mono {P : Finset ℕ} {d : ℕ} {X : List ℕ} {N N' b m : ℕ} (h : St P d X N b m)
    (hN : ∀ p ∈ P, N ≤ p → p < N' → p ∈ X) : St P d X N' b m := by
  refine ⟨h.1, h.2.1, fun p hp hpN' => ?_, h.2.2.2⟩
  by_cases hpN : p < N
  · exact h.2.2.1 p hp hpN
  · exact hN p hp (by omega) hpN'

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [bne_iff_ne, ne_eq, List.all_eq_true]
  exact fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && X.all (fun x => (x + 1) % c != 0)) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
  rw [hrest]
  split_ifs <;> rfl

theorem opens_cons_keep {X : List ℕ} {y : ℕ} (hy : 2 ≤ y) (hX : ∀ x ∈ X, ¬ y ∣ x + 1) :
    opens (y :: X) = y :: keepO (y + 1) (opens X) := by
  have hall : ((y :: X).all (fun x => (x + 1) % y != 0)) = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [bne_iff_ne]
    intro h0
    have hd : y ∣ x + 1 := Nat.dvd_of_mod_eq_zero h0
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1] at hd
      have h2 := (Nat.dvd_add_right (dvd_refl y)).mp hd
      have h3 := Nat.le_of_dvd (by norm_num) h2
      omega
    · exact hX x h1 hd
  rw [opens_cons, keepO_eq]
  unfold opensCons
  rw [if_pos hall]
  rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem upF_eq (K K' Pi S : ℕ) : upF K K' Pi S = upOkA K K' Pi S := rfl

theorem lowF_eq (K K' m0 : ℕ) (O : List ℕ) (S Pi N b m : ℕ) :
    lowF K K' m0 (lenF O) S Pi N b m = lowOkA K K' m0 O S Pi N b m := by
  have hmax : cond (Nat.ble m m0) m0 m = max m m0 := by
    cases h : Nat.ble m m0
    · have hn : ¬ m ≤ m0 := fun hle => by
        rw [Nat.ble_eq_true_of_le hle] at h
        exact absurd h Bool.false_ne_true.symm
      show m = max m m0
      rw [Nat.max_def, if_neg hn]
    · show m0 = max m m0
      rw [Nat.max_def, if_pos (Nat.le_of_ble_eq_true h)]
  unfold lowF lowOkA lowG
  rw [hmax, lenF_eq]
  cases Nat.ble 5 N <;> rfl

/-- The list `F` holds every family `3 ^ j * e` up to `2 ^ 52` with `j ≤ b` and `e` a product of distinct
open members of `X`. -/
def Fcomp (F X : List ℕ) (b : ℕ) : Prop :=
  ∀ j e : ℕ, j ≤ b → (∀ c : ℕ, c.Prime → c ∣ e → c ∈ opens X) → (∀ c : ℕ, c.Prime → ¬ c * c ∣ e) →
    3 ^ j * e ≤ 4503599627370496 → 3 ^ j * e ∈ F

theorem fcomp_init : Fcomp [1, 3, 9, 27] [] 3 := by
  intro j e hj hopen _ _
  have he : e = 1 := by
    by_contra hne
    obtain ⟨c, hc, hce⟩ := Nat.exists_prime_and_dvd hne
    exact absurd (hopen c hc hce) List.not_mem_nil
  rw [he]
  interval_cases j <;> simp

theorem fcomp_incl {X F : List ℕ} {b b' y : ℕ} (hF : Fcomp F X b) (hb : b' ≤ b)
    (hXp : ∀ x ∈ X, x.Prime) (h3 : ∀ x ∈ X, x ≠ 3) (hO : opens (y :: X) = y :: keepO (y + 1) (opens X))
    (hyp : y.Prime) :
    Fcomp (famUpd y (closedG (y + 1) (opens X)) (3 ^ (b' + 1)) F) (y :: X) b' := by
  intro j e hj hopen hsq hcap
  rw [hO] at hopen
  have hOp : ∀ c ∈ opens X, c.Prime := fun c hc => hXp c (List.mem_filter.mp hc).1
  have hO3 : ∀ c ∈ opens X, c ≠ 3 := fun c hc => h3 c (List.mem_filter.mp hc).1
  have key : ∀ e0 : ℕ, (∀ c : ℕ, c.Prime → c ∣ e0 → c ∈ keepO (y + 1) (opens X)) →
      (∀ c : ℕ, c.Prime → ¬ c * c ∣ e0) → 3 ^ j * e0 ≤ 4503599627370496 →
      3 ^ j * e0 ∈ F ∧ Nat.gcd (3 ^ j * e0) (closedG (y + 1) (opens X)) = 1 ∧
        (3 ^ j * e0) % 3 ^ (b' + 1) ≠ 0 := by
    intro e0 h0 hs0 hc0
    have hk : ∀ c : ℕ, c.Prime → c ∣ e0 → c ∈ opens X ∧ ¬ c ∣ y + 1 := by
      intro c hc hce
      have hm := h0 c hc hce
      rw [keepO_eq, List.mem_filter, bne_iff_ne] at hm
      exact ⟨hm.1, fun hd => hm.2 (Nat.mod_eq_zero_of_dvd hd)⟩
    refine ⟨hF j e0 (hj.trans hb) (fun c hc hce => (hk c hc hce).1) hs0 hc0, ?_, ?_⟩
    · refine Nat.coprime_of_dvd fun c hc hcw hcG => ?_
      obtain ⟨hcO, hcy⟩ := closedG_dvd hc (opens X) hOp hcG
      rcases (Nat.Prime.dvd_mul hc).mp hcw with h | h
      · exact hO3 c hcO ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h))
      · exact (hk c hc h).2 hcy
    · intro hmod
      have hdvd : 3 ^ (b' + 1) ∣ 3 ^ j * e0 := Nat.dvd_of_mod_eq_zero hmod
      have h3e : 3 ∣ e0 := by
        have h1 : 3 ^ (j + 1) ∣ 3 ^ j * e0 := (pow_dvd_pow 3 (by omega)).trans hdvd
        rw [pow_succ] at h1
        exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
      exact hO3 3 (hk 3 Nat.prime_three h3e).1 rfl
  by_cases hye : y ∣ e
  · obtain ⟨e0, rfl⟩ := hye
    have hyne : ¬ y ∣ e0 := fun hd => hsq y hyp (Nat.mul_dvd_mul_left y hd)
    have h0 : ∀ c : ℕ, c.Prime → c ∣ e0 → c ∈ keepO (y + 1) (opens X) := by
      intro c hc hce
      rcases List.mem_cons.mp (hopen c hc (hce.mul_left y)) with h | h
      · rw [h] at hce
        exact absurd hce hyne
      · exact h
    have hs0 : ∀ c : ℕ, c.Prime → ¬ c * c ∣ e0 := fun c hc hcc => hsq c hc (hcc.mul_left y)
    have hle : 3 ^ j * e0 ≤ 3 ^ j * (y * e0) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hyp.pos)
    obtain ⟨hmem, hg, hm⟩ := key e0 h0 hs0 (hle.trans hcap)
    have e' : 3 ^ j * (y * e0) = y * (3 ^ j * e0) := by ring
    rw [e'] at hcap ⊢
    exact (famUpd_mem F hmem hg hm).2 hcap
  · have h0 : ∀ c : ℕ, c.Prime → c ∣ e → c ∈ keepO (y + 1) (opens X) := by
      intro c hc hce
      rcases List.mem_cons.mp (hopen c hc hce) with h | h
      · rw [h] at hce
        exact absurd hce hye
      · exact h
    obtain ⟨hmem, hg, hm⟩ := key e h0 hsq hcap
    exact (famUpd_mem F hmem hg hm).1

-- Section 4. The window lemma: a member of `P` in the window `[N, 2 * N - 1)` outside `X` is a live
-- candidate.

theorem cand_mem {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) {X F : List ℕ} {N b m : ℕ}
    (h : St P d X N b m) (hF : Fcomp F X b) (hNcap : N ≤ 4503599627370496) {p : ℕ} (hp : p ∈ P)
    (hpN : N ≤ p) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ liveC N F := by
  obtain ⟨hXP, hXn, hcl, hb, -⟩ := h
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
  obtain ⟨j, e, he, hje⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : e ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hje]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ e → c ≠ 2 ∧ c ≠ 3 := fun c _ hce =>
    ⟨fun h2 => hu (by rw [hje]; exact (h2 ▸ hce).mul_left _), fun hz => he (hz ▸ hce)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ e → c ∈ opens X := fun c hc hce => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hce
    have hcp : c ∣ p + 1 := hce.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ e := fun c hc hcc => by
    obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
    exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd)
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * e, by rw [hiu, hje]; ring⟩
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * e := Nat.pos_of_ne_zero (by rw [← hje]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * e) := by rw [hiu, hje]
  have hwN : 3 ^ j * e ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * e) ≤ 2 ^ i * (3 ^ j * e) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hjb : j ≤ b := by
    have h1 : j ≤ (p + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp hjdvd
    have h2 : (p + 1).factorization 3 ≤ ∑ q ∈ P.filter (fun q => q ∉ X), (q + 1).factorization 3 :=
      Finset.single_le_sum (f := fun q => (q + 1).factorization 3) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨hp, hpX⟩)
    omega
  have hwF : 3 ^ j * e ∈ F := hF j e hjb hopen hsq (hwN.trans hNcap)
  have ht : tOf N (3 ^ j * e) = p + 1 := tOf_eq hw0 hwN hpw (by omega) hpN'
  have hdead : deadF p = false := not_deadF hpp (fun hm => C.hY0 p hm hp)
  have hres := liveC_mem F hwF hwN (by rw [ht]; omega) (by rw [ht]; exact hpN') (by rw [ht]; exact hdead)
  rw [ht] at hres
  exact hres

-- Section 5. The two contradictions.

theorem up_kill {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) {X : List ℕ} {N b m : ℕ}
    (h : St P d X N b m) (hchk : upOkA K K' X.prod (succProd X) = true) : False := by
  obtain ⟨hXP, hXn, -, -, -⟩ := h
  simp only [upOkA, Nat.ble_eq] at hchk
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
  have key : 2 ^ (d + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ d + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (d + 1) * K * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ d * ((∏ p ∈ P \ X.toFinset, p) * (2 * K * X.prod)) := by ring
      _ ≤ 2 ^ d * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (K' * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ d + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (K' * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos C.hK'0 hSpos))
      _ = (2 ^ d + 1) * K' * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) :
    (1 + 1 / (2 : ℚ) ^ d) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hKq : (0 : ℚ) < K := by exact_mod_cast C.hK0
  have hcast : ((2 : ℚ) ^ d + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (d + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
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

theorem final_ineq {K K' mm S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi) (hK : 0 < K)
    (h : (2 ^ mm + 1) * K' * S * (N + 1) ^ (E + 1) <
      2 * 2 ^ mm * K * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ mm) * ((K' : ℚ) / K) * ((S : ℚ) / Pi) *
      ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E * (((N : ℚ) + 1) / ((N : ℚ) - 3))) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have h2 : (0 : ℚ) < (2 : ℚ) ^ mm := by positivity
  have e : (1 + 1 / (2 : ℚ) ^ mm) * ((K' : ℚ) / K) * ((S : ℚ) / Pi) *
      (((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
        ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3))) =
      (((2 : ℚ) ^ mm + 1) * K' * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ mm * (K : ℚ) * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ)) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow, pow_succ]
    field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0) {X : List ℕ} {N b m : ℕ}
    (h : St P d X N b m) (hchk : lowOkA K K' m0 (opens X) (succProd X) X.prod N b m = true) : False := by
  obtain ⟨hXP, hXn, hcl, hb, hm2⟩ := h
  simp only [lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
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
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  -- the leaves with 3 | q + 1: at most b of them, by the ledger
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ b := by
    have hsub : (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1) ⊆ P.filter (fun p => p ∉ X) :=
      fun q hq => hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    calc ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card
        = ∑ _q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1).factorization 3 :=
          Finset.sum_le_sum fun q hq => Nat.one_le_of_lt
            (Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2)
      _ ≤ ∑ q ∈ P.filter (fun p => p ∉ X), (q + 1).factorization 3 :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ b := hb
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ b := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardB)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + b) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, pow_add, mul_assoc]
    exact mul_le_mul hprodA
      (mul_le_mul hprodB hprodC
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (pow_nonneg hB0 _))
      (mul_nonneg
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (pow_nonneg hB0 _)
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
  have hfin := final_ineq (K := K) (K' := K') (mm := max m m0) (E := (opens X).length + b) hN5 hPipos C.hK0 hnum
  have hmd : max m m0 ≤ d := max_le (by omega) C.hm
  have hm16 : (1 : ℚ) / 2 ^ d ≤ 1 / 2 ^ (max m m0) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hmd)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hKq0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hchain : (1 + 1 / (2 : ℚ) ^ d) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ (max m m0)) * ((K' : ℚ) / K) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + b) * (((N : ℚ) + 1) / ((N : ℚ) - 3))) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ d) * ((K' : ℚ) / K) ≤
        (1 + 1 / (2 : ℚ) ^ (max m m0)) * ((K' : ℚ) / K) :=
      mul_le_mul_of_nonneg_right (by linarith) hKq0
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + b) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ d) * ((K' : ℚ) / K) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ (max m m0)) * ((K' : ℚ) / K) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + b) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  have hbal' : (1 + 1 / (2 : ℚ) ^ d) * ((K' : ℚ) / K) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) = 2 := hbal
  linarith

-- Section 6. The search is sound.

/-- The state `(O, F, S, Pi, lo, hi, b, l)` of the search describes the list `X` of the known members. -/
def Link (P : Finset ℕ) (X O F : List ℕ) (S Pi lo hi b : ℕ) (l : List ℕ) : Prop :=
  O = opens X ∧ S = succProd X ∧ Pi = X.prod ∧ (∀ x ∈ X, x < lo) ∧ Fcomp F X b ∧
    (∀ p ∈ P, lo ≤ p → p < hi → p ∉ X → p ∈ l) ∧ (∀ v ∈ l, lo ≤ v ∧ v < hi) ∧ 1 ≤ lo ∧ lo ≤ hi

/-- The state `s = (lo, hi, b, m, S, Pi, O, F, l)` cannot occur. -/
def Dead (P : Finset ℕ) (d : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) : Prop :=
  ∀ X : List ℕ, Link P X s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.1 s.2.1 s.2.2.1
    s.2.2.2.2.2.2.2.2 → St P d X s.1 s.2.2.1 s.2.2.2.1 → False

theorem sound {d K K' m0 : ℕ} {P : Finset ℕ} (C : Ctx P d K K' m0)
    (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ)) (hCh : ∀ s ∈ Ch, Dead P d s) :
    ∀ (f : ℕ) (X O F : List ℕ) (S Pi lo hi b m : ℕ) (l : List ℕ),
      Link P X O F S Pi lo hi b l → searchF K K' m0 Ch f O F S Pi lo hi b m l = true →
      St P d X lo b m → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _ => absurd h Bool.false_ne_true
  | f + 1, X, O, F, S, Pi, lo, hi, b, m, l, hL, h, hs => by
    rw [searchF_succ] at h
    rcases cond_tt h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact hCh _ (inChF_mem Ch hc) X hL hs
    obtain ⟨hO, hS, hPi, hXlo, hF, hI, hII, hlo1, hlohi⟩ := hL
    subst hO hS hPi
    rcases cond_tt h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact up_kill C hs (by rw [← upF_eq]; exact hc)
    rcases cond_tt h with ⟨hc, -⟩ | ⟨-, h⟩
    · exact low_kill C hs (by rw [← lowF_eq]; exact hc)
    unfold stepB at h
    obtain ⟨hcap, h⟩ := cond_ff h
    have hhi : hi ≤ 4503599627370496 := Nat.le_of_ble_eq_true hcap
    cases hmin : minF l with
    | none =>
      rw [hmin] at h
      have hl : l = [] := minF_none l hmin
      have hs' : St P d X hi b m := st_mono hs fun p hp h1 h2 => by
        by_contra hpX
        have hpl := hI p hp h1 h2 hpX
        rw [hl] at hpl
        exact absurd hpl List.not_mem_nil
      refine sound C Ch hCh f X (opens X) F (succProd X) X.prod hi (Nat.pred (Nat.mul 2 hi)) b m (liveC hi F)
        ⟨rfl, rfl, rfl, fun x hx => lt_of_lt_of_le (hXlo x hx) hlohi, hF, fun p hp h1 h2 hpX => ?_,
          fun v hv => ?_, by omega, ?_⟩ h hs'
      · have h2' : p < 2 * hi - 1 := h2
        exact cand_mem C hs' hF hhi hp h1 (by omega) hpX
      · have hv' := liveC_sub F hv
        refine ⟨hv'.1, ?_⟩
        show v < 2 * hi - 1
        omega
      · show hi ≤ 2 * hi - 1
        omega
    | some y =>
      rw [hmin] at h
      have h' : splitB (searchF K K' m0 Ch f) (opens X) F (succProd X) X.prod hi b m l y (Nat.succ y) = true := h
      unfold splitB at h'
      obtain ⟨hin, hout⟩ := cond_ff h'
      obtain ⟨hyl, hymin⟩ := minF_some l y hmin
      obtain ⟨hloy, hyhi⟩ := hII y hyl
      have hyX : y ∉ X := fun hm => by
        have := hXlo y hm
        omega
      have hsy : St P d X y b m := st_mono hs fun p hp h1 h2 => by
        by_contra hpX
        have := hymin p (hI p hp h1 (by omega) hpX)
        omega
      by_cases hy : y ∈ P
      · have hyp := (C.hP y hy).1
        have hy2 := (C.hP y hy).2
        have hXp : ∀ x ∈ X, x.Prime := fun x hx => (C.hP x (hs.1 x hx)).1
        have hX3 : ∀ x ∈ X, x ≠ 3 := fun x hx e => C.hY0 3 (by decide) (e ▸ hs.1 x hx)
        have hOc : opens (y :: X) = y :: keepO (y + 1) (opens X) :=
          opens_cons_keep hyp.two_le (fun x hx hd => by
            have hxlt := hXlo x hx
            have hxp := C.hP x (hs.1 x hx)
            have hle := Nat.le_of_dvd (Nat.succ_pos x) hd
            rcases hxp.1.eq_two_or_odd with h2 | h2
            · exact hxp.2 h2
            · rcases hyp.eq_two_or_odd with h3 | h3
              · exact hy2 h3
              · omega)
        have hs2 : St P d (y :: X) (y + 1) (b - v3F (y + 1)) (m + v2F (y + 1)) := st_incl hsy hy hyX
        have hF2 : Fcomp (famUpd y (closedG (y + 1) (opens X)) (3 ^ (b - v3F (y + 1) + 1)) F) (y :: X)
            (b - v3F (y + 1)) := fcomp_incl hF (Nat.sub_le b (v3F (y + 1))) hXp hX3 hOc hyp
        unfold inB2 inB3 at hin
        refine sound C Ch hCh f (y :: X) (y :: keepO (Nat.succ y) (opens X))
          (famUpd y (closedG (Nat.succ y) (opens X)) (Nat.pow 3 (Nat.succ (Nat.sub b (v3F (Nat.succ y))))) F)
          (Nat.mul (Nat.succ y) (succProd X)) (Nat.mul y X.prod) (Nat.succ y) (Nat.succ (Nat.mul 2 y))
          (Nat.sub b (v3F (Nat.succ y))) (Nat.add m (v2F (Nat.succ y)))
          (liveC (Nat.succ y)
            (famUpd y (closedG (Nat.succ y) (opens X)) (Nat.pow 3 (Nat.succ (Nat.sub b (v3F (Nat.succ y))))) F))
          ⟨hOc.symm, ?_, ?_, fun x hx => ?_, hF2, fun p hp h1 h2 hpX => ?_, fun v hv => ?_,
            Nat.succ_pos y, ?_⟩ hin hs2
        · unfold succProd
          rw [List.map_cons, List.prod_cons]
          rfl
        · rw [List.prod_cons]
          rfl
        · show x < y + 1
          rcases List.mem_cons.mp hx with h1 | h1
          · omega
          · have := hXlo x h1
            omega
        · have h1' : y + 1 ≤ p := h1
          have h2' : p < 2 * y + 1 := h2
          exact cand_mem C hs2 hF2 (by omega) hp h1' (by omega) hpX
        · have hv' := liveC_sub _ hv
          refine ⟨hv'.1, ?_⟩
          show v < 2 * y + 1
          have h3 : v + 1 < 2 * (y + 1) := hv'.2
          omega
        · show y + 1 ≤ 2 * y + 1
          omega
      · have hs3 : St P d X (y + 1) b m := st_mono hsy fun p hp h1 h2 => by
          have e : p = y := by omega
          rw [e] at hp
          exact absurd hp hy
        refine sound C Ch hCh f X (opens X) F (succProd X) X.prod (Nat.succ y) hi b m (remF y l)
          ⟨rfl, rfl, rfl, fun x hx => ?_, hF, fun p hp h1 h2 hpX => ?_, fun v hv => ?_,
            Nat.succ_pos y, ?_⟩ hout hs3
        · show x < y + 1
          have := hXlo x hx
          omega
        · have h1' : y + 1 ≤ p := h1
          exact mem_remF l (hI p hp (by omega) h2 hpX) (by omega)
        · obtain ⟨hvl, hvy⟩ := remF_sub l hv
          have h3 := hymin v hvl
          have h4 := (hII v hvl).2
          refine ⟨?_, h4⟩
          show y + 1 ≤ v
          omega
        · show y + 1 ≤ hi
          omega

/-- The evaluation of one chunk: the search from the state `s`, with the oracle `Ch`. -/
noncomputable def runF (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ))
    (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) : Bool :=
  searchF 81 128 19 Ch 400 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.1 s.2.1 s.2.2.1
    s.2.2.2.1 s.2.2.2.2.2.2.2.2

theorem dead_of_run {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19)
    (Ch : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ)) (hCh : ∀ s ∈ Ch, Dead P d s)
    (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) (h : runF Ch s = true) : Dead P d s :=
  fun X hL hs => sound C Ch hCh 400 X _ _ _ _ _ _ _ _ _ hL h hs

-- Section 7. The evaluation. The tree of the search is cut into chunks (a chunk comes after its
-- sub-chunks); the chunks are evaluated one after the other inside one theorem.

/-- The root of chunk 0. -/
noncomputable def c0 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6144, 12287, 1, 25, 448266240, 354236095, [6143, 607], [1, 6143, 607, 3728801, 3, 18429, 1821, 11186403], [8191, 7283])

/-- The root of chunk 1. -/
noncomputable def c1 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6144, 9713, 2, 14, 72960, 57665, [607], [1, 607, 3, 1821, 9, 5463], [8191, 7283])

/-- The root of chunk 2. -/
noncomputable def c2 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 262143, 0, 58, 77214215611267153920, 61009130348212304285, [131071, 10159, 8191, 383, 23], [1, 131071, 10159, 1331550289, 8191, 1073602561, 83212369, 10906728417199, 383, 50200193, 3890897, 509983760687, 3137153, 411189780863, 31870337327, 4177276983787217, 23, 3014633, 233657, 30625656647, 188393, 24692858903, 1913884487, 250854753595577, 8809, 1154604439, 89490631, 11729626495801, 72154519, 9457364959849, 733017758521], [262111])

/-- The root of chunk 3. -/
noncomputable def c3 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 162545, 0, 41, 589097714319360, 465466276660835, [10159, 8191, 383, 23], [1, 10159, 8191, 83212369, 383, 3890897, 3137153, 31870337327, 23, 233657, 188393, 1913884487, 8809, 89490631, 72154519, 733017758521], [])

/-- The root of chunk 4. -/
noncomputable def c4 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (16382, 32763, 0, 38, 949862082281472, 750546616594265, [16381, 383, 127, 23, 5], [1, 16381, 383, 6273923, 127, 2080387, 48641, 796788221, 23, 376763, 8809, 144300229, 2921, 47848901, 1118743, 18326129083, 5, 81905, 1915, 31369615, 635, 10401935, 243205, 3983941105, 115, 1883815, 44045, 721501145, 14605, 239244505, 5593715, 91630645415], [20479, 29209])

/-- The root of chunk 5. -/
noncomputable def c5 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (16382, 16383, 0, 37, 57982058496, 45818119565, [8191, 383, 127, 23, 5], [1, 8191, 383, 3137153, 127, 1040257, 48641, 398418431, 23, 188393, 8809, 72154519, 2921, 23925911, 1118743, 9163623913, 5, 40955, 1915, 15685765, 635, 5201285, 243205, 1992092155, 115, 941965, 44045, 360772595, 14605, 119629555, 5593715, 45818119565], [])

/-- The root of chunk 6. -/
noncomputable def c6 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (5120, 6129, 0, 24, 7077888, 5593715, [383, 127, 23, 5], [1, 383, 127, 48641, 23, 8809, 2921, 1118743, 5, 1915, 635, 243205, 115, 44045, 14605, 5593715], [])

/-- The root of chunk 7. -/
noncomputable def c7 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1524, 3047, 0, 33, 52926747770880, 41848961171735, [1523, 1471, 1279], [1, 1523, 1471, 2240333, 1279, 1947917, 1881409, 2865385907], [2557])

/-- The root of chunk 8. -/
noncomputable def c8 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (762, 1523, 0, 18, 14045184, 11114405, [761, 23, 5], [1, 761, 23, 17503, 5, 3805, 115, 87515], [1471, 1279, 919])

/-- The root of chunk 9. -/
noncomputable def c9 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (762, 1017, 1, 17, 18432, 14605, [127, 23, 5], [1, 127, 23, 2921, 5, 635, 115, 14605, 3, 381, 69, 8763, 15, 1905, 345, 43815], [919])

/-- The root of chunk 10. -/
noncomputable def c10 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (368, 735, 1, 21, 6782976, 5360035, [367, 127, 5], [1, 367, 127, 46609, 5, 1835, 635, 233045, 3, 1101, 381, 139827, 15, 5505, 1905, 699135], [733, 383, 479])

/-- The root of chunk 11. -/
noncomputable def c11 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (368, 509, 1, 17, 18432, 14605, [127, 23, 5], [1, 127, 23, 2921, 5, 635, 115, 14605, 3, 381, 69, 8763, 15, 1905, 345, 43815], [383, 479])

/-- The root of chunk 12. -/
noncomputable def c12 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (81920, 163839, 0, 48, 18405824648970240, 14543097443791115, [81919, 6143, 3967, 47], [1, 81919, 6143, 503228417, 3967, 324972673, 24369281, 1996307130239, 47, 3850193, 288721, 23651735599, 186449, 15273715631, 1145356207, 93826435121233], [131071, 126943])

/-- The root of chunk 13. -/
noncomputable def c13 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (81920, 98289, 0, 34, 224680476672, 177530212085, [6143, 3967, 47, 5], [1, 6143, 3967, 24369281, 47, 288721, 186449, 1145356207, 5, 30715, 19835, 121846405, 235, 1443605, 932245, 5726781035], [])

/-- The root of chunk 14. -/
noncomputable def c14 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 262143, 1, 53, 778836334746292715520, 615381689412572789215, [131071, 20479, 7933, 47], [1, 131071, 20479, 2684203009, 7933, 1039786243, 162459907, 21293782470397, 47, 6160337, 962513, 126157541423, 372851, 48869953421, 7635615629, 1000807776108659, 3, 393213, 61437, 8052609027, 23799, 3119358729, 487379721, 63881347411191, 141, 18481011, 2887539, 378472624269, 1118553, 146609860263, 22906846887, 3002423328325977], [245747, 190391, 144383])

/-- The root of chunk 15. -/
noncomputable def c15 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 163833, 1, 36, 5942049673052160, 4695025516037665, [20479, 7933, 47], [1, 20479, 7933, 162459907, 47, 962513, 372851, 7635615629, 3, 61437, 23799, 487379721, 141, 2887539, 1118553, 22906846887], [144383])

/-- The root of chunk 16. -/
noncomputable def c16 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (393144, 786287, 0, 40, 1929401655461746311168, 1524472660311607792535, [393143, 3967, 47, 5], [1, 393143, 3967, 1559598281, 47, 18477721, 186449, 73301119207, 5, 1965715, 19835, 7797991405, 235, 92388605, 932245, 366505596035], [524287, 770047])

/-- The root of chunk 17. -/
noncomputable def c17 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (393144, 524193, 1, 37, 4907620758454272, 3877654340307745, [16381, 3967, 47, 5], [1, 16381, 3967, 64983427, 47, 769907, 186449, 3054221069, 5, 81905, 19835, 324917135, 235, 3849535, 932245, 15271105345, 3, 49143, 11901, 194950281, 141, 2309721, 559347, 9162663207, 15, 245715, 59505, 974751405, 705, 11548605, 2796735, 45813316035], [491429, 476039])

/-- The root of chunk 18. -/
noncomputable def c18 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (288768, 577535, 0, 48, 1417163831177323216896, 1119738610887646600415, [288767, 16381, 3967, 5], [1, 288767, 16381, 4730292227, 3967, 1145538689, 64983427, 18765069264509, 5, 1443835, 81905, 23651461135, 19835, 5727693445, 324917135, 93825346322545], [524287, 327619])

/-- The root of chunk 19. -/
noncomputable def c19 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (288768, 524193, 1, 37, 4907620758454272, 3877654340307745, [16381, 3967, 47, 5], [1, 16381, 3967, 64983427, 47, 769907, 186449, 3054221069, 5, 81905, 19835, 324917135, 235, 3849535, 932245, 15271105345, 3, 49143, 11901, 194950281, 141, 2309721, 559347, 9162663207, 15, 245715, 59505, 974751405, 705, 11548605, 2796735, 45813316035], [327619, 393143, 491429, 476039, 360959])

/-- The root of chunk 20. -/
noncomputable def c20 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1048574, 2097147, 0, 87, 408468885034785368315542557484149374976, 322741308236184062697255108196704879905, [1048573, 1048447, 131071, 18047, 3967, 5], [1, 1048573, 1048447, 1099373216131, 131071, 137437511683, 137420996737, 18047, 18923596931, 18921323009, 2365438337, 2480334773343101, 2480036728112639, 3967, 4159689091, 4159189249, 4361213548391677, 519958657, 545214608846461, 545149094055679, 71592449, 75069909025277, 75060888376703, 9383693882879, 5, 5242865, 5242235, 5496866080655, 655355, 687187558415, 687104983685, 90235, 94617984655, 94606615045, 11827191685, 19835, 20798445455, 20795946245, 2599793285, 2726073044232305, 2725745470278395, 357962245, 375349545126385, 375304441883515, 46918469414395], [2096893, 2031103, 1310719])

/-- The root of chunk 21. -/
noncomputable def c21 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1048574, 2096895, 0, 86, 389547027710762777176949416525824, 307790977105250719499028783114485, [1048447, 524287, 131071, 18047, 3967, 5], [1, 1048447, 524287, 549687132289, 131071, 137420996737, 68718821377, 18047, 18921323009, 9461807489, 2365438337, 2480036728112639, 1240168569390719, 3967, 4159189249, 2079846529, 2180608853790463, 519958657, 545149094055679, 272607564402559, 71592449, 75060888376703, 37534990308863, 9383693882879, 5, 5242235, 2621435, 2748435661445, 655355, 687104983685, 343594106885, 90235, 94606615045, 47309037445, 11827191685, 19835, 20795946245, 10399232645, 2599793285, 2725745470278395, 1363037822012795, 357962245, 375304441883515, 187674951544315, 46918469414395], [2096893, 2031103, 1310719])

/-- The root of chunk 22. -/
noncomputable def c22 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (262112, 524223, 0, 65, 185750497680074108684992512, 146766034824368032094241515, [262111, 131071, 18047, 3967, 5], [1, 262111, 131071, 34355150881, 18047, 4730317217, 2365438337, 620007407949407, 3967, 1039794337, 519958657, 136286883544927, 71592449, 18765168399839, 9383693882879, 5, 1310555, 655355, 171775754405, 90235, 23651586085, 11827191685, 3100037039747035, 19835, 5198971685, 2599793285, 681434417724635, 357962245, 93825841999195, 46918469414395], [524221, 288751])

/-- The root of chunk 23. -/
noncomputable def c23 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (262112, 262143, 0, 60, 708668422964511768576, 559938479592111861365, [131071, 18047, 8191, 3967, 5], [1, 131071, 18047, 2365438337, 8191, 1073602561, 147822977, 19375305418367, 3967, 519958657, 71592449, 9383693882879, 32493697, 4258981359487, 586413749759, 5, 655355, 90235, 11827191685, 40955, 5368012805, 739114885, 96876527091835, 19835, 2599793285, 357962245, 46918469414395, 162468485, 21294906797435, 2932068748795], [])

/-- The root of chunk 24. -/
noncomputable def c24 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1965984, 3931967, 0, 101, 110319662062740035348946650307371639808983040, 87166202887482370761845103234814945527126005, [1965983, 1048447, 524287, 131071, 126943, 47], [1, 1965983, 1048447, 2061228978401, 524287, 1030739329121, 549687132289, 131071, 257683357793, 137420996737, 68718821377, 126943, 249567779969, 133093007521, 66554564641, 16638545953, 47, 92401201, 49277009, 96877761984847, 24641489, 48444748468687, 25835295217583, 6160337, 12111117816271, 6458786846639, 3229784604719, 5966321, 11729685658543, 6255371353487, 3128064538127, 782011659791], [2096893])

/-- The root of chunk 25. -/
noncomputable def c25 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1965984, 2096895, 1, 96, 56114221714286604239376643099522498560, 44337210895253097693034529410892640235, [1048447, 524287, 131071, 126943, 20479, 47], [1, 1048447, 524287, 549687132289, 131071, 137420996737, 68718821377, 126943, 133093007521, 66554564641, 16638545953, 20479, 21471146113, 10736873473, 2684203009, 2814244592177023, 1407292742979583, 2599665697, 2725611701022559, 1362970929283039, 340740782571487, 47, 49277009, 24641489, 25835295217583, 6160337, 6458786846639, 3229784604719, 5966321, 6255371353487, 3128064538127, 782011659791, 962513, 1009143867311, 504633053231, 126157541423, 122184287759, 3, 3145341, 1572861, 1649061396867, 393213, 412262990211, 206156464131, 380829, 399279022563, 199663693923, 49915637859, 61437, 64413438339, 32210620419, 8052609027, 4221878228938749, 7798997091, 4088912787849117, 1022222347714461, 141, 147831027, 73924467, 77505885652749, 18481011, 19376360539917, 9689353814157, 17898963, 18766114060461, 9384193614381, 2346034979373, 2887539, 3027431601933, 1513899159693, 378472624269, 366552863277], [2096893])

/-- The root of chunk 26. -/
noncomputable def c26 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1048448, 2096895, 1, 96, 56114221714286604239376643099522498560, 44337210895253097693034529410892640235, [1048447, 524287, 131071, 126943, 20479, 47], [1, 1048447, 524287, 549687132289, 131071, 137420996737, 68718821377, 126943, 133093007521, 66554564641, 16638545953, 20479, 21471146113, 10736873473, 2684203009, 2814244592177023, 1407292742979583, 2599665697, 2725611701022559, 1362970929283039, 340740782571487, 47, 49277009, 24641489, 25835295217583, 6160337, 6458786846639, 3229784604719, 5966321, 6255371353487, 3128064538127, 782011659791, 962513, 1009143867311, 504633053231, 126157541423, 122184287759, 3, 3145341, 1572861, 1649061396867, 393213, 412262990211, 206156464131, 380829, 399279022563, 199663693923, 49915637859, 61437, 64413438339, 32210620419, 8052609027, 4221878228938749, 7798997091, 4088912787849117, 1022222347714461, 141, 147831027, 73924467, 77505885652749, 18481011, 19376360539917, 9689353814157, 17898963, 18766114060461, 9384193614381, 2346034979373, 2887539, 3027431601933, 1513899159693, 378472624269, 366552863277], [2096893, 1048573, 1965983, 1155071])

/-- The root of chunk 27. -/
noncomputable def c27 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1048448, 1048575, 1, 89, 53521225386749370726422906142720, 42288461787055614344868676634005, [524287, 131071, 126943, 20479, 8191, 47], [1, 524287, 131071, 68718821377, 126943, 66554564641, 16638545953, 20479, 10736873473, 2684203009, 1407292742979583, 2599665697, 1362970929283039, 340740782571487, 8191, 4294434817, 1073602561, 562875865899007, 1039790113, 545148438974431, 136286329901023, 167743489, 87945730617343, 21986306846719, 21293861724127, 47, 24641489, 6160337, 3229784604719, 5966321, 3128064538127, 782011659791, 962513, 504633053231, 126157541423, 122184287759, 384977, 201838436399, 50459320367, 48870135311, 7883943983, 4133449339015121, 1033356421795793, 1000811501033969, 3, 1572861, 393213, 206156464131, 380829, 199663693923, 49915637859, 61437, 32210620419, 8052609027, 4221878228938749, 7798997091, 4088912787849117, 1022222347714461, 24573, 12883304451, 3220807683, 1688627597697021, 3119370339, 1635445316923293, 408858989703069, 503230467, 263837191852029, 65958920540157, 63881585172381, 141, 73924467, 18481011, 9689353814157, 17898963, 9384193614381, 2346034979373, 2887539, 1513899159693, 378472624269, 366552863277, 1154931, 605515309197, 151377961101, 146610405933, 23651831949, 3100069265387379, 3002434503101907], [1048573])

/-- The root of chunk 28. -/
noncomputable def c28 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (524288, 1048575, 1, 89, 53521225386749370726422906142720, 42288461787055614344868676634005, [524287, 131071, 126943, 20479, 8191, 47], [1, 524287, 131071, 68718821377, 126943, 66554564641, 16638545953, 20479, 10736873473, 2684203009, 1407292742979583, 2599665697, 1362970929283039, 340740782571487, 8191, 4294434817, 1073602561, 562875865899007, 1039790113, 545148438974431, 136286329901023, 167743489, 87945730617343, 21986306846719, 21293861724127, 47, 24641489, 6160337, 3229784604719, 5966321, 3128064538127, 782011659791, 962513, 504633053231, 126157541423, 122184287759, 384977, 201838436399, 50459320367, 48870135311, 7883943983, 4133449339015121, 1033356421795793, 1000811501033969, 3, 1572861, 393213, 206156464131, 380829, 199663693923, 49915637859, 61437, 32210620419, 8052609027, 4221878228938749, 7798997091, 4088912787849117, 1022222347714461, 24573, 12883304451, 3220807683, 1688627597697021, 3119370339, 1635445316923293, 408858989703069, 503230467, 263837191852029, 65958920540157, 63881585172381, 141, 73924467, 18481011, 9689353814157, 17898963, 9384193614381, 2346034979373, 2887539, 1513899159693, 378472624269, 366552863277, 1154931, 605515309197, 151377961101, 146610405933, 23651831949, 3100069265387379, 3002434503101907], [1048573, 1048447, 770047, 786431])

/-- The root of chunk 29. -/
noncomputable def c29 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (524288, 1048569, 1, 70, 102083636067866078808637440, 80658993618105378056043115, [131071, 126943, 20479, 8191, 47], [1, 131071, 126943, 16638545953, 20479, 2684203009, 2599665697, 340740782571487, 8191, 1073602561, 1039790113, 136286329901023, 167743489, 21986306846719, 21293861724127, 47, 6160337, 5966321, 782011659791, 962513, 126157541423, 122184287759, 384977, 50459320367, 48870135311, 7883943983, 1033356421795793, 1000811501033969, 3, 393213, 380829, 49915637859, 61437, 8052609027, 7798997091, 1022222347714461, 24573, 3220807683, 3119370339, 408858989703069, 503230467, 65958920540157, 63881585172381, 141, 18481011, 17898963, 2346034979373, 2887539, 378472624269, 366552863277, 1154931, 151377961101, 146610405933, 23651831949, 3100069265387379, 3002434503101907], [1048447, 770047, 786431])

/-- The root of chunk 30. -/
noncomputable def c30 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (144384, 288767, 0, 63, 112451505356008727437639680, 88850985157379655300300395, [144383, 126943, 20479, 8191], [1, 144383, 126943, 18328411169, 20479, 2956819457, 2599665697, 375347532329951, 8191, 1182641153, 1039790113, 150128015885279, 167743489, 24219308172287, 21293861724127], [262111])

/-- The root of chunk 31. -/
noncomputable def c31 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (144384, 253887, 1, 53, 778836334746292715520, 615383979813272028565, [126943, 20479, 8191, 47], [1, 126943, 20479, 2599665697, 8191, 1039790113, 167743489, 21293861724127, 47, 5966321, 962513, 122184287759, 384977, 48870135311, 7883943983, 1000811501033969, 3, 380829, 61437, 7798997091, 24573, 3119370339, 503230467, 63881585172381, 141, 17898963, 2887539, 366552863277, 1154931, 146610405933, 23651831949, 3002434503101907], [245747, 196583])

/-- The root of chunk 32. -/
noncomputable def c32 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (524222, 1048443, 1, 71, 110495883568617088684328107376640, 87305922037776817997924493395455, [524221, 131071, 20479, 3967, 47], [1, 524221, 131071, 68710170691, 20479, 10735521859, 2684203009, 1407115585580989, 3967, 2079584707, 519958657, 272573247131197, 81240193, 42587815214653, 10648233336703, 47, 24638387, 6160337, 3229378022477, 962513, 504569527373, 126157541423, 186449, 97740481229, 24438056879, 3818289071, 2001627315088691, 500466966825041, 3, 1572663, 393213, 206130512073, 61437, 32206565577, 8052609027, 4221346756742967, 11901, 6238754121, 1559875971, 817719741393591, 243720579, 127763445643959, 31944700010109, 141, 73915161, 18481011, 9688134067431, 2887539, 1513708582119, 378472624269, 559347, 293221443687, 73314170637, 11454867213, 1501400900475123], [524287, 770047, 786431])

/-- The root of chunk 33. -/
noncomputable def c33 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (524222, 524223, 1, 70, 210780706587318137514885120, 166544114100306584432757355, [262111, 131071, 20479, 3967, 47], [1, 262111, 131071, 34355150881, 20479, 5367771169, 2684203009, 703559134891999, 3967, 1039794337, 519958657, 136286883544927, 81240193, 21293948227423, 10648233336703, 47, 12319217, 6160337, 1614692091407, 962513, 252285244943, 126157541423, 186449, 48870333839, 24438056879, 3818289071, 1000815566688881, 500466966825041, 3, 786333, 393213, 103065452643, 61437, 16103313507, 8052609027, 2110677404675997, 11901, 3119383011, 1559875971, 408860650634781, 243720579, 63881844682269, 31944700010109, 141, 36957651, 18481011, 4844076274221, 2887539, 756855734829, 378472624269, 559347, 146611001517, 73314170637, 11454867213, 3002446700066643, 1501400900475123], [])

/-- The root of chunk 34. -/
noncomputable def c34 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (245748, 491495, 0, 67, 197621387355101092883988480, 156146504373368695722792335, [245747, 131071, 8191, 3967, 47], [1, 245747, 131071, 32210305037, 8191, 2012913677, 1073602561, 263834608558067, 3967, 974878349, 519958657, 127778280081779, 32493697, 7985228556659, 4258981359487, 47, 11550109, 6160337, 1513884336739, 384977, 94606942819, 50459320367, 186449, 45819282403, 24438056879, 1527203759, 375305742162973, 200172123895889], [262111])

/-- The root of chunk 35. -/
noncomputable def c35 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (245748, 262143, 1, 65, 804162749463275765760, 635395363415906178805, [131071, 20479, 8191, 3967, 47], [1, 131071, 20479, 2684203009, 8191, 1073602561, 167743489, 21986306846719, 3967, 519958657, 81240193, 10648233336703, 32493697, 4258981359487, 665438420863, 47, 6160337, 962513, 126157541423, 384977, 50459320367, 7883943983, 1033356421795793, 186449, 24438056879, 3818289071, 500466966825041, 1527203759, 200172123895889, 31275605780561, 3, 393213, 61437, 8052609027, 24573, 3220807683, 503230467, 65958920540157, 11901, 1559875971, 243720579, 31944700010109, 97481091, 12776944078461, 1996315262589, 141, 18481011, 2887539, 378472624269, 1154931, 151377961101, 23651831949, 3100069265387379, 559347, 73314170637, 11454867213, 1501400900475123, 4581611277, 600516371687667, 93826817341683], [262111])

/-- The root of chunk 36. -/
noncomputable def c36 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (144384, 288767, 0, 75, 116108234418505608163491840, 91740288756078781814402315, [144383, 131071, 20479, 8191, 3967], [1, 144383, 131071, 18924424193, 20479, 2956819457, 2684203009, 387553283048447, 8191, 1182641153, 1073602561, 155009958564863, 167743489, 24219308172287, 21986306846719, 3967, 572767361, 519958657, 75073190773631, 81240193, 11729702785919, 10648233336703, 32493697, 4691537453951, 4258981359487, 665438420863], [262111])

/-- The root of chunk 37. -/
noncomputable def c37 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (144384, 262143, 1, 65, 804162749463275765760, 635395363415906178805, [131071, 20479, 8191, 3967, 47], [1, 131071, 20479, 2684203009, 8191, 1073602561, 167743489, 21986306846719, 3967, 519958657, 81240193, 10648233336703, 32493697, 4258981359487, 665438420863, 47, 6160337, 962513, 126157541423, 384977, 50459320367, 7883943983, 1033356421795793, 186449, 24438056879, 3818289071, 500466966825041, 1527203759, 200172123895889, 31275605780561, 3, 393213, 61437, 8052609027, 24573, 3220807683, 503230467, 65958920540157, 11901, 1559875971, 243720579, 31944700010109, 97481091, 12776944078461, 1996315262589, 141, 18481011, 2887539, 378472624269, 1154931, 151377961101, 23651831949, 3100069265387379, 559347, 73314170637, 11454867213, 1501400900475123, 4581611277, 600516371687667, 93826817341683], [262111, 245747, 196583])

/-- The root of chunk 38. -/
noncomputable def c38 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (655352, 1310703, 0, 90, 26306431574742730203227028289832878080, 20785390953997022584635728934253064885, [655351, 524287, 131071, 23801, 8191, 47], [1, 655351, 524287, 343592009737, 131071, 85897510921, 68718821377, 23801, 15598009151, 12478554887, 3119620871, 2044446657430721, 1635576667593977, 8191, 5367980041, 4294434817, 2814362151755767, 1073602561, 703586511953911, 562875865899007, 194953991, 127763292955841, 102211843079417, 25552814554361, 47, 30801497, 24641489, 16148824457639, 6160337, 4037183013287, 3229784604719, 1118647, 733106430097, 586492079689, 146622180937, 384977, 252295061927, 201838436399, 50459320367, 9162837577, 1200982284054967], [1048573, 1048447, 770047])

/-- The root of chunk 39. -/
noncomputable def c39 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (655352, 1048575, 0, 87, 40140919040062028044817179607040, 31716425173681008474291988467635, [524287, 131071, 81919, 23801, 8191, 47], [1, 524287, 131071, 68718821377, 81919, 42949066753, 10737205249, 23801, 12478554887, 3119620871, 1635576667593977, 1949754119, 1022230737788153, 255556222131449, 8191, 4294434817, 1073602561, 562875865899007, 670998529, 351795805773823, 87948448194559, 194953991, 102211843079417, 25552814554361, 15970435988729, 47, 24641489, 6160337, 3229784604719, 3850193, 2018606137391, 504648646703, 1118647, 586492079689, 146622180937, 91638443593, 384977, 201838436399, 50459320367, 31536930863, 4133577065144273, 9162837577, 1200982284054967, 750610491470263], [1048573, 1048447, 770047])

/-- The root of chunk 40. -/
noncomputable def c40 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (95204, 190407, 0, 53, 55611250809889538766274560, 43939909988336484762670265, [95203, 81919, 8191, 47], [1, 95203, 81919, 7798934557, 8191, 779807773, 670998529, 63881072956387, 47, 4474541, 3850193, 366549924179, 384977, 36650965331, 31536930863, 3002410428950189], [131071])

/-- The root of chunk 41. -/
noncomputable def c41 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (95204, 163839, 0, 51, 584127251059719536640, 461539132047692664755, [81919, 23801, 8191, 47], [1, 81919, 23801, 1949754119, 8191, 670998529, 194953991, 15970435988729, 47, 3850193, 1118647, 91638443593, 384977, 31536930863, 9162837577, 750610491470263], [131071])

/-- The root of chunk 42. -/
noncomputable def c42 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (524288, 1048575, 0, 80, 12227550576981220710767243796494155776, 9661297827510987729713090331886889945, [524287, 262111, 131071, 95203, 47, 5], [1, 524287, 262111, 137421389857, 131071, 68718821377, 34355150881, 95203, 49913695261, 24953753533, 12478352413, 3270713429323843, 47, 24641489, 12319217, 6458805323279, 6160337, 3229784604719, 1614692091407, 4474541, 2345943677267, 1172826416051, 586482563411, 5, 2621435, 1310555, 687106949285, 655355, 343594106885, 171775754405, 476015, 249568476305, 124768767665, 62391762065, 235, 123207445, 61596085, 32294026616395, 30801685, 16148923023595, 8073460457035, 22372705, 11729718386335, 5864132080255, 2932412817055], [1048573, 761623, 770047])

/-- The root of chunk 43. -/
noncomputable def c43 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (262112, 524223, 0, 61, 23322201875650826856169211953152, 18427498350161243230736391197735, [262111, 131071, 95203, 47, 5], [1, 262111, 131071, 34355150881, 95203, 24953753533, 12478352413, 3270713429323843, 47, 12319217, 6160337, 1614692091407, 4474541, 1172826416051, 586482563411, 5, 1310555, 655355, 171775754405, 476015, 124768767665, 62391762065, 235, 61596085, 30801685, 8073460457035, 22372705, 5864132080255, 2932412817055], [524221])

/-- The root of chunk 44. -/
noncomputable def c44 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (262112, 262143, 0, 56, 88978001295823262026039296, 70304177810779567552435385, [131071, 95203, 8191, 47, 5], [1, 131071, 95203, 12478352413, 8191, 1073602561, 779807773, 102210184614883, 47, 6160337, 4474541, 586482563411, 384977, 50459320367, 36650965331, 5, 655355, 476015, 62391762065, 40955, 5368012805, 3899038865, 511050923074415, 235, 30801685, 22372705, 2932412817055, 1924885, 252296601835, 183254826655], [])

/-- The root of chunk 45. -/
noncomputable def c45 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (95204, 190407, 0, 39, 678848276487909408768, 536382401986553604935, [95203, 8191, 47, 5], [1, 95203, 8191, 779807773, 47, 4474541, 384977, 36650965331, 5, 476015, 40955, 3899038865, 235, 22372705, 1924885, 183254826655], [131071, 163819, 120319])

/-- The root of chunk 46. -/
noncomputable def c46 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (95204, 95205, 0, 37, 7130459607662592, 5634091383533645, [23801, 8191, 47, 5], [1, 23801, 8191, 194953991, 47, 1118647, 384977, 9162837577, 5, 119005, 40955, 974769955, 235, 5593235, 1924885, 45814187885], [])

/-- The root of chunk 47. -/
noncomputable def c47 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (20480, 40959, 1, 48, 6135274882990080, 4847718895986955, [20479, 8191, 3967, 47], [1, 20479, 8191, 167743489, 3967, 81240193, 32493697, 665438420863, 47, 962513, 384977, 7883943983, 186449, 3818289071, 1527203759, 31275605780561, 3, 61437, 24573, 503230467, 11901, 243720579, 97481091, 1996315262589, 141, 2887539, 1154931, 23651831949, 559347, 11454867213, 4581611277, 93826817341683], [23801])

/-- The root of chunk 48. -/
noncomputable def c48 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (20480, 32765, 1, 36, 299573968896, 236716582645, [8191, 3967, 47, 5], [1, 8191, 3967, 32493697, 47, 384977, 186449, 1527203759, 5, 40955, 19835, 162468485, 235, 1924885, 932245, 7636018795, 3, 24573, 11901, 97481091, 141, 1154931, 559347, 4581611277, 15, 122865, 59505, 487405455, 705, 5774655, 2796735, 22908056385], [23801])

/-- The root of chunk 49. -/
noncomputable def c49 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (16382, 32763, 1, 37, 4907620758454272, 3877654340307745, [16381, 3967, 47, 5], [1, 16381, 3967, 64983427, 47, 769907, 186449, 3054221069, 5, 81905, 19835, 324917135, 235, 3849535, 932245, 15271105345, 3, 49143, 11901, 194950281, 141, 2309721, 559347, 9162663207, 15, 245715, 59505, 974751405, 705, 11548605, 2796735, 45813316035], [20479, 23801, 18047])

/-- The root of chunk 50. -/
noncomputable def c50 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (16382, 16383, 1, 36, 299573968896, 236716582645, [8191, 3967, 47, 5], [1, 8191, 3967, 32493697, 47, 384977, 186449, 1527203759, 5, 40955, 19835, 162468485, 235, 1924885, 932245, 7636018795, 3, 24573, 11901, 97481091, 141, 1154931, 559347, 4581611277, 15, 122865, 59505, 487405455, 705, 5774655, 2796735, 22908056385], [])

/-- The root of chunk 51. -/
noncomputable def c51 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (18048, 36095, 0, 47, 114287405740106711040, 90301931614654373855, [18047, 16381, 5119, 31], [1, 18047, 16381, 295627907, 5119, 92382593, 83854339, 1513319255933, 31, 559457, 507811, 9164465117, 158689, 2863860383, 2599484509, 46912896933923], [])

/-- The root of chunk 52. -/
noncomputable def c52 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (18048, 32763, 1, 40, 6332413881876480, 5003708739106465, [16381, 5119, 47, 31], [1, 16381, 5119, 83854339, 47, 769907, 240593, 3941153933, 31, 507811, 158689, 2599484509, 1457, 23867117, 7458383, 122175771923, 3, 49143, 15357, 251563017, 141, 2309721, 721779, 11823461799, 93, 1523433, 476067, 7798453527, 4371, 71601351, 22375149, 366527315769], [23311, 30713])

/-- The root of chunk 53. -/
noncomputable def c53 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (327620, 655239, 0, 66, 186917907980408768845479213489192960, 147688553602801094734128228503095745, [327619, 131071, 24571, 23311], [1, 327619, 131071, 42941349949, 24571, 8049926449, 3220545541, 1055111909596879, 23311, 7637126509, 3055396081, 1001005808661139, 572774581, 187651835452639, 75074137106251], [524287])

/-- The root of chunk 54. -/
noncomputable def c54 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (327620, 524285, 0, 64, 570532653624347624825954500608, 450793615763435865240197389355, [131071, 24571, 23311, 16381, 5], [1, 131071, 24571, 3220545541, 23311, 3055396081, 572774581, 75074137106251, 16381, 2147074051, 402497551, 52755756507121, 381857491, 50050443202861, 9382620411361, 5, 655355, 122855, 16102727705, 116555, 15276980405, 2863872905, 375370685531255, 81905, 10735370255, 2012487755, 263778782535605, 1909287455, 250252216014305, 46913102056805], [])

/-- The root of chunk 55. -/
noncomputable def c55 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (20480, 40959, 0, 53, 155625403560996372480, 122969145075271507295, [20479, 16381, 6143, 47, 31], [1, 20479, 16381, 335466499, 6143, 125802497, 100628483, 2060770703357, 47, 962513, 769907, 15766925453, 288721, 5912717359, 4729538701, 96856223057779, 31, 634849, 507811, 10399461469, 190433, 3899877407, 3119482973, 63883891804067, 1457, 29837903, 23867117, 488774689043, 8950351, 183294238129, 146615699731, 3002542914791149], [24571, 23311])

/-- The root of chunk 56. -/
noncomputable def c56 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (20480, 32763, 0, 41, 7598896658251776, 6004645982483105, [16381, 6143, 47, 31, 5], [1, 16381, 6143, 100628483, 47, 769907, 288721, 4729538701, 31, 507811, 190433, 3119482973, 1457, 23867117, 8950351, 146615699731, 5, 81905, 30715, 503142415, 235, 3849535, 1443605, 23647693505, 155, 2539055, 952165, 15597414865, 7285, 119335585, 44751755, 733078498655], [24571, 23311])

/-- The root of chunk 57. -/
noncomputable def c57 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (5828, 11655, 1, 18, 53710848, 42449695, [5827, 5], [1, 5827, 5, 29135, 3, 17481, 15, 87405], [8191, 6143])

/-- The root of chunk 58. -/
noncomputable def c58 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (5828, 6017, 1, 16, 9216, 7285, [47, 31, 5], [1, 47, 31, 1457, 5, 235, 155, 7285, 3, 141, 93, 4371, 15, 705, 465, 21855], [])

/-- The root of chunk 59. -/
noncomputable def c59 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (3968, 7935, 1, 23, 36569088, 28899595, [3967, 47, 5], [1, 3967, 47, 186449, 5, 19835, 235, 932245, 3, 11901, 141, 559347, 15, 59505, 705, 2796735], [7933, 5119, 6143, 5639])

/-- The root of chunk 60. -/
noncomputable def c60 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (3968, 6017, 1, 16, 9216, 7285, [47, 31, 5], [1, 47, 31, 1457, 5, 235, 155, 7285, 3, 141, 93, 4371, 15, 705, 465, 21855], [5827, 5119, 5639])

/-- The root of chunk 61. -/
noncomputable def c61 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (786432, 1572863, 0, 86, 61724125572064121772973228032, 48769705890496730427876437585, [786431, 524287, 499711, 131071, 191, 5], [1, 786431, 524287, 412315549697, 499711, 392988221441, 261991981057, 131071, 103078297601, 68718821377, 65497620481, 191, 150208321, 100138817, 78752269992127, 95444801, 75060750295231, 50040468381887, 25034561, 19687954841791, 13125294883007, 12510045511871, 5, 3932155, 2621435, 2061577748485, 2498555, 1964941107205, 1309959905285, 655355, 515391488005, 343594106885, 327488102405, 955, 751041605, 500694085, 393761349960635, 477224005, 375303751476155, 250202341909435, 125172805, 98439774208955, 65626474415035, 62550227559355], [1048573, 1310719])

/-- The root of chunk 62. -/
noncomputable def c62 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (786432, 1048575, 1, 68, 78486284347615714738176, 62013966756774250287535, [524287, 499711, 131071, 191, 5], [1, 524287, 499711, 261991981057, 131071, 68718821377, 65497620481, 191, 100138817, 95444801, 50040468381887, 25034561, 13125294883007, 12510045511871, 5, 2621435, 2498555, 1309959905285, 655355, 343594106885, 327488102405, 955, 500694085, 477224005, 250202341909435, 125172805, 65626474415035, 62550227559355, 3, 1572861, 1499133, 785975943171, 393213, 206156464131, 196492861443, 573, 300416451, 286334403, 150121405145661, 75103683, 39375884649021, 37530136535613, 15, 7864305, 7495665, 3929879715855, 1966065, 1030782320655, 982464307215, 2865, 1502082255, 1431672015, 750607025728305, 375518415, 196879423245105, 187650682678065], [1048573])

/-- The root of chunk 63. -/
noncomputable def c63 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (488960, 977919, 1, 45, 146479687831388160, 115737462837950545, [488959, 131071, 61], [1, 488959, 131071, 64088345089, 61, 29826499, 7995331, 3909389050429, 3, 1466877, 393213, 192265035267, 183, 89479497, 23985993, 11728167151287], [524287, 499711, 786431])

/-- The root of chunk 64. -/
noncomputable def c64 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (488960, 524285, 1, 36, 299573968896, 236701774255, [131071, 191, 61, 5], [1, 131071, 191, 25034561, 61, 7995331, 11651, 1527108221, 5, 655355, 955, 125172805, 305, 39976655, 58255, 7635541105, 3, 393213, 573, 75103683, 183, 23985993, 34953, 4581324663, 15, 1966065, 2865, 375518415, 915, 119929965, 174765, 22906623315], [499711])

/-- The root of chunk 65. -/
noncomputable def c65 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (117120, 195585, 1, 19, 2285568, 1805905, [191, 61, 5], [1, 191, 61, 11651, 5, 955, 305, 58255, 3, 573, 183, 34953, 15, 2865, 915, 174765], [131071])

/-- The root of chunk 66. -/
noncomputable def c66 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (5844, 11687, 0, 35, 66745829204951040, 52748520652319435, [5843, 5119, 383], [1, 5843, 5119, 29910317, 383, 2237869, 1960577, 11455651411], [8191])

/-- The root of chunk 67. -/
noncomputable def c67 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (5844, 10239, 1, 33, 11421257564160, 9027643445545, [5119, 487, 383], [1, 5119, 487, 2492953, 383, 1960577, 186521, 954800999, 3, 15357, 1461, 7478859, 1149, 5881731, 559563, 2864402997], [8191, 6143])

/-- The root of chunk 68. -/
noncomputable def c68 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6144, 12287, 0, 34, 13705509076992, 10833524845865, [6143, 487, 383, 5], [1, 6143, 487, 2991641, 383, 2352769, 186521, 1145798503, 5, 30715, 2435, 14958205, 1915, 11763845, 932605, 5728992515], [8191, 9739])

/-- The root of chunk 69. -/
noncomputable def c69 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6144, 7793, 1, 23, 2230714368, 1763556055, [487, 383, 5], [1, 487, 383, 186521, 5, 2435, 1915, 932605, 3, 1461, 1149, 559563, 15, 7305, 5745, 2797815], [])

/-- The root of chunk 70. -/
noncomputable def c70 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2298, 4595, 0, 24, 5126181617664, 4050888258335, [2297, 487, 5], [1, 2297, 487, 1118639, 5, 11485, 2435, 5593195], [])

/-- The root of chunk 71. -/
noncomputable def c71 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (499424, 998847, 1, 67, 11457390493271857679655744850578168631787520, 9052754003328388828866560468622867926162335, [499423, 131071, 48991, 5113], [1, 499423, 131071, 65459872033, 48991, 24467232193, 6421299361, 3206944590768703, 5113, 2553549799, 670166023, 334696325704729, 250490983, 125100958202809, 32832103632793, 3, 1498269, 393213, 196379616099, 146973, 73401696579, 19263898083, 15339, 7660649397, 2010498069, 1004088977114187, 751472949, 375302874608427, 98496310898379], [524287, 786431, 587891])

/-- The root of chunk 72. -/
noncomputable def c72 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (499424, 524285, 1, 62, 22941209259610786985919268698697236480, 18126425902147856283884723908636302145, [131071, 48991, 15607, 5113], [1, 131071, 48991, 6421299361, 15607, 2045625097, 764602537, 100217219127127, 5113, 670166023, 250490983, 32832103632793, 79798591, 10459281120961, 3909412771681, 3, 393213, 146973, 19263898083, 46821, 6136875291, 2293807611, 300651657381381, 15339, 2010498069, 751472949, 98496310898379, 239395773, 31377843362883, 11728238315043], [])

/-- The root of chunk 73. -/
noncomputable def c73 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (249728, 262113, 0, 60, 2252757175293163545380782080, 1779965074892022582753839135, [8191, 6143, 2557, 1951, 1531], [1, 8191, 6143, 50317313, 2557, 20944387, 15707651, 128661369341, 1951, 15980641, 11984993, 98169077663, 4988707, 40862499037, 30645627101, 251018331584291, 1531, 12540421, 9404933, 77035806203, 3914767, 32065856497, 24048413681, 196980556461071, 2986981, 24466361371, 18349024283, 150296857902053, 7637710417, 62560486025647, 46918455091631], [262111])

/-- The root of chunk 74. -/
noncomputable def c74 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6144, 12287, 0, 47, 274994772374653753098240, 217307419715788375381985, [6143, 2557, 1951, 1531], [1, 6143, 2557, 15707651, 1951, 11984993, 4988707, 30645627101, 1531, 9404933, 3914767, 24048413681, 2986981, 18349024283, 7637710417, 46918455091631], [8191])

/-- The root of chunk 75. -/
noncomputable def c75 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6144, 10229, 1, 36, 44758263732853800960, 35374803795505188895, [2557, 1951, 1531], [1, 2557, 1951, 4988707, 1531, 3914767, 2986981, 7637710417, 3, 7671, 5853, 14966121, 4593, 11744301, 8960943, 22913131251], [8191])

/-- The root of chunk 76. -/
noncomputable def c76 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (524288, 1048575, 1, 77, 10981147594074149305148162054438749219061760, 8676468721371634817132454839475900011010295, [524287, 499423, 8191, 6121, 1279], [1, 524287, 499423, 261840986401, 8191, 4294434817, 4090773793, 2144739519610591, 6121, 3209160727, 3056968183, 1602728677760521, 50137111, 26286235514857, 25039626386953, 1279, 670563073, 638762017, 334894621606879, 10476289, 5492582130943, 5232099681247, 7828759, 4104516569833, 3909862306057, 64125364969, 3, 1572861, 1498269, 785522959203, 24573, 12883304451, 12272321379, 18363, 9627482181, 9170904549, 150411333, 78858706544571, 75118879160859, 3837, 2011689219, 1916286051, 1004683864820637, 31428867, 16477746392829, 15696299043741, 23486277, 12313549709499, 11729586918171, 192376094907], [1048573, 1048447, 783487, 786431, 982271])

/-- The root of chunk 77. -/
noncomputable def c77 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (524288, 998847, 1, 58, 20944876850269602403923343762280939520, 16549082318218141623066097079416235785, [499423, 8191, 6121, 1279], [1, 499423, 8191, 4090773793, 6121, 3056968183, 50137111, 25039626386953, 1279, 638762017, 10476289, 5232099681247, 7828759, 3909862306057, 64125364969, 3, 1498269, 24573, 12272321379, 18363, 9170904549, 150411333, 75118879160859, 3837, 1916286051, 31428867, 15696299043741, 23486277, 11729586918171, 192376094907], [783487, 786431, 982271])

/-- The root of chunk 78. -/
noncomputable def c78 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (786432, 1572863, 0, 90, 17291771850577708292645686592547363414343680, 13662654649499554767946797788375528402894615, [786431, 524287, 15607, 8191, 6121, 1279], [1, 786431, 524287, 412315549697, 15607, 12273828617, 8182547209, 8191, 6441656321, 4294434817, 3377276667568127, 127836937, 100534930201847, 67023244188919, 6121, 4813744151, 3209160727, 2523783479695337, 95530447, 75128104964657, 50085371466289, 50137111, 39429378340841, 26286235514857, 782489891377, 1279, 1005845249, 670563073, 527351588062463, 19961353, 15698226801143, 10465477880311, 10476289, 8238878434559, 5492582130943, 163503442423, 7828759, 6156778769129, 4104516569833, 122183441713, 64125364969, 1000804571071183], [1048573, 1048447])

/-- The root of chunk 79. -/
noncomputable def c79 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (786432, 1048575, 1, 72, 21987624932070043300178129313847050240, 17372985868435444136798775465839378665, [524287, 15607, 8191, 6121, 1279], [1, 524287, 15607, 8182547209, 8191, 4294434817, 127836937, 67023244188919, 6121, 3209160727, 95530447, 50085371466289, 50137111, 26286235514857, 782489891377, 1279, 670563073, 19961353, 10465477880311, 10476289, 5492582130943, 163503442423, 7828759, 4104516569833, 122183441713, 64125364969, 1000804571071183, 3, 1572861, 46821, 24547641627, 24573, 12883304451, 383510811, 201069732566757, 18363, 9627482181, 286591341, 150256114398867, 150411333, 78858706544571, 2347469674131, 3837, 2011689219, 59884059, 31396433640933, 31428867, 16477746392829, 490510327269, 23486277, 12313549709499, 366550325139, 192376094907, 3002413713213549], [1048573, 1048447, 982271])

/-- The root of chunk 80. -/
noncomputable def c80 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (383582208, 536866809, 1, 88, 12989275567444601709329671643307039514459883427594240, 10263131346457926503031217713202746957764583243858595, [67108351, 33548287, 6121, 1951, 1279], [1, 67108351, 33548287, 2251370219444737, 6121, 410770216471, 205349064727, 1951, 130928392801, 65452707937, 11942071, 801412692334921, 400636025282377, 1279, 85831580929, 42908259073, 7828759, 525375106866409, 262641453785833, 2495329, 167457414392479, 83714013451423, 15273908809, 3, 201325053, 100644861, 18363, 1232310649413, 616047194181, 5853, 392785178403, 196358123811, 35826213, 2404238077004763, 1201908075847131, 3837, 257494742787, 128724777219, 23486277, 1576125320599227, 787924361357499, 7485987, 502372243177437, 251142040354269, 45821726427], [536866807, 479103167])

/-- The root of chunk 81. -/
noncomputable def c81 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (31432704, 62865407, 0, 81, 181350909017728177288342503991293953137704960, 143289609446271135351330051587884422821587805, [31432703, 131071, 16381, 6121, 1951], [1, 31432703, 131071, 4119915814913, 16381, 514899107843, 2147074051, 6121, 192399575063, 802285591, 100268101, 3151697439107003, 13142240266171, 1951, 61325203553, 255719521, 31959331, 1004568159401693, 4188941473501, 11942071, 375371570947913, 1565259188041, 195623065051], [33548287])

/-- The root of chunk 82. -/
noncomputable def c82 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (31432704, 33554177, 1, 68, 5769497559539522189638616645621514240, 4558615574558482461763789502540854435, [131071, 16381, 6121, 1951, 1279], [1, 131071, 16381, 2147074051, 6121, 802285591, 100268101, 13142240266171, 1951, 255719521, 31959331, 4188941473501, 11942071, 1565259188041, 195623065051, 1279, 167639809, 20951299, 2746107711229, 7828759, 1026123270889, 128242901179, 2495329, 327065267359, 40875984349, 15273908809, 2001966501504439, 250201900200229, 3, 393213, 49143, 6441222153, 18363, 2406856773, 300804303, 39426720798513, 5853, 767158563, 95877993, 12566824420503, 35826213, 4695777564123, 586869195153, 3837, 502919427, 62853897, 8238323133687, 23486277, 3078369812667, 384728703537, 7485987, 981195802077, 122627953047, 45821726427, 750605700600687], [33548287])

/-- The root of chunk 83. -/
noncomputable def c83 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (783488, 1566975, 1, 84, 4515413982599426952052069126884161105532750397440, 3567736250737214907952188196200705947096385595555, [783487, 524287, 249727, 16381, 1279], [1, 783487, 524287, 410772048769, 249727, 195657858049, 130928619649, 16381, 12834300547, 8588345347, 4090777987, 3205071372700669, 2144741718470269, 1279, 1002079873, 670563073, 525377450375551, 319400833, 250246400444671, 167457704531071, 20951299, 16415070399613, 10984493698813, 5232105045373, 3, 2350461, 1572861, 1232316146307, 749181, 586973574147, 392785858947, 49143, 38502901641, 25765036041, 12272333961, 3837, 3006239619, 2011689219, 1576132351126653, 958202499, 750739201334013, 502373113593213, 62853897, 49245211198839, 32953481096439, 15696315136119], [1048573, 786431, 1498361, 982271])

/-- The root of chunk 84. -/
noncomputable def c84 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (783488, 1048575, 1, 77, 5763220346194743189496289830711078032506880, 4553663622673018069160290082925059314444765, [524287, 249727, 16381, 6121, 1279], [1, 524287, 249727, 130928619649, 16381, 8588345347, 4090777987, 2144741718470269, 6121, 3209160727, 1528578967, 801414080871529, 100268101, 52569261868987, 25039652058427, 1279, 670563073, 319400833, 167457704531071, 20951299, 10984493698813, 5232105045373, 7828759, 4104516569833, 1955052498793, 128242901179, 3, 1572861, 749181, 392785858947, 49143, 25765036041, 12272333961, 18363, 9627482181, 4585736901, 2404242242614587, 300804303, 157707785606961, 75118956175281, 3837, 2011689219, 958202499, 502373113593213, 62853897, 32953481096439, 15696315136119, 23486277, 12313549709499, 5865157496379, 384728703537], [1048573, 786431, 982271])

/-- The root of chunk 85. -/
noncomputable def c85 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (16382, 32763, 1, 51, 44017773128811051861866887249920, 34779742082981608912450423835485, [16381, 6121, 1951, 1279], [1, 16381, 6121, 100268101, 1951, 31959331, 11942071, 195623065051, 1279, 20951299, 7828759, 128242901179, 2495329, 40875984349, 15273908809, 250201900200229, 3, 49143, 18363, 300804303, 5853, 95877993, 35826213, 586869195153, 3837, 62853897, 23486277, 384728703537, 7485987, 122627953047, 45821726427, 750605700600687], [])

/-- The root of chunk 86. -/
noncomputable def c86 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (16382, 16383, 1, 50, 2686959658699246237447618560, 2123175757461791643516905185, [8191, 6121, 1951, 1279], [1, 8191, 6121, 50137111, 1951, 15980641, 11942071, 97817503561, 1279, 10476289, 7828759, 64125364969, 2495329, 20439239839, 15273908809, 125108587054519, 3, 24573, 18363, 150411333, 5853, 47941923, 35826213, 293452510683, 3837, 31428867, 23486277, 192376094907, 7485987, 61317719517, 45821726427, 375325761163557], [])

/-- The root of chunk 87. -/
noncomputable def c87 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (97928, 195855, 1, 49, 251187626207056606622698980857293905592320, 198471298320323280482237367254535725420305, [97927, 40927, 15607], [1, 97927, 40927, 4007858329, 15607, 1528346689, 638747689, 62550644940703, 3, 293781, 122781, 12023574987, 46821, 4585040067, 1916243067, 187651934822109], [131071])

/-- The root of chunk 88. -/
noncomputable def c88 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (97928, 163709, 1, 46, 2565023550027128161738205424978493440, 2026727034631136259481423583429858215, [40927, 15607, 12241], [1, 40927, 15607, 638747689, 12241, 500987407, 191045287, 7818910461049, 3, 122781, 46821, 1916243067, 36723, 1502962221, 573135861, 23456731383147], [131071, 146891])

/-- The root of chunk 89. -/
noncomputable def c89 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (24482, 48963, 1, 42, 1534326293778443893072584666104463360, 1212312276365354088214741631342301145, [24481, 15607, 1279], [1, 24481, 15607, 382074967, 1279, 31311199, 19961353, 488673882793, 3, 73443, 46821, 1146224901, 3837, 93933597, 59884059, 1466021648379], [40927])

/-- The root of chunk 90. -/
noncomputable def c90 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (24482, 31215, 1, 41, 62671607457660480886879530516480, 49520537411272173857879238239545, [15607, 12241, 1279], [1, 15607, 12241, 191045287, 1279, 19961353, 15656239, 244346922073, 3, 46821, 36723, 573135861, 3837, 59884059, 46968717, 733040766219], [])

/-- The root of chunk 91. -/
noncomputable def c91 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (8192, 16383, 1, 50, 2686959658699246237447618560, 2123175757461791643516905185, [8191, 6121, 1951, 1279], [1, 8191, 6121, 50137111, 1951, 15980641, 11942071, 97817503561, 1279, 10476289, 7828759, 64125364969, 2495329, 20439239839, 15273908809, 125108587054519, 3, 24573, 18363, 150411333, 5853, 47941923, 35826213, 293452510683, 3837, 31428867, 23486277, 192376094907, 7485987, 61317719517, 45821726427, 375325761163557], [16381, 12241, 15607])

/-- The root of chunk 92. -/
noncomputable def c92 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (8192, 12243, 1, 37, 327998005212310331719680, 259208369852495622453535, [6121, 1951, 1279], [1, 6121, 1951, 11942071, 1279, 7828759, 2495329, 15273908809, 3, 18363, 5853, 35826213, 3837, 23486277, 7485987, 45821726427], [12241])

/-- The root of chunk 93. -/
noncomputable def c93 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2619392, 5238783, 0, 89, 15166884256301343804578791578494365241180160, 11983714028060684049758823696289086126992555, [2619391, 131071, 16381, 6143, 3061, 1951], [1, 2619391, 131071, 343326197761, 16381, 42908243971, 2147074051, 6143, 16090918913, 805169153, 2109052832845823, 100628483, 263585342713853, 13189475895293, 3061, 8017955851, 401208331, 1050921491346421, 50142241, 131342134795231, 6572193670111, 18803723, 49254302792693, 2464622777333, 308023786463, 1951, 5110431841, 255719521, 669829411831711, 31959331, 83713983987421, 4188941473501, 11984993, 31393382799263, 1570885017503, 196326170333, 5972011, 15643031865301, 782757453781, 97827512191, 36686063573, 600954407389313], [4194271, 3995647])

/-- The root of chunk 94. -/
noncomputable def c94 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2619392, 4194273, 0, 78, 5790230807875012141969889034743316480, 4575000077522097330928763096570571605, [131071, 16381, 6143, 3061, 1951, 1279], [1, 131071, 16381, 2147074051, 6143, 805169153, 100628483, 13189475895293, 3061, 401208331, 50142241, 6572193670111, 18803723, 2464622777333, 308023786463, 1951, 255719521, 31959331, 4188941473501, 11984993, 1570885017503, 196326170333, 5972011, 782757453781, 97827512191, 36686063573, 600954407389313, 1279, 167639809, 20951299, 2746107711229, 7856897, 1029811346687, 128703829757, 3915019, 513145455349, 64131926239, 24049961717, 3152252532208907, 393962422886177, 2495329, 327065267359, 40875984349, 15328806047, 2009161937386337, 251101171855907, 7638202069, 1001146783385899, 125121388092289, 46921475309867], [4194271, 3995647])

/-- The root of chunk 95. -/
noncomputable def c95 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (24572, 49143, 0, 62, 66261236274906828779823971696640, 52356054907579642449067369426205, [24571, 8191, 3061, 1951, 1279], [1, 24571, 8191, 201261061, 3061, 75211831, 25072651, 616060107721, 1951, 47938021, 15980641, 392660330011, 5972011, 146738282281, 48916742101, 1201933270163671, 1279, 31426309, 10476289, 257412897019, 3915019, 96195931849, 32067920629, 787940877775159, 2495329, 61312728859, 20439239839, 502212562084069, 7638202069, 187678263037399, 62564513147179], [40927])

/-- The root of chunk 96. -/
noncomputable def c96 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (24572, 32765, 0, 60, 2696615508501824384658309120, 2130806841706875684712358855, [8191, 6143, 3061, 1951, 1279], [1, 8191, 6143, 50317313, 3061, 25072651, 18803723, 154021295093, 1951, 15980641, 11984993, 98169077663, 5972011, 48916742101, 36686063573, 300495546726443, 1279, 10476289, 7856897, 64355843327, 3915019, 32067920629, 24049961717, 196993236423947, 2495329, 20439239839, 15328806047, 125558250330977, 7638202069, 62564513147179, 46921475309867], [])

/-- The root of chunk 97. -/
noncomputable def c97 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (15608, 31215, 0, 63, 42088774856696474995746888744960, 33255502378519208811305784649985, [15607, 8191, 6143, 3061, 1279], [1, 15607, 8191, 127836937, 6143, 95873801, 50317313, 785302303991, 3061, 47773027, 25072651, 391308864157, 18803723, 293469704861, 154021295093, 2403810352516451, 1279, 19961353, 10476289, 163503442423, 7856897, 122622591479, 64355843327, 1004401646804489, 3915019, 61101701533, 32067920629, 500484037256803, 24049961717, 375347752517219, 196993236423947], [16381, 24571])

/-- The root of chunk 98. -/
noncomputable def c98 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (15608, 16383, 0, 60, 2696615508501824384658309120, 2130806841706875684712358855, [8191, 6143, 3061, 1951, 1279], [1, 8191, 6143, 50317313, 3061, 25072651, 18803723, 154021295093, 1951, 15980641, 11984993, 98169077663, 5972011, 48916742101, 36686063573, 300495546726443, 1279, 10476289, 7856897, 64355843327, 3915019, 32067920629, 24049961717, 196993236423947, 2495329, 20439239839, 15328806047, 125558250330977, 7638202069, 62564513147179, 46921475309867], [16381])

/-- The root of chunk 99. -/
noncomputable def c99 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2558, 5115, 1, 36, 44758263732853800960, 35374803795505188895, [2557, 1951, 1531], [1, 2557, 1951, 4988707, 1531, 3914767, 2986981, 7637710417, 3, 7671, 5853, 14966121, 4593, 11744301, 8960943, 22913131251], [5113, 3061])

/-- The root of chunk 100. -/
noncomputable def c100 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2558, 3903, 1, 35, 17497366588293120, 13834495031484235, [1951, 1531, 1279], [1, 1951, 1531, 2986981, 1279, 2495329, 1958149, 3820348699, 3, 5853, 4593, 8960943, 3837, 7485987, 5874447, 11461046097], [3061])

/-- The root of chunk 101. -/
noncomputable def c101 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1048574, 2097147, 1, 75, 79313978763155439627271033857042690426357137182556160, 62667837004212076762295709198921771209369679648076855, [1048573, 131071, 40903, 12241, 61], [1, 1048573, 131071, 137437511683, 40903, 42889781419, 5361197113, 12241, 12835582093, 1604440111, 1682372580511603, 500693623, 525013814349979, 65626413860233, 61, 63962953, 7995331, 8383688212663, 2495083, 2616276666559, 327033023893, 746701, 782970507673, 97870846771, 30542311003, 4003211245474213, 3, 3145719, 393213, 412312535049, 122709, 128669344257, 16083591339, 36723, 38506746279, 4813320333, 1502080869, 1575041443049937, 196879241580699, 183, 191888859, 23985993, 25151064637989, 7485249, 7848829999677, 981099071679, 2240103, 2348911523019, 293612540313, 91626933009], [1566847])

/-- The root of chunk 102. -/
noncomputable def c102 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1048574, 1048575, 1, 74, 75639848749974193168313379749109448094609571840, 59764877604336633465000251960446980047521421635, [524287, 131071, 40903, 12241, 61], [1, 524287, 131071, 68718821377, 40903, 21444911161, 5361197113, 2810805950783431, 12241, 6417797167, 1604440111, 841187092475857, 500693623, 262507157521801, 65626413860233, 61, 31981507, 7995331, 4191848103997, 2495083, 1308139580821, 327033023893, 746701, 391485627187, 97870846771, 30542311003, 4003211245474213, 3, 1572861, 393213, 206156464131, 122709, 64334733483, 16083591339, 36723, 19253391501, 4813320333, 2523561277427571, 1502080869, 787521472565403, 196879241580699, 183, 95944521, 23985993, 12575544311991, 7485249, 3924418742463, 981099071679, 2240103, 1174456881561, 293612540313, 91626933009], [])

/-- The root of chunk 103. -/
noncomputable def c103 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 262143, 1, 55, 144271562099407564484240302561015030087680, 113992675012610714103153906086641438844605, [131071, 40903, 12241, 61], [1, 131071, 40903, 5361197113, 12241, 1604440111, 500693623, 65626413860233, 61, 7995331, 2495083, 327033023893, 746701, 97870846771, 30542311003, 4003211245474213, 3, 393213, 122709, 16083591339, 36723, 4813320333, 1502080869, 196879241580699, 183, 23985993, 7485249, 981099071679, 2240103, 293612540313, 91626933009], [245417, 146891])

/-- The root of chunk 104. -/
noncomputable def c104 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 163613, 1, 38, 1100704666896114841340944691169853440, 869701726641367763297402980725266755, [40903, 12241, 61], [1, 40903, 12241, 500693623, 61, 2495083, 746701, 30542311003, 3, 122709, 36723, 1502080869, 183, 7485249, 2240103, 91626933009], [146891])

/-- The root of chunk 105. -/
noncomputable def c105 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6122, 12243, 1, 34, 2198126352951547839727534080, 1736993815560075074687745685, [6121, 5113, 61], [1, 6121, 5113, 31296673, 61, 373381, 311893, 1909097053, 3, 18363, 15339, 93890019, 183, 1120143, 935679, 5727291159], [8191, 12241, 6143])

/-- The root of chunk 106. -/
noncomputable def c106 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6122, 10227, 1, 33, 359053634915313270128640, 283776150230366782337485, [5113, 3061, 61], [1, 5113, 3061, 15650893, 61, 311893, 186721, 954704473, 3, 15339, 9183, 46952679, 183, 935679, 560163, 2864113419], [8191, 6143])

/-- The root of chunk 107. -/
noncomputable def c107 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (8192, 16383, 0, 57, 21633813425162508197952026050560, 17093851260825458211727298434685, [8191, 6143, 6121, 2557, 61], [1, 8191, 6143, 50317313, 6121, 50137111, 37601303, 307992272873, 2557, 20944387, 15707651, 128661369341, 15651397, 128200592827, 96146531771, 787536241736261, 61, 499651, 374723, 3069356093, 373381, 3058363771, 2293679483, 18787528645253, 155977, 1277607607, 958166711, 7848343529801, 954735217, 7820236162447, 5864938438031], [16381, 12241])

/-- The root of chunk 108. -/
noncomputable def c108 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (8192, 12287, 0, 44, 2640846365376282739007815680, 2086906514567874278076828035, [6143, 6121, 2557, 61], [1, 6143, 6121, 37601303, 2557, 15707651, 15651397, 96146531771, 61, 374723, 373381, 2293679483, 155977, 958166711, 954735217, 5864938438031], [12241])

/-- The root of chunk 109. -/
noncomputable def c109 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (749544, 1499087, 0, 101, 444984432634859705137754234844258229934595405951658934780559360, 351593328951523046192223397807922090283733413181883960877212945, [749543, 524287, 391711, 131071, 16381, 2557], [1, 749543, 524287, 392975650841, 391711, 293604238073, 205368985057, 131071, 98243350553, 68718821377, 51341952481, 16381, 12278263883, 8588345347, 6416617891, 3364149344218717, 2147074051, 1609324325408693, 1125683012976637, 841032523591261, 2557, 1916581451, 1340601859, 1004838739200437, 1001605027, 750746036752661, 525128494790749, 335148547, 251208247364021, 175714026260989, 131281372493917, 41886217, 31395520748831, 21960399052279, 16407291947287, 5490068348407], [1048573, 783421])

/-- The root of chunk 110. -/
noncomputable def c110 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (749544, 1048575, 1, 98, 593673530352934190838368707966788113752622135527279165440, 469076929477725822524155916082095477222432086193699308615, [524287, 391711, 131071, 31231, 16381, 2557], [1, 524287, 391711, 205368985057, 131071, 68718821377, 51341952481, 31231, 16374007297, 12233526241, 4093478401, 2146157510425087, 1603460517934111, 16381, 8588345347, 6416617891, 3364149344218717, 2147074051, 1125683012976637, 841032523591261, 511595011, 268222613532157, 200397393353821, 67055269686781, 2557, 1340601859, 1001605027, 525128494790749, 335148547, 175714026260989, 131281372493917, 79857667, 41868336658429, 31281126598237, 10467024271357, 41886217, 21960399052279, 16407291947287, 5490068348407, 1308148443127, 3, 1572861, 1175133, 616106955171, 393213, 206156464131, 154025857443, 93693, 49122021891, 36700578723, 12280435203, 49143, 25765036041, 19249853673, 6441222153, 3377049038929911, 2523097570773783, 1534785033, 804667840596471, 601192180061463, 201165809060343, 7671, 4021805577, 3004815081, 1575385484372247, 1005445641, 527142078782967, 393844117481751, 239573001, 125605009975287, 93843379794711, 31401072814071, 125658651, 65881197156837, 49221875841861, 16470205045221, 3924445329381], [1048573, 783421, 786431, 981887])

/-- The root of chunk 111. -/
noncomputable def c111 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (146892, 262143, 1, 74, 2890752380462276492661313715965391372801802240, 2284068986110701624765034133418386089883942695, [131071, 31231, 16381, 12241, 2557], [1, 131071, 31231, 4093478401, 16381, 2147074051, 511595011, 67055269686781, 12241, 1604440111, 382298671, 50108269106641, 200519821, 26282333458291, 6262434529651, 2557, 335148547, 79857667, 10467024271357, 41886217, 5490068348407, 1308148443127, 31300237, 4102553363827, 977537701747, 512729182297, 3, 393213, 93693, 12280435203, 49143, 6441222153, 1534785033, 201165809060343, 36723, 4813320333, 1146896013, 150324807319923, 601559463, 78847000374873, 18787303588953, 7671, 1005445641, 239573001, 31401072814071, 125658651, 16470205045221, 3924445329381, 93900711, 12307660091481, 2932613105241, 1538187546891], [245471])

/-- The root of chunk 112. -/
noncomputable def c112 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (24482, 48963, 1, 49, 17288131737923390819726977776861755473920, 13659848024437172662602941292572245788295, [24481, 16381, 2557, 61], [1, 24481, 16381, 401023261, 2557, 62597917, 41886217, 1025416478377, 61, 1493341, 999241, 24462418921, 155977, 3818472937, 2555059237, 62550405180997, 3, 73443, 49143, 1203069783, 7671, 187793751, 125658651, 3076249435131, 183, 4480023, 2997723, 73387256763, 467931, 11455418811, 7665177711, 187651215542991], [31231])

/-- The root of chunk 113. -/
noncomputable def c113 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (24482, 32763, 1, 48, 706156839225691970416100717950402560, 557977534595693503639677353562854695, [16381, 12241, 2557, 61], [1, 16381, 12241, 200519821, 2557, 41886217, 31300237, 512729182297, 61, 999241, 746701, 12231709081, 155977, 2555059237, 1909314457, 31276480120117, 3, 49143, 36723, 601559463, 7671, 125658651, 93900711, 1538187546891, 183, 2997723, 2240103, 36695127243, 467931, 7665177711, 5727943371, 93829440360351], [31231])

/-- The root of chunk 114. -/
noncomputable def c114 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2928, 5855, 0, 35, 67137395599280701440, 53071271506634386415, [2927, 2557, 1531], [1, 2927, 2557, 7484339, 1531, 4481237, 3914767, 11458523009], [5113, 3061])

/-- The root of chunk 115. -/
noncomputable def c115 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2928, 5115, 1, 31, 22929438387732480, 18131626753206145, [2557, 1531, 61], [1, 2557, 1531, 3914767, 61, 155977, 93391, 238800787, 3, 7671, 4593, 11744301, 183, 467931, 280173, 716402361], [5113, 3061])

/-- The root of chunk 116. -/
noncomputable def c116 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2928, 5855, 0, 34, 26246049882439680, 20755288035445595, [2927, 1531, 1279], [1, 2927, 1531, 4481237, 1279, 3743633, 1958149, 5731502123], [3061])

/-- The root of chunk 117. -/
noncomputable def c117 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2928, 3063, 1, 30, 8963814850560, 7090976438485, [1531, 1279, 61], [1, 1531, 1279, 1958149, 61, 93391, 78019, 119447089, 3, 4593, 3837, 5874447, 183, 280173, 234057, 358341267], [3061])

/-- The root of chunk 118. -/
noncomputable def c118 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (262112, 524223, 0, 76, 13857351422450660579387357528501705142247096320, 10949078509891330048447363827221685085622095055, [262111, 131071, 15607, 9187, 5113], [1, 262111, 131071, 34355150881, 15607, 4090766377, 2045625097, 536180839799767, 9187, 2408013757, 1204149277, 315620771143747, 143381509, 37581870705499, 18793157766139, 5113, 1340173543, 670166023, 175657886454553, 79798591, 20916088485601, 10459281120961, 46973131, 12312174339541, 6156815253301, 733109655517], [524221, 499423, 293983])

/-- The root of chunk 119. -/
noncomputable def c119 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (262112, 262143, 0, 71, 52868054199924690893157724669231874703360, 41772678406825085740191612817553193439505, [131071, 15607, 9187, 8191, 5113], [1, 131071, 15607, 2045625097, 9187, 1204149277, 143381509, 18793157766139, 8191, 1073602561, 127836937, 16755715169527, 75250717, 9863186727907, 1174437940219, 5113, 670166023, 79798591, 10459281120961, 46973131, 6156815253301, 733109655517, 41880583, 5489329894393, 653630258881, 384756916021], [])

/-- The root of chunk 120. -/
noncomputable def c120 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1952, 3903, 1, 33, 11421257564160, 9036247571185, [1951, 1279, 383], [1, 1951, 1279, 2495329, 383, 747233, 489857, 955711007, 3, 5853, 3837, 7485987, 1149, 2241699, 1469571, 2867133021], [2557, 2297])

/-- The root of chunk 121. -/
noncomputable def c121 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1952, 2559, 1, 28, 5851054080, 4631597935, [1279, 383, 61], [1, 1279, 383, 489857, 61, 78019, 23363, 29881277, 3, 3837, 1149, 1469571, 183, 234057, 70089, 89643831], [2557, 2297])

/-- The root of chunk 122. -/
noncomputable def c122 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (488, 767, 1, 20, 4571136, 3621265, [383, 61, 5], [1, 383, 61, 23363, 5, 1915, 305, 116815, 3, 1149, 183, 70089, 15, 5745, 915, 350445], [])

/-- The root of chunk 123. -/
noncomputable def c123 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (240, 479, 1, 17, 2856960, 2259745, [239, 61], [1, 239, 61, 14579, 3, 717, 183, 43737], [383])

/-- The root of chunk 124. -/
noncomputable def c124 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (240, 245, 2, 13, 11904, 9455, [61, 5], [1, 61, 5, 305, 3, 183, 15, 915, 9, 549, 45, 2745], [])

/-- The root of chunk 125. -/
noncomputable def c125 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (117428, 234855, 1, 27, 218867454443520, 172934027182435, [117427, 127], [1, 117427, 127, 14913229, 3, 352281, 381, 44739687], [131071, 195071])

/-- The root of chunk 126. -/
noncomputable def c126 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (117428, 121217, 1, 25, 1863843840, 1472693905, [947, 127, 31], [1, 947, 127, 120269, 31, 29357, 3937, 3728339, 3, 2841, 381, 360807, 93, 88071, 11811, 11185017], [])

/-- The root of chunk 127. -/
noncomputable def c127 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (17838, 31713, 2, 28, 1950351360, 1541118965, [991, 127, 79], [1, 991, 127, 125857, 79, 78289, 10033, 9942703, 3, 2973, 381, 377571, 237, 234867, 30099, 29828109, 9, 8919, 1143, 1132713, 711, 704601, 90297, 89484327], [18287, 22751])

/-- The root of chunk 128. -/
noncomputable def c128 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (80264, 160527, 0, 47, 24396713655116821954560, 19276605462424923633145, [80263, 16381, 1151, 31], [1, 80263, 16381, 1314788203, 1151, 92382713, 18854531, 1513321221653, 31, 2488153, 507811, 40758434293, 35681, 2863864103, 584490461, 46912957871243], [131071])

/-- The root of chunk 129. -/
noncomputable def c129 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (80264, 131049, 0, 44, 303955866330071040, 240168015927948415, [16381, 1151, 127, 79, 31], [1, 16381, 1151, 18854531, 127, 2080387, 146177, 2394525437, 79, 1294099, 90929, 1489507949, 10033, 164350573, 11547983, 189167509523, 31, 507811, 35681, 584490461, 3937, 64491997, 4531487, 74230288547, 2449, 40117069, 2818799, 46174746419, 311023, 5094867763, 357987473, 5864192795213], [])

/-- The root of chunk 130. -/
noncomputable def c130 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (10112, 20223, 0, 58, 1488957590803096535040, 1176481305582002566715, [10111, 8191, 6143, 1487, 127], [1, 10111, 8191, 82819201, 6143, 62111873, 50317313, 508758351743, 1487, 15035057, 12180017, 123152151887, 9134641, 92360355151, 74821844431, 756523669041841, 127, 1284097, 1040257, 10518038527, 780161, 7888207871, 6390298751, 64612310671361, 188849, 1909452239, 1546862159, 15640323289649, 1160099407, 11729765104177, 9502374242737], [16381])

/-- The root of chunk 131. -/
noncomputable def c131 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (10112, 16383, 0, 51, 147246597191761920, 116356572602314565, [8191, 6143, 1487, 127, 79], [1, 8191, 6143, 50317313, 1487, 12180017, 9134641, 74821844431, 127, 1040257, 780161, 6390298751, 188849, 1546862159, 1160099407, 9502374242737, 79, 647089, 485297, 3975067727, 117473, 962221343, 721636639, 5910925710049, 10033, 82180303, 61632719, 504833601329, 14919071, 122202110561, 91647853153, 750687565176223], [16381])

/-- The root of chunk 132. -/
noncomputable def c132 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 262143, 0, 70, 59235356915648174487736386846720, 46803267526212387852603830724695, [131071, 126943, 36551, 8191, 79], [1, 131071, 126943, 16638545953, 36551, 4790776121, 4639893593, 608155493128103, 8191, 1073602561, 1039790113, 136286329901023, 299389241, 39241247207111, 38005368420263, 79, 10354609, 10028497, 1314445130287, 2887529, 378471313559, 366551593847, 647089, 84814602319, 82143418927, 23651750039, 3100058529361769, 3002424105200777], [146203, 262111])

/-- The root of chunk 133. -/
noncomputable def c133 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 253887, 0, 53, 451929908108888049985781760, 357083317638626300650821545, [126943, 36551, 8191, 79], [1, 126943, 36551, 4639893593, 8191, 1039790113, 299389241, 38005368420263, 79, 10028497, 2887529, 366551593847, 647089, 82143418927, 23651750039, 3002424105200777], [146203])

/-- The root of chunk 134. -/
noncomputable def c134 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (524288, 1048575, 0, 90, 33615602194671970670993358491846577393500160, 26560495179694636289329863216590251599134405, [524287, 524221, 131071, 36551, 3967, 79], [1, 524287, 524221, 274842255427, 131071, 68718821377, 68710170691, 36551, 19163214137, 19160801771, 4790776121, 2511741640150727, 2511425448926741, 3967, 2079846529, 2079584707, 1090299227278909, 519958657, 272607564402559, 272573247131197, 144997817, 76020470481479, 76010900625557, 19005008872007, 79, 41418673, 41413459, 21712538178733, 10354609, 5428786888783, 5428103484589, 2887529, 1513893916823, 1513703339909, 378471313559, 313393, 164307875791, 164287191853, 41076733903, 11454827543, 1501395700888553], [1048573])

/-- The root of chunk 135. -/
noncomputable def c135 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (262112, 524223, 0, 70, 122308245146476984428799784386560, 96639052602845806325940324989015, [262111, 131071, 36551, 3967, 79], [1, 262111, 131071, 34355150881, 36551, 9580419161, 4790776121, 1255715119851431, 3967, 1039794337, 519958657, 136286883544927, 144997817, 38005522811687, 19005008872007, 79, 20706769, 10354609, 2714056919599, 2887529, 756853113719, 378471313559, 313393, 82143752623, 41076733903, 11454827543, 3002436302123273, 1501395700888553], [524221])

/-- The root of chunk 136. -/
noncomputable def c136 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (262112, 262143, 0, 65, 466625889491808785667194880, 368695142908331990362633865, [131071, 36551, 8191, 3967, 79], [1, 131071, 36551, 4790776121, 8191, 1073602561, 299389241, 39241247207111, 3967, 519958657, 144997817, 19005008872007, 32493697, 4258981359487, 1187677119047, 79, 10354609, 2887529, 378471313559, 647089, 84814602319, 23651750039, 3100058529361769, 313393, 41076733903, 11454827543, 1501395700888553, 2567002063, 336459527399473, 93826492404713], [])

/-- The root of chunk 137. -/
noncomputable def c137 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (36552, 73103, 0, 48, 3560073009428472791040, 2812942168048858941815, [36551, 8191, 3967, 79], [1, 36551, 8191, 299389241, 3967, 144997817, 32493697, 1187677119047, 79, 2887529, 647089, 23651750039, 313393, 11454827543, 2567002063, 93826492404713], [])

/-- The root of chunk 138. -/
noncomputable def c138 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (36552, 65529, 1, 45, 97397488767467520, 76959376434266065, [8191, 3967, 1523, 79], [1, 8191, 3967, 32493697, 1523, 12474893, 6041741, 49487900531, 79, 647089, 313393, 2567002063, 120317, 985516547, 477297539, 3909544141949, 3, 24573, 11901, 97481091, 4569, 37424679, 18125223, 148463701593, 237, 1941267, 940179, 7701006189, 360951, 2956549641, 1431892617, 11728632425847], [])

/-- The root of chunk 139. -/
noncomputable def c139 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (7934, 15867, 1, 33, 94330038559703040, 74535311104020595, [7933, 1523, 79], [1, 7933, 1523, 12081959, 79, 626707, 120317, 954474761, 3, 23799, 4569, 36245877, 237, 1880121, 360951, 2863424283], [8191, 10111, 9137])

/-- The root of chunk 140. -/
noncomputable def c140 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (7934, 7935, 1, 32, 11889341890560, 9395602055215, [3967, 1523, 79], [1, 3967, 1523, 6041741, 79, 313393, 120317, 477297539, 3, 11901, 4569, 18125223, 237, 940179, 360951, 1431892617], [])

/-- The root of chunk 141. -/
noncomputable def c141 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2096894, 4193787, 1, 107, 2826874264159966215840451838439968338591108231090667520, 2233580750628114212536976742297075033627584810690362705, [2096893, 524287, 194911, 131071, 63487, 10111], [1, 2096893, 524287, 1099373740291, 194911, 408707511523, 102189303457, 131071, 274841862403, 68718821377, 25547179681, 63487, 133125445891, 33285408769, 12374314657, 8321304577, 4362751812761599, 1621913796407647, 10111, 21201685123, 5301065857, 1970745121, 4132441649009053, 1033236047253727, 1325258881, 2778926070756733, 694816002942847, 258307533754591, 641917057, 1346031383403901, 336548768063359, 125116695496927, 84136710578047, 3, 6290679, 1572861, 3298121220873, 584733, 1226122534569, 306567910371, 393213, 824525587209, 206156464131, 76641539043, 190461, 399376337673, 99856226307, 37122943971, 24963913731, 30333, 63605055369, 15903197571, 5912235363, 3099708141761181, 3975776643, 2084448008828541, 774922601263773, 1925751171, 4038094150211703, 1009646304190077, 375350086490781, 252410131734141], [3145721])

/-- The root of chunk 142. -/
noncomputable def c142 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2096894, 2096895, 1, 106, 1348124542375516461890992982210816731122845614080, 1065185849076759859724352526474681842911195187685, [1048447, 524287, 194911, 131071, 63487, 10111], [1, 1048447, 524287, 549687132289, 194911, 204353853217, 102189303457, 131071, 137420996737, 68718821377, 25547179681, 63487, 66562754689, 33285408769, 12374314657, 8321304577, 4362751812761599, 1621913796407647, 10111, 10600847617, 5301065857, 1970745121, 2066221809877087, 1033236047253727, 1325258881, 1389463698007807, 694816002942847, 258307533754591, 641917057, 673016012660479, 336548768063359, 125116695496927, 84136710578047, 3, 3145341, 1572861, 1649061396867, 584733, 613061559651, 306567910371, 393213, 412262990211, 206156464131, 76641539043, 190461, 199688264067, 99856226307, 37122943971, 24963913731, 30333, 31802542851, 15903197571, 5912235363, 3099708141761181, 3975776643, 4168391094023421, 2084448008828541, 774922601263773, 1925751171, 2019048037981437, 1009646304190077, 375350086490781, 252410131734141], [])

/-- The root of chunk 143. -/
noncomputable def c143 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1048448, 2096895, 1, 106, 1348124542375516461890992982210816731122845614080, 1065185849076759859724352526474681842911195187685, [1048447, 524287, 194911, 131071, 63487, 10111], [1, 1048447, 524287, 549687132289, 194911, 204353853217, 102189303457, 131071, 137420996737, 68718821377, 25547179681, 63487, 66562754689, 33285408769, 12374314657, 8321304577, 4362751812761599, 1621913796407647, 10111, 10600847617, 5301065857, 1970745121, 2066221809877087, 1033236047253727, 1325258881, 1389463698007807, 694816002942847, 258307533754591, 641917057, 673016012660479, 336548768063359, 125116695496927, 84136710578047, 3, 3145341, 1572861, 1649061396867, 584733, 613061559651, 306567910371, 393213, 412262990211, 206156464131, 76641539043, 190461, 199688264067, 99856226307, 37122943971, 24963913731, 30333, 31802542851, 15903197571, 5912235363, 3099708141761181, 3975776643, 4168391094023421, 2084448008828541, 774922601263773, 1925751171, 2019048037981437, 1009646304190077, 375350086490781, 252410131734141], [2096893, 1048573])

/-- The root of chunk 144. -/
noncomputable def c144 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1048448, 1048575, 1, 99, 1285828712893263625750626623552924638248960, 1015965374574737549656160517865644942387355, [524287, 194911, 131071, 63487, 10111, 8191], [1, 524287, 194911, 102189303457, 131071, 68718821377, 25547179681, 63487, 33285408769, 12374314657, 8321304577, 4362751812761599, 1621913796407647, 10111, 5301065857, 1970745121, 1033236047253727, 1325258881, 694816002942847, 258307533754591, 641917057, 336548768063359, 125116695496927, 84136710578047, 8191, 4294434817, 1596516001, 837032584616287, 1073602561, 562875865899007, 209256948767071, 520022017, 272640783226879, 101358011355487, 68159805790207, 82819201, 43421030434687, 16142373286111, 10855195494271, 5257942613887, 3, 1572861, 584733, 306567910371, 393213, 206156464131, 76641539043, 190461, 99856226307, 37122943971, 24963913731, 30333, 15903197571, 5912235363, 3099708141761181, 3975776643, 2084448008828541, 774922601263773, 1925751171, 1009646304190077, 375350086490781, 252410131734141, 24573, 12883304451, 4789548003, 2511097753848861, 3220807683, 1688627597697021, 627770846301213, 1560066051, 817922349680637, 304074034066461, 204479417370621, 248457603, 130263091304061, 48427119858333, 32565586482813, 15773827841661], [1048573])

/-- The root of chunk 145. -/
noncomputable def c145 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (524222, 1048443, 1, 81, 1728927456627008908208642787015546623754240, 1366070553198061455483321014165261672104465, [524221, 131071, 63487, 10111, 6091], [1, 524221, 131071, 68710170691, 63487, 33281218627, 8321304577, 4362202606659517, 10111, 5300398531, 1325258881, 694728535856701, 641917057, 336506401537597, 84136710578047, 6091, 3193030111, 798353461, 418513649678881, 386699317, 202715902657057, 50685066178507, 61586101, 32284727452321, 8072151844171, 3909916794187, 3, 1572663, 393213, 206130512073, 190461, 99843655881, 24963913731, 30333, 15901195593, 3975776643, 2084185607570103, 1925751171, 1009519204612791, 252410131734141, 18273, 9579090333, 2395060383, 1255540949036643, 1160097951, 608147707971171, 152055198535521, 184758303, 96854182356963, 24216455532513, 11729750382561], [524287, 786431])

/-- The root of chunk 146. -/
noncomputable def c146 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (524222, 524223, 1, 80, 3298082599789800710784062452578385920, 2605905816817833424230088100563048165, [262111, 131071, 63487, 10111, 6091], [1, 262111, 131071, 34355150881, 63487, 16640641057, 8321304577, 2181105463982047, 10111, 2650204321, 1325258881, 347364930557791, 641917057, 168253521727327, 84136710578047, 6091, 1596518101, 798353461, 209257224016171, 386699317, 101358144678187, 50685066178507, 61586101, 16142394519211, 8072151844171, 3909916794187, 3, 786333, 393213, 103065452643, 190461, 49921923171, 24963913731, 30333, 7950612963, 3975776643, 1042094791673373, 1925751171, 504760565181981, 252410131734141, 18273, 4789554303, 2395060383, 627771672048513, 1160097951, 304074434034561, 152055198535521, 184758303, 48427183557633, 24216455532513, 11729750382561], [])

/-- The root of chunk 147. -/
noncomputable def c147 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 262143, 1, 75, 12582722652109787841777799004160, 9941993341820196116264056451515, [131071, 63487, 10111, 8191, 6091], [1, 131071, 63487, 8321304577, 10111, 1325258881, 641917057, 84136710578047, 8191, 1073602561, 520022017, 68159805790207, 82819201, 10855195494271, 5257942613887, 6091, 798353461, 386699317, 50685066178507, 61586101, 8072151844171, 3909916794187, 49891381, 6539313199051, 3167454105547, 504451753291, 3, 393213, 190461, 24963913731, 30333, 3975776643, 1925751171, 252410131734141, 24573, 3220807683, 1560066051, 204479417370621, 248457603, 32565586482813, 15773827841661, 18273, 2395060383, 1160097951, 152055198535521, 184758303, 24216455532513, 11729750382561, 149674143, 19617939597153, 9502362316641, 1513355259873], [262111, 194911, 196583])

/-- The root of chunk 148. -/
noncomputable def c148 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 253949, 1, 58, 95998555390241911634657280, 75851968336399326443408965, [63487, 10111, 8191, 6091], [1, 63487, 10111, 641917057, 8191, 520022017, 82819201, 5257942613887, 6091, 386699317, 61586101, 3909916794187, 49891381, 3167454105547, 504451753291, 3, 190461, 30333, 1925751171, 24573, 1560066051, 248457603, 15773827841661, 18273, 1160097951, 184758303, 11729750382561, 149674143, 9502362316641, 1513355259873], [194911, 196583])

/-- The root of chunk 149. -/
noncomputable def c149 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (262112, 524223, 0, 84, 964253813535344454210514771135437534658560, 761882048571288612991072788915807943938095, [262111, 253951, 131071, 73091, 10111], [1, 262111, 253951, 66563350561, 131071, 34355150881, 33285611521, 73091, 19157955101, 18561532541, 9580110461, 2511052333043171, 2432878631681411, 10111, 2650204321, 2567698561, 673022037522271, 1325258881, 347364930557791, 336550818088831, 739023101, 193706084026211, 187675655522051, 96864496871171], [524221, 507901, 292363])

/-- The root of chunk 150. -/
noncomputable def c150 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (262112, 507903, 0, 79, 3678785456352034451724891539248250880, 2906715279294988050829888058554612145, [253951, 131071, 73091, 10111, 8191], [1, 253951, 131071, 33285611521, 73091, 18561532541, 9580110461, 2432878631681411, 10111, 2567698561, 1325258881, 336550818088831, 739023101, 187675655522051, 96864496871171, 8191, 2080112641, 1073602561, 272642443968511, 598688381, 152037513043331, 78470684786051, 82819201, 21032018913151, 10855195494271, 6053338220291], [507901, 292363])

/-- The root of chunk 151. -/
noncomputable def c151 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (194912, 389823, 1, 69, 38629719593750361766264402083840, 30522845058791819509775914864795, [194911, 131071, 10111, 8191, 31], [1, 194911, 131071, 25547179681, 10111, 1970745121, 1325258881, 258307533754591, 8191, 1596516001, 1073602561, 209256948767071, 82819201, 16142373286111, 10855195494271, 31, 6042241, 4063201, 791962570111, 313441, 61093098751, 41083025311, 253921, 49491996031, 33281679391, 2567395231, 500413571869441, 336511060322401, 3, 584733, 393213, 76641539043, 30333, 5912235363, 3975776643, 774922601263773, 24573, 4789548003, 3220807683, 627770846301213, 248457603, 48427119858333, 32565586482813, 93, 18126723, 12189603, 2375887710333, 940323, 183279296253, 123249075933, 761763, 148475988093, 99845038173, 7702185693, 1501240715608323, 1009533180967203], [262111, 253951, 196583])

/-- The root of chunk 152. -/
noncomputable def c152 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (194912, 262143, 1, 64, 198190565966951043374776320, 156598883894658687861515845, [131071, 10111, 8191, 6091, 31], [1, 131071, 10111, 1325258881, 8191, 1073602561, 82819201, 10855195494271, 6091, 798353461, 61586101, 8072151844171, 49891381, 6539313199051, 504451753291, 31, 4063201, 313441, 41083025311, 253921, 33281679391, 2567395231, 336511060322401, 188821, 24748957291, 1909169131, 250236707169301, 1546632811, 202718709170581, 15638004352021, 3, 393213, 30333, 3975776643, 24573, 3220807683, 248457603, 32565586482813, 18273, 2395060383, 184758303, 24216455532513, 149674143, 19617939597153, 1513355259873, 93, 12189603, 940323, 123249075933, 761763, 99845038173, 7702185693, 1009533180967203, 566463, 74246871873, 5727507393, 750710121507903, 4639898433, 608156127511743, 46914013056063], [262111, 253951, 196583])

/-- The root of chunk 153. -/
noncomputable def c153 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (73092, 146183, 0, 49, 110520514279604993151467520, 87326479715150553169549745, [73091, 10111, 8191, 31], [1, 73091, 10111, 739023101, 8191, 598688381, 82819201, 6053338220291, 31, 2265821, 313441, 22909716131, 253921, 18559339811, 2567395231, 187653484829021], [131071])

/-- The root of chunk 154. -/
noncomputable def c154 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (73092, 80889, 1, 47, 1512074020133598658560, 1194763783710040267195, [10111, 8191, 6091, 31], [1, 10111, 8191, 82819201, 6091, 61586101, 49891381, 504451753291, 31, 313441, 253921, 2567395231, 188821, 1909169131, 1546632811, 15638004352021, 3, 30333, 24573, 248457603, 18273, 184758303, 149674143, 1513355259873, 93, 940323, 761763, 7702185693, 566463, 5727507393, 4639898433, 46914013056063], [])

/-- The root of chunk 155. -/
noncomputable def c155 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (10112, 20223, 0, 56, 1524980758322526289920, 1204963704372151922735, [10111, 8191, 6143, 1523, 31], [1, 10111, 8191, 82819201, 6143, 62111873, 50317313, 508758351743, 1523, 15399053, 12474893, 126133643123, 9355789, 94596382579, 76633267699, 774838969704589, 31, 313441, 253921, 2567395231, 190433, 1925468063, 1559836703, 15771508904033, 47213, 477370643, 386721683, 3910142936813, 290029459, 2932487859949, 2375631298669], [16381])

/-- The root of chunk 156. -/
noncomputable def c156 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (10112, 16383, 0, 49, 150809014865756160, 119173544097730385, [8191, 6143, 1523, 79, 31], [1, 8191, 6143, 50317313, 1523, 12474893, 9355789, 76633267699, 79, 647089, 485297, 3975067727, 120317, 985516547, 739107331, 6054028148221, 31, 253921, 190433, 1559836703, 47213, 386721683, 290029459, 2375631298669, 2449, 20059759, 15044207, 123227099537, 3729827, 30551012957, 22912327261, 187674872594851], [16381])

/-- The root of chunk 157. -/
noncomputable def c157 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (10112, 20223, 0, 46, 2268111030200397987840, 1792243751725273012865, [10111, 9137, 8191, 31], [1, 10111, 9137, 92384207, 8191, 82819201, 74841167, 756719039537, 31, 313441, 283247, 2863910417, 253921, 2567395231, 2320076177, 23458290225647], [16381])

/-- The root of chunk 158. -/
noncomputable def c158 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6092, 12183, 1, 27, 18253495664640, 14426168923195, [6091, 79, 31], [1, 6091, 79, 481189, 31, 188821, 2449, 14916859, 3, 18273, 237, 1443567, 93, 566463, 7347, 44750577], [8191, 10111, 6143, 7583, 11903])

/-- The root of chunk 159. -/
noncomputable def c159 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6092, 6093, 1, 25, 2996305920, 2368440145, [1523, 79, 31], [1, 1523, 79, 120317, 31, 47213, 2449, 3729827, 3, 4569, 237, 360951, 93, 141639, 7347, 11189481], [])

/-- The root of chunk 160. -/
noncomputable def c160 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (2844, 4065, 2, 23, 1966080, 1555115, [127, 79, 31], [1, 127, 79, 10033, 31, 3937, 2449, 311023, 3, 381, 237, 30099, 93, 11811, 7347, 933069, 9, 1143, 711, 90297, 279, 35433, 22041, 2799207], [3967])

/-- The root of chunk 161. -/
noncomputable def c161 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1152, 2303, 0, 30, 2264924160, 1789937365, [1151, 127, 79, 31], [1, 1151, 127, 146177, 79, 90929, 10033, 11547983, 31, 35681, 3937, 4531487, 2449, 2818799, 311023, 357987473], [])

/-- The root of chunk 162. -/
noncomputable def c162 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (1152, 2033, 2, 23, 1966080, 1555115, [127, 79, 31], [1, 127, 79, 10033, 31, 3937, 2449, 311023, 3, 381, 237, 30099, 93, 11811, 7347, 933069, 9, 1143, 711, 90297, 279, 35433, 22041, 2799207], [1523, 1487])

/-- The root of chunk 163. -/
noncomputable def c163 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (744, 1487, 1, 20, 1805598720, 1428391495, [743, 157], [1, 743, 157, 116651, 3, 2229, 471, 349953], [941])

/-- The root of chunk 164. -/
noncomputable def c164 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (744, 1257, 2, 17, 2426880, 1922465, [157, 31], [1, 157, 31, 4867, 3, 471, 93, 14601, 9, 1413, 279, 43803], [991, 941, 1151])

/-- The root of chunk 165. -/
noncomputable def c165 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (384, 767, 0, 29, 1132462080, 895758485, [383, 191, 79, 31], [1, 383, 191, 73153, 79, 30257, 15089, 5779087, 31, 11873, 5921, 2267743, 2449, 937967, 467759, 179151697], [631])

/-- The root of chunk 166. -/
noncomputable def c166 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (384, 765, 1, 22, 2949120, 2338795, [191, 79, 31], [1, 191, 79, 15089, 31, 5921, 2449, 467759, 3, 573, 237, 45267, 93, 17763, 7347, 1403277], [631, 743])

/-- The root of chunk 167. -/
noncomputable def c167 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (80, 159, 2, 16, 15360, 12245, [79, 31], [1, 79, 31, 2449, 3, 237, 93, 7347, 9, 711, 279, 22041], [127, 157])

/-- The root of chunk 168. -/
noncomputable def c168 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (80, 125, 2, 12, 192, 155, [31, 5], [1, 31, 5, 155, 3, 93, 15, 465, 9, 279, 45, 1395], [89])

/-- The root of chunk 169. -/
noncomputable def c169 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (131072, 262143, 0, 60, 1573684080808795318517760, 1243413686142045087331085, [131071, 16381, 191, 157, 127, 47], [1, 131071, 16381, 2147074051, 191, 25034561, 3128771, 410091143741, 157, 20578147, 2571817, 337090626007, 29987, 3930426077, 491217047, 64384309567337, 127, 16646017, 2080387, 272678404477, 24257, 3179389247, 397353917, 52081575255107, 19939, 2613424669, 326620759, 42810509502889, 3808349, 499164111779, 62384564969, 47, 6160337, 769907, 100912480397, 8977, 1176624367, 147052237, 19274283755827, 7379, 967172909, 120875399, 15843259422329, 1409389, 184730025619, 23087201209, 3026062549664839, 5969, 782362799, 97778189, 12815885010419, 1140079, 149431294609, 18675634099, 2447834036990029, 937133, 122830959443, 15351175673, 2012093946635783, 178992403, 23460713253613, 2932074553543], [])

/-- The root of chunk 170. -/
noncomputable def c170 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6008, 12015, 1, 34, 1655241127189712732160, 1308281147002521401305, [6007, 2503, 127], [1, 6007, 2503, 15035521, 127, 762889, 317881, 1909511167, 3, 18021, 7509, 45106563, 381, 2288667, 953643, 5728533501], [8191, 6143])

/-- The root of chunk 171. -/
noncomputable def c171 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6008, 10013, 1, 31, 275506179625451520, 217792766273101615, [2503, 751, 127], [1, 2503, 751, 1879753, 127, 317881, 95377, 238728631, 3, 7509, 2253, 5639259, 381, 953643, 286131, 716185893], [8191, 6143, 9011])

/-- The root of chunk 172. -/
noncomputable def c172 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (190754, 381507, 0, 74, 3976298940842795518573158249098158811381760, 3141781886819267606536019487787756856154095, [190753, 131071, 8191, 6121, 5023], [1, 190753, 131071, 25002186463, 8191, 1562457823, 1073602561, 204792909318433, 6121, 1167599113, 802285591, 153038383340023, 50137111, 9563804334583, 6571521275881, 5023, 958152319, 658369633, 125585982603649, 41143393, 7848225644929, 5392705663903, 30745783, 5864850344599, 4029880523593, 251838708553], [262111])

/-- The root of chunk 173. -/
noncomputable def c173 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (190754, 262143, 0, 73, 20845166763699820284623956766820925440, 16470419268998482889055582285928697615, [131071, 8191, 6121, 5023, 751, 127], [1, 131071, 8191, 1073602561, 6121, 802285591, 50137111, 6571521275881, 5023, 658369633, 41143393, 5392705663903, 30745783, 4029880523593, 251838708553, 751, 98434321, 6151441, 806275523311, 4596871, 602516478841, 37652970361, 3772273, 494435594383, 30898688143, 4049921953591153, 23090083033, 3026440273218343, 189130870123303, 127, 16646017, 1040257, 136347525247, 777367, 101890270057, 6367413097, 834583202036887, 637921, 83612943391, 5225210911, 684873619315681, 3904714441, 511794826496311, 31983515986231, 95377, 12501158767, 781233007, 102396991460497, 583802617, 76519592812807, 4781927235847, 479078671, 62793320486641, 3924133394161, 2932440545191], [262111])

/-- The root of chunk 174. -/
noncomputable def c174 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (5024, 10047, 0, 42, 3171116363714132422164480, 2506332792294034488847415, [5023, 3061, 751, 127], [1, 5023, 3061, 15375403, 751, 3772273, 2298811, 11546927653, 127, 637921, 388747, 1952676181, 95377, 479078671, 291948997, 1466459811931], [8191, 6121, 6007])

/-- The root of chunk 175. -/
noncomputable def c175 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (5024, 6123, 0, 37, 631193543732908523520, 498971290522403840105, [3061, 751, 157, 127], [1, 3061, 751, 2298811, 157, 480577, 117907, 360913327, 127, 388747, 95377, 291948997, 19939, 61033279, 14974189, 45835992529], [6121, 6007])

/-- The root of chunk 176. -/
noncomputable def c176 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (314, 627, 1, 24, 146311741440, 115862438455, [313, 127, 47], [1, 313, 127, 39751, 47, 14711, 5969, 1868297, 3, 939, 381, 119253, 141, 44133, 17907, 5604891], [383, 563])

/-- The root of chunk 177. -/
noncomputable def c177 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (314, 315, 1, 23, 465960960, 370167535, [157, 127, 47], [1, 157, 127, 19939, 47, 7379, 5969, 937133, 3, 471, 381, 59817, 141, 22137, 17907, 2811399], [])

/-- The root of chunk 178. -/
noncomputable def c178 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (32, 63, 2, 12, 192, 155, [31, 5], [1, 31, 5, 155, 3, 93, 15, 465, 9, 279, 45, 1395], [61, 47, 59])

/-- The root of chunk 179. -/
noncomputable def c179 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (32, 41, 2, 7, 6, 5, [5], [1, 5, 3, 15, 9, 45], [])

/-- The root of chunk 180. -/
noncomputable def c180 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (734, 1467, 0, 35, 41723613878943744, 33033312311286551, [733, 127, 61, 47, 43], [1, 733, 127, 93091, 61, 44713, 7747, 5678551, 47, 34451, 5969, 4375277, 2867, 2101511, 364109, 266891897, 43, 31519, 5461, 4002913, 2623, 1922659, 333121, 244177693, 2021, 1481393, 256667, 188136911, 123281, 90364973, 15656687, 11476351571], [751])

/-- The root of chunk 181. -/
noncomputable def c181 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (734, 735, 0, 34, 56844160598016, 45065910383747, [367, 127, 61, 47, 43], [1, 367, 127, 46609, 61, 22387, 7747, 2843149, 47, 17249, 5969, 2190623, 2867, 1052189, 364109, 133628003, 43, 15781, 5461, 2004187, 2623, 962641, 333121, 122255407, 2021, 741707, 256667, 94196789, 123281, 45244127, 15656687, 5746004129], [])

/-- The root of chunk 182. -/
noncomputable def c182 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6, 11, 2, 7, 6, 5, [5], [1, 5, 3, 15, 9, 45], [])

/-- The root of chunk 183. -/
noncomputable def c183 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (6, 7, 3, 6, 1, 1, [], [1, 3, 9, 27], [])

/-- The root of chunk 184. -/
noncomputable def cRoot : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  (4, 7, 3, 6, 1, 1, [], [1, 3, 9, 27], [5])

set_option maxHeartbeats 0 in
/-- Every chunk is evaluated by the kernel, with the roots of its sub-chunks as an oracle. -/
theorem evalAll :
    runF [] c0 = true ∧
    runF [] c1 = true ∧
    runF [] c2 = true ∧
    runF [] c3 = true ∧
    runF [] c4 = true ∧
    runF [] c5 = true ∧
    runF [c2, c3, c4, c5] c6 = true ∧
    runF [] c7 = true ∧
    runF [] c8 = true ∧
    runF [c7] c9 = true ∧
    runF [] c10 = true ∧
    runF [c6, c8, c9] c11 = true ∧
    runF [] c12 = true ∧
    runF [] c13 = true ∧
    runF [] c14 = true ∧
    runF [] c15 = true ∧
    runF [] c16 = true ∧
    runF [] c17 = true ∧
    runF [] c18 = true ∧
    runF [c16, c17] c19 = true ∧
    runF [] c20 = true ∧
    runF [] c21 = true ∧
    runF [] c22 = true ∧
    runF [c20, c21] c23 = true ∧
    runF [] c24 = true ∧
    runF [] c25 = true ∧
    runF [c24, c25] c26 = true ∧
    runF [] c27 = true ∧
    runF [c26, c27] c28 = true ∧
    runF [] c29 = true ∧
    runF [] c30 = true ∧
    runF [] c31 = true ∧
    runF [] c32 = true ∧
    runF [] c33 = true ∧
    runF [] c34 = true ∧
    runF [c32, c33] c35 = true ∧
    runF [] c36 = true ∧
    runF [c34, c35] c37 = true ∧
    runF [] c38 = true ∧
    runF [] c39 = true ∧
    runF [] c40 = true ∧
    runF [c38, c39] c41 = true ∧
    runF [] c42 = true ∧
    runF [c42] c43 = true ∧
    runF [] c44 = true ∧
    runF [c43, c44] c45 = true ∧
    runF [] c46 = true ∧
    runF [c28, c29, c30, c31, c36, c37] c47 = true ∧
    runF [c40, c41, c45, c46] c48 = true ∧
    runF [c18, c19] c49 = true ∧
    runF [c22, c23, c47, c48] c50 = true ∧
    runF [] c51 = true ∧
    runF [] c52 = true ∧
    runF [] c53 = true ∧
    runF [] c54 = true ∧
    runF [] c55 = true ∧
    runF [c53, c54] c56 = true ∧
    runF [] c57 = true ∧
    runF [c55, c56] c58 = true ∧
    runF [c12, c13, c14, c15, c49, c50] c59 = true ∧
    runF [c51, c52, c57, c58] c60 = true ∧
    runF [] c61 = true ∧
    runF [] c62 = true ∧
    runF [] c63 = true ∧
    runF [c61, c62] c64 = true ∧
    runF [c63, c64] c65 = true ∧
    runF [] c66 = true ∧
    runF [] c67 = true ∧
    runF [] c68 = true ∧
    runF [] c69 = true ∧
    runF [] c70 = true ∧
    runF [] c71 = true ∧
    runF [] c72 = true ∧
    runF [] c73 = true ∧
    runF [c73] c74 = true ∧
    runF [] c75 = true ∧
    runF [] c76 = true ∧
    runF [] c77 = true ∧
    runF [] c78 = true ∧
    runF [] c79 = true ∧
    runF [] c80 = true ∧
    runF [] c81 = true ∧
    runF [c80] c82 = true ∧
    runF [] c83 = true ∧
    runF [] c84 = true ∧
    runF [c81, c82, c83, c84] c85 = true ∧
    runF [] c86 = true ∧
    runF [] c87 = true ∧
    runF [] c88 = true ∧
    runF [] c89 = true ∧
    runF [c87, c88] c90 = true ∧
    runF [c76, c77, c78, c79, c85, c86] c91 = true ∧
    runF [c89, c90] c92 = true ∧
    runF [] c93 = true ∧
    runF [] c94 = true ∧
    runF [] c95 = true ∧
    runF [] c96 = true ∧
    runF [] c97 = true ∧
    runF [c93, c94, c95, c96] c98 = true ∧
    runF [c71, c72, c74, c75] c99 = true ∧
    runF [c91, c92, c97, c98] c100 = true ∧
    runF [] c101 = true ∧
    runF [] c102 = true ∧
    runF [c101, c102] c103 = true ∧
    runF [] c104 = true ∧
    runF [c103, c104] c105 = true ∧
    runF [] c106 = true ∧
    runF [] c107 = true ∧
    runF [] c108 = true ∧
    runF [] c109 = true ∧
    runF [] c110 = true ∧
    runF [c109, c110] c111 = true ∧
    runF [] c112 = true ∧
    runF [c111] c113 = true ∧
    runF [] c114 = true ∧
    runF [c105, c106, c107, c108, c112, c113] c115 = true ∧
    runF [] c116 = true ∧
    runF [] c117 = true ∧
    runF [] c118 = true ∧
    runF [] c119 = true ∧
    runF [c118, c119] c120 = true ∧
    runF [] c121 = true ∧
    runF [c99, c100, c114, c115, c116, c117, c120, c121] c122 = true ∧
    runF [] c123 = true ∧
    runF [c70, c66, c67, c68, c69, c122] c124 = true ∧
    runF [] c125 = true ∧
    runF [] c126 = true ∧
    runF [] c127 = true ∧
    runF [] c128 = true ∧
    runF [] c129 = true ∧
    runF [] c130 = true ∧
    runF [] c131 = true ∧
    runF [] c132 = true ∧
    runF [] c133 = true ∧
    runF [] c134 = true ∧
    runF [c134] c135 = true ∧
    runF [] c136 = true ∧
    runF [c132, c133, c135, c136] c137 = true ∧
    runF [] c138 = true ∧
    runF [] c139 = true ∧
    runF [c137, c138] c140 = true ∧
    runF [] c141 = true ∧
    runF [] c142 = true ∧
    runF [c141, c142] c143 = true ∧
    runF [] c144 = true ∧
    runF [] c145 = true ∧
    runF [] c146 = true ∧
    runF [c143, c144, c145, c146] c147 = true ∧
    runF [] c148 = true ∧
    runF [] c149 = true ∧
    runF [] c150 = true ∧
    runF [] c151 = true ∧
    runF [] c152 = true ∧
    runF [c149, c150] c153 = true ∧
    runF [c151, c152] c154 = true ∧
    runF [] c155 = true ∧
    runF [] c156 = true ∧
    runF [] c157 = true ∧
    runF [c147, c148, c153, c154] c158 = true ∧
    runF [c155, c156, c157] c159 = true ∧
    runF [] c160 = true ∧
    runF [c128, c129] c161 = true ∧
    runF [c130, c131, c139, c140, c158, c159, c160] c162 = true ∧
    runF [] c163 = true ∧
    runF [] c164 = true ∧
    runF [] c165 = true ∧
    runF [] c166 = true ∧
    runF [c125, c126, c127, c161, c162, c163, c164, c165, c166] c167 = true ∧
    runF [] c168 = true ∧
    runF [] c169 = true ∧
    runF [] c170 = true ∧
    runF [] c171 = true ∧
    runF [] c172 = true ∧
    runF [] c173 = true ∧
    runF [c172, c173] c174 = true ∧
    runF [] c175 = true ∧
    runF [c170, c171] c176 = true ∧
    runF [c174, c175] c177 = true ∧
    runF [c59, c60, c65, c123, c124, c167, c168] c178 = true ∧
    runF [c169, c176, c177] c179 = true ∧
    runF [] c180 = true ∧
    runF [] c181 = true ∧
    runF [c0, c1, c10, c11, c178, c179] c182 = true ∧
    runF [c180, c181] c183 = true ∧
    runF [c182, c183] cRoot = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem d0 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c0 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c0 evalAll.1

theorem d1 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c1 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c1 evalAll.2.1

theorem d2 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c2 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c2 evalAll.2.2.1

theorem d3 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c3 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c3 evalAll.2.2.2.1

theorem d4 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c4 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c4 evalAll.2.2.2.2.1

theorem d5 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c5 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c5 evalAll.2.2.2.2.2.1

theorem d6 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c6 :=
  dead_of_run C [c2, c3, c4, c5]
    (List.forall_mem_cons.mpr ⟨d2 C, List.forall_mem_cons.mpr ⟨d3 C, List.forall_mem_cons.mpr ⟨d4 C, List.forall_mem_cons.mpr ⟨d5 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c6 evalAll.2.2.2.2.2.2.1

theorem d7 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c7 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c7 evalAll.2.2.2.2.2.2.2.1

theorem d8 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c8 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c8 evalAll.2.2.2.2.2.2.2.2.1

theorem d9 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c9 :=
  dead_of_run C [c7]
    (List.forall_mem_cons.mpr ⟨d7 C, fun _ h => absurd h List.not_mem_nil⟩)
    c9 evalAll.2.2.2.2.2.2.2.2.2.1

theorem d10 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c10 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c10 evalAll.2.2.2.2.2.2.2.2.2.2.1

theorem d11 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c11 :=
  dead_of_run C [c6, c8, c9]
    (List.forall_mem_cons.mpr ⟨d6 C, List.forall_mem_cons.mpr ⟨d8 C, List.forall_mem_cons.mpr ⟨d9 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩)
    c11 evalAll.2.2.2.2.2.2.2.2.2.2.2.1

theorem d12 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c12 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c12 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d13 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c13 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c13 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d14 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c14 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c14 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d15 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c15 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c15 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d16 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c16 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c16 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d17 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c17 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c17 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d18 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c18 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c18 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d19 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c19 :=
  dead_of_run C [c16, c17]
    (List.forall_mem_cons.mpr ⟨d16 C, List.forall_mem_cons.mpr ⟨d17 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c19 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d20 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c20 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c20 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d21 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c21 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c21 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d22 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c22 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c22 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d23 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c23 :=
  dead_of_run C [c20, c21]
    (List.forall_mem_cons.mpr ⟨d20 C, List.forall_mem_cons.mpr ⟨d21 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c23 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d24 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c24 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c24 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d25 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c25 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c25 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d26 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c26 :=
  dead_of_run C [c24, c25]
    (List.forall_mem_cons.mpr ⟨d24 C, List.forall_mem_cons.mpr ⟨d25 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c26 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d27 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c27 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c27 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d28 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c28 :=
  dead_of_run C [c26, c27]
    (List.forall_mem_cons.mpr ⟨d26 C, List.forall_mem_cons.mpr ⟨d27 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c28 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d29 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c29 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c29 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d30 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c30 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c30 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d31 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c31 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c31 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d32 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c32 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c32 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d33 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c33 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c33 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d34 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c34 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c34 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d35 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c35 :=
  dead_of_run C [c32, c33]
    (List.forall_mem_cons.mpr ⟨d32 C, List.forall_mem_cons.mpr ⟨d33 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c35 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d36 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c36 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c36 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d37 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c37 :=
  dead_of_run C [c34, c35]
    (List.forall_mem_cons.mpr ⟨d34 C, List.forall_mem_cons.mpr ⟨d35 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c37 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d38 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c38 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c38 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d39 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c39 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c39 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d40 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c40 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c40 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d41 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c41 :=
  dead_of_run C [c38, c39]
    (List.forall_mem_cons.mpr ⟨d38 C, List.forall_mem_cons.mpr ⟨d39 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c41 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d42 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c42 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c42 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d43 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c43 :=
  dead_of_run C [c42]
    (List.forall_mem_cons.mpr ⟨d42 C, fun _ h => absurd h List.not_mem_nil⟩)
    c43 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d44 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c44 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c44 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d45 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c45 :=
  dead_of_run C [c43, c44]
    (List.forall_mem_cons.mpr ⟨d43 C, List.forall_mem_cons.mpr ⟨d44 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c45 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d46 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c46 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c46 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d47 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c47 :=
  dead_of_run C [c28, c29, c30, c31, c36, c37]
    (List.forall_mem_cons.mpr ⟨d28 C, List.forall_mem_cons.mpr ⟨d29 C, List.forall_mem_cons.mpr ⟨d30 C, List.forall_mem_cons.mpr ⟨d31 C, List.forall_mem_cons.mpr ⟨d36 C, List.forall_mem_cons.mpr ⟨d37 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c47 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d48 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c48 :=
  dead_of_run C [c40, c41, c45, c46]
    (List.forall_mem_cons.mpr ⟨d40 C, List.forall_mem_cons.mpr ⟨d41 C, List.forall_mem_cons.mpr ⟨d45 C, List.forall_mem_cons.mpr ⟨d46 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c48 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d49 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c49 :=
  dead_of_run C [c18, c19]
    (List.forall_mem_cons.mpr ⟨d18 C, List.forall_mem_cons.mpr ⟨d19 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c49 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d50 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c50 :=
  dead_of_run C [c22, c23, c47, c48]
    (List.forall_mem_cons.mpr ⟨d22 C, List.forall_mem_cons.mpr ⟨d23 C, List.forall_mem_cons.mpr ⟨d47 C, List.forall_mem_cons.mpr ⟨d48 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c50 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d51 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c51 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c51 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d52 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c52 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c52 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d53 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c53 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c53 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d54 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c54 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c54 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d55 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c55 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c55 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d56 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c56 :=
  dead_of_run C [c53, c54]
    (List.forall_mem_cons.mpr ⟨d53 C, List.forall_mem_cons.mpr ⟨d54 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c56 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d57 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c57 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c57 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d58 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c58 :=
  dead_of_run C [c55, c56]
    (List.forall_mem_cons.mpr ⟨d55 C, List.forall_mem_cons.mpr ⟨d56 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c58 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d59 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c59 :=
  dead_of_run C [c12, c13, c14, c15, c49, c50]
    (List.forall_mem_cons.mpr ⟨d12 C, List.forall_mem_cons.mpr ⟨d13 C, List.forall_mem_cons.mpr ⟨d14 C, List.forall_mem_cons.mpr ⟨d15 C, List.forall_mem_cons.mpr ⟨d49 C, List.forall_mem_cons.mpr ⟨d50 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c59 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d60 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c60 :=
  dead_of_run C [c51, c52, c57, c58]
    (List.forall_mem_cons.mpr ⟨d51 C, List.forall_mem_cons.mpr ⟨d52 C, List.forall_mem_cons.mpr ⟨d57 C, List.forall_mem_cons.mpr ⟨d58 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c60 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d61 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c61 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c61 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d62 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c62 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c62 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d63 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c63 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c63 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d64 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c64 :=
  dead_of_run C [c61, c62]
    (List.forall_mem_cons.mpr ⟨d61 C, List.forall_mem_cons.mpr ⟨d62 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c64 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d65 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c65 :=
  dead_of_run C [c63, c64]
    (List.forall_mem_cons.mpr ⟨d63 C, List.forall_mem_cons.mpr ⟨d64 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c65 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d66 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c66 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c66 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d67 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c67 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c67 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d68 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c68 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c68 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d69 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c69 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c69 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d70 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c70 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c70 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d71 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c71 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c71 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d72 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c72 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c72 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d73 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c73 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c73 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d74 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c74 :=
  dead_of_run C [c73]
    (List.forall_mem_cons.mpr ⟨d73 C, fun _ h => absurd h List.not_mem_nil⟩)
    c74 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d75 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c75 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c75 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d76 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c76 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c76 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d77 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c77 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c77 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d78 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c78 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c78 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d79 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c79 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c79 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d80 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c80 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c80 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d81 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c81 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c81 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d82 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c82 :=
  dead_of_run C [c80]
    (List.forall_mem_cons.mpr ⟨d80 C, fun _ h => absurd h List.not_mem_nil⟩)
    c82 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d83 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c83 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c83 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d84 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c84 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c84 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d85 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c85 :=
  dead_of_run C [c81, c82, c83, c84]
    (List.forall_mem_cons.mpr ⟨d81 C, List.forall_mem_cons.mpr ⟨d82 C, List.forall_mem_cons.mpr ⟨d83 C, List.forall_mem_cons.mpr ⟨d84 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c85 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d86 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c86 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c86 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d87 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c87 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c87 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d88 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c88 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c88 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d89 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c89 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c89 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d90 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c90 :=
  dead_of_run C [c87, c88]
    (List.forall_mem_cons.mpr ⟨d87 C, List.forall_mem_cons.mpr ⟨d88 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c90 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d91 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c91 :=
  dead_of_run C [c76, c77, c78, c79, c85, c86]
    (List.forall_mem_cons.mpr ⟨d76 C, List.forall_mem_cons.mpr ⟨d77 C, List.forall_mem_cons.mpr ⟨d78 C, List.forall_mem_cons.mpr ⟨d79 C, List.forall_mem_cons.mpr ⟨d85 C, List.forall_mem_cons.mpr ⟨d86 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c91 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d92 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c92 :=
  dead_of_run C [c89, c90]
    (List.forall_mem_cons.mpr ⟨d89 C, List.forall_mem_cons.mpr ⟨d90 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c92 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d93 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c93 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c93 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d94 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c94 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c94 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d95 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c95 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c95 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d96 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c96 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c96 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d97 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c97 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c97 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d98 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c98 :=
  dead_of_run C [c93, c94, c95, c96]
    (List.forall_mem_cons.mpr ⟨d93 C, List.forall_mem_cons.mpr ⟨d94 C, List.forall_mem_cons.mpr ⟨d95 C, List.forall_mem_cons.mpr ⟨d96 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c98 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d99 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c99 :=
  dead_of_run C [c71, c72, c74, c75]
    (List.forall_mem_cons.mpr ⟨d71 C, List.forall_mem_cons.mpr ⟨d72 C, List.forall_mem_cons.mpr ⟨d74 C, List.forall_mem_cons.mpr ⟨d75 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c99 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d100 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c100 :=
  dead_of_run C [c91, c92, c97, c98]
    (List.forall_mem_cons.mpr ⟨d91 C, List.forall_mem_cons.mpr ⟨d92 C, List.forall_mem_cons.mpr ⟨d97 C, List.forall_mem_cons.mpr ⟨d98 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c100 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d101 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c101 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c101 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d102 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c102 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c102 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d103 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c103 :=
  dead_of_run C [c101, c102]
    (List.forall_mem_cons.mpr ⟨d101 C, List.forall_mem_cons.mpr ⟨d102 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c103 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d104 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c104 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c104 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d105 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c105 :=
  dead_of_run C [c103, c104]
    (List.forall_mem_cons.mpr ⟨d103 C, List.forall_mem_cons.mpr ⟨d104 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c105 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d106 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c106 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c106 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d107 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c107 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c107 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d108 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c108 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c108 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d109 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c109 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c109 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d110 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c110 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c110 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d111 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c111 :=
  dead_of_run C [c109, c110]
    (List.forall_mem_cons.mpr ⟨d109 C, List.forall_mem_cons.mpr ⟨d110 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c111 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d112 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c112 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c112 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d113 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c113 :=
  dead_of_run C [c111]
    (List.forall_mem_cons.mpr ⟨d111 C, fun _ h => absurd h List.not_mem_nil⟩)
    c113 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d114 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c114 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c114 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d115 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c115 :=
  dead_of_run C [c105, c106, c107, c108, c112, c113]
    (List.forall_mem_cons.mpr ⟨d105 C, List.forall_mem_cons.mpr ⟨d106 C, List.forall_mem_cons.mpr ⟨d107 C, List.forall_mem_cons.mpr ⟨d108 C, List.forall_mem_cons.mpr ⟨d112 C, List.forall_mem_cons.mpr ⟨d113 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c115 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d116 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c116 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c116 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d117 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c117 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c117 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d118 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c118 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c118 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d119 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c119 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c119 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d120 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c120 :=
  dead_of_run C [c118, c119]
    (List.forall_mem_cons.mpr ⟨d118 C, List.forall_mem_cons.mpr ⟨d119 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c120 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d121 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c121 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c121 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d122 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c122 :=
  dead_of_run C [c99, c100, c114, c115, c116, c117, c120, c121]
    (List.forall_mem_cons.mpr ⟨d99 C, List.forall_mem_cons.mpr ⟨d100 C, List.forall_mem_cons.mpr ⟨d114 C, List.forall_mem_cons.mpr ⟨d115 C, List.forall_mem_cons.mpr ⟨d116 C, List.forall_mem_cons.mpr ⟨d117 C, List.forall_mem_cons.mpr ⟨d120 C, List.forall_mem_cons.mpr ⟨d121 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩)
    c122 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d123 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c123 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c123 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d124 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c124 :=
  dead_of_run C [c70, c66, c67, c68, c69, c122]
    (List.forall_mem_cons.mpr ⟨d70 C, List.forall_mem_cons.mpr ⟨d66 C, List.forall_mem_cons.mpr ⟨d67 C, List.forall_mem_cons.mpr ⟨d68 C, List.forall_mem_cons.mpr ⟨d69 C, List.forall_mem_cons.mpr ⟨d122 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c124 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d125 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c125 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c125 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d126 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c126 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c126 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d127 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c127 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c127 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d128 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c128 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c128 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d129 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c129 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c129 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d130 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c130 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c130 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d131 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c131 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c131 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d132 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c132 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c132 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d133 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c133 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c133 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d134 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c134 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c134 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d135 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c135 :=
  dead_of_run C [c134]
    (List.forall_mem_cons.mpr ⟨d134 C, fun _ h => absurd h List.not_mem_nil⟩)
    c135 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d136 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c136 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c136 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d137 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c137 :=
  dead_of_run C [c132, c133, c135, c136]
    (List.forall_mem_cons.mpr ⟨d132 C, List.forall_mem_cons.mpr ⟨d133 C, List.forall_mem_cons.mpr ⟨d135 C, List.forall_mem_cons.mpr ⟨d136 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c137 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d138 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c138 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c138 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d139 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c139 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c139 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d140 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c140 :=
  dead_of_run C [c137, c138]
    (List.forall_mem_cons.mpr ⟨d137 C, List.forall_mem_cons.mpr ⟨d138 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c140 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d141 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c141 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c141 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d142 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c142 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c142 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d143 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c143 :=
  dead_of_run C [c141, c142]
    (List.forall_mem_cons.mpr ⟨d141 C, List.forall_mem_cons.mpr ⟨d142 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c143 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d144 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c144 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c144 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d145 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c145 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c145 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d146 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c146 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c146 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d147 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c147 :=
  dead_of_run C [c143, c144, c145, c146]
    (List.forall_mem_cons.mpr ⟨d143 C, List.forall_mem_cons.mpr ⟨d144 C, List.forall_mem_cons.mpr ⟨d145 C, List.forall_mem_cons.mpr ⟨d146 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c147 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d148 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c148 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c148 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d149 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c149 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c149 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d150 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c150 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c150 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d151 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c151 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c151 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d152 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c152 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c152 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d153 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c153 :=
  dead_of_run C [c149, c150]
    (List.forall_mem_cons.mpr ⟨d149 C, List.forall_mem_cons.mpr ⟨d150 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c153 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d154 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c154 :=
  dead_of_run C [c151, c152]
    (List.forall_mem_cons.mpr ⟨d151 C, List.forall_mem_cons.mpr ⟨d152 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c154 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d155 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c155 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c155 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d156 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c156 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c156 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d157 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c157 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c157 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d158 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c158 :=
  dead_of_run C [c147, c148, c153, c154]
    (List.forall_mem_cons.mpr ⟨d147 C, List.forall_mem_cons.mpr ⟨d148 C, List.forall_mem_cons.mpr ⟨d153 C, List.forall_mem_cons.mpr ⟨d154 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩)
    c158 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d159 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c159 :=
  dead_of_run C [c155, c156, c157]
    (List.forall_mem_cons.mpr ⟨d155 C, List.forall_mem_cons.mpr ⟨d156 C, List.forall_mem_cons.mpr ⟨d157 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩)
    c159 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d160 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c160 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c160 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d161 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c161 :=
  dead_of_run C [c128, c129]
    (List.forall_mem_cons.mpr ⟨d128 C, List.forall_mem_cons.mpr ⟨d129 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c161 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d162 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c162 :=
  dead_of_run C [c130, c131, c139, c140, c158, c159, c160]
    (List.forall_mem_cons.mpr ⟨d130 C, List.forall_mem_cons.mpr ⟨d131 C, List.forall_mem_cons.mpr ⟨d139 C, List.forall_mem_cons.mpr ⟨d140 C, List.forall_mem_cons.mpr ⟨d158 C, List.forall_mem_cons.mpr ⟨d159 C, List.forall_mem_cons.mpr ⟨d160 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩)
    c162 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d163 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c163 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c163 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d164 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c164 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c164 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d165 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c165 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c165 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d166 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c166 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c166 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d167 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c167 :=
  dead_of_run C [c125, c126, c127, c161, c162, c163, c164, c165, c166]
    (List.forall_mem_cons.mpr ⟨d125 C, List.forall_mem_cons.mpr ⟨d126 C, List.forall_mem_cons.mpr ⟨d127 C, List.forall_mem_cons.mpr ⟨d161 C, List.forall_mem_cons.mpr ⟨d162 C, List.forall_mem_cons.mpr ⟨d163 C, List.forall_mem_cons.mpr ⟨d164 C, List.forall_mem_cons.mpr ⟨d165 C, List.forall_mem_cons.mpr ⟨d166 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    c167 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d168 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c168 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c168 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d169 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c169 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c169 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d170 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c170 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c170 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d171 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c171 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c171 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d172 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c172 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c172 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d173 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c173 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c173 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d174 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c174 :=
  dead_of_run C [c172, c173]
    (List.forall_mem_cons.mpr ⟨d172 C, List.forall_mem_cons.mpr ⟨d173 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c174 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d175 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c175 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c175 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d176 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c176 :=
  dead_of_run C [c170, c171]
    (List.forall_mem_cons.mpr ⟨d170 C, List.forall_mem_cons.mpr ⟨d171 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c176 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d177 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c177 :=
  dead_of_run C [c174, c175]
    (List.forall_mem_cons.mpr ⟨d174 C, List.forall_mem_cons.mpr ⟨d175 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c177 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d178 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c178 :=
  dead_of_run C [c59, c60, c65, c123, c124, c167, c168]
    (List.forall_mem_cons.mpr ⟨d59 C, List.forall_mem_cons.mpr ⟨d60 C, List.forall_mem_cons.mpr ⟨d65 C, List.forall_mem_cons.mpr ⟨d123 C, List.forall_mem_cons.mpr ⟨d124 C, List.forall_mem_cons.mpr ⟨d167 C, List.forall_mem_cons.mpr ⟨d168 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩)
    c178 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d179 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c179 :=
  dead_of_run C [c169, c176, c177]
    (List.forall_mem_cons.mpr ⟨d169 C, List.forall_mem_cons.mpr ⟨d176 C, List.forall_mem_cons.mpr ⟨d177 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩)
    c179 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d180 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c180 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c180 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d181 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c181 :=
  dead_of_run C []
    (fun _ h => absurd h List.not_mem_nil)
    c181 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d182 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c182 :=
  dead_of_run C [c0, c1, c10, c11, c178, c179]
    (List.forall_mem_cons.mpr ⟨d0 C, List.forall_mem_cons.mpr ⟨d1 C, List.forall_mem_cons.mpr ⟨d10 C, List.forall_mem_cons.mpr ⟨d11 C, List.forall_mem_cons.mpr ⟨d178 C, List.forall_mem_cons.mpr ⟨d179 C, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩)
    c182 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d183 {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d c183 :=
  dead_of_run C [c180, c181]
    (List.forall_mem_cons.mpr ⟨d180 C, List.forall_mem_cons.mpr ⟨d181 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    c183 evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem dRoot {d : ℕ} {P : Finset ℕ} (C : Ctx P d 81 128 19) : Dead P d cRoot :=
  dead_of_run C [c182, c183]
    (List.forall_mem_cons.mpr ⟨d182 C, List.forall_mem_cons.mpr ⟨d183 C, fun _ h => absurd h List.not_mem_nil⟩⟩)
    cRoot evalAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2


-- Section 8. From the step to the search.

/-- The exponents of 2 and of 3 on the two sides of the balance. -/
theorem vals {d u v : ℕ} {T : Finset ℕ} (hd : 1 ≤ d) (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ d + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ u * 3 ^ v * (∏ r ∈ T, r)) :
    ∑ r ∈ T, (r + 1).factorization 2 = u ∧
      (2 ^ d + 1).factorization 3 + ∑ r ∈ T, (r + 1).factorization 3 = v := by
  have num : (∏ r ∈ T, (r + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
  have den : (∏ r ∈ T, r) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hT r hr).1.ne_zero)
  have den2 : ¬ 2 ∣ ∏ r ∈ T, r := by
    intro h
    obtain ⟨q, mq, dv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
    have h1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hT q mq).1).mp dv
    have h2 := (hT q mq).2
    omega
  have den3 : ¬ 3 ∣ ∏ r ∈ T, r := by
    intro h
    obtain ⟨q, mq, dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    have h1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hT q mq).1).mp dv
    have h2 := (hT q mq).2
    omega
  have odd2 : ¬ 2 ∣ 2 ^ d + 1 := by
    have h2 : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    omega
  have val2 := congrArg (fun x : ℕ => x.factorization 2) E
  have val3 := congrArg (fun x : ℕ => x.factorization 3) E
  constructor
  · simpa [Nat.factorization_mul (by positivity : 2 ^ d + 1 ≠ 0) num,
      Nat.factorization_mul (by positivity : 2 ^ u * 3 ^ v ≠ 0) den,
      Nat.factorization_mul (by positivity : (2 : ℕ) ^ u ≠ 0) (by positivity : (3 : ℕ) ^ v ≠ 0),
      Finsupp.add_apply, Nat.factorization_prod_apply (fun q (_ : q ∈ T) => Nat.succ_ne_zero q),
      Nat.factorization_eq_zero_of_not_dvd odd2, Nat.factorization_eq_zero_of_not_dvd den2,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow] using val2
  · simpa [Nat.factorization_mul (by positivity : 2 ^ d + 1 ≠ 0) num,
      Nat.factorization_mul (by positivity : 2 ^ u * 3 ^ v ≠ 0) den,
      Nat.factorization_mul (by positivity : (2 : ℕ) ^ u ≠ 0) (by positivity : (3 : ℕ) ^ v ≠ 0),
      Finsupp.add_apply, Nat.factorization_prod_apply (fun q (_ : q ∈ T) => Nat.succ_ne_zero q),
      Nat.factorization_eq_zero_of_not_dvd den3,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow] using val3

/-- The balance of the step has no solution with `19 ≤ d`. -/
theorem step_false {d : ℕ} {T : Finset ℕ} (h19 : 19 ≤ d) (hodd : Odd d)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ))
    (E : (2 ^ d + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (d - 6) * 3 ^ 4 * (∏ r ∈ T, r)) : False := by
  have hP : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hT p hp).1, by have := (hT p hp).2.1; omega⟩
  have EP : (2 ^ d + 1) * 128 * ∏ p ∈ T, (p + 1) = 2 ^ (d + 1) * 81 * ∏ p ∈ T, p := by
    have pw : 2 ^ (d + 1) = 128 * 2 ^ (d - 6) := by
      rw [show d + 1 = 7 + (d - 6) by omega, pow_add]
      norm_num
    rw [pw]
    calc (2 ^ d + 1) * 128 * ∏ p ∈ T, (p + 1) = 128 * ((2 ^ d + 1) * ∏ p ∈ T, (p + 1)) := by ring
      _ = 128 * (2 ^ (d - 6) * 3 ^ 4 * ∏ p ∈ T, p) := by rw [E]
      _ = 128 * 2 ^ (d - 6) * 81 * ∏ p ∈ T, p := by ring
  have hK : ∀ c : ℕ, c.Prime → c ∣ 81 → c ∈ ({3} : Finset ℕ) := fun c hc hcd => by
    have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
    rw [h81] at hcd
    exact Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hcd))
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP hK EP
  obtain ⟨h2sum, h3sum⟩ := vals (by omega) (fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩) E
  have h3dvd : 3 ∣ 2 ^ d + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 hodd
    simpa using h
  have h3pos : 1 ≤ (2 ^ d + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (by positivity) h3dvd
  have C : Ctx T d 81 128 19 :=
    { hP := hP
      E := EP
      hK0 := by norm_num
      hK'0 := by norm_num
      s1 := fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (hn3 hc3) p hp hd
      s3 := fun c hc hc2 hc3 p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hc3) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc3 p hp => S6 c hc hc2 (hn3 hc3) p hp
      hY0 := by
        intro y hy hyT
        obtain ⟨-, h3, hnot⟩ := hT y hyT
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        omega
      hm := h19 }
  have hfil : T.filter (fun p => p ∉ ([] : List ℕ)) = T :=
    Finset.filter_true_of_mem fun p _ => List.not_mem_nil
  have hSt : St T d [] 4 3 6 := by
    refine ⟨fun x hx => absurd hx List.not_mem_nil, List.nodup_nil, fun p hp hp4 => ?_, ?_, ?_⟩
    · have h3 := (hT p hp).2.1
      have hpp := (hT p hp).1
      have e : p = 4 := by omega
      rw [e] at hpp
      exact absurd hpp (by norm_num)
    · rw [hfil]
      omega
    · rw [hfil]
      omega
  have hL : Link T [] [] [1, 3, 9, 27] 1 1 4 7 3 [5] := by
    refine ⟨rfl, rfl, rfl, fun x hx => absurd hx List.not_mem_nil, fcomp_init,
      fun p hp h1 h2 _ => ?_, fun v hv => ?_, by norm_num, by norm_num⟩
    · have hpp := (hT p hp).1
      interval_cases p
      · exact absurd hpp (by norm_num)
      · exact List.mem_cons_self
      · exact absurd hpp (by norm_num)
    · rw [List.mem_singleton] at hv
      omega
  exact dRoot C [] hL hSt

end S19E1052Fr


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro d m v c lo odd _ profile S prS _ _ _ eqS
  have hprof : m.Prime ∧ 19 ≤ m ∧ 7 ≤ v ∧ v ≤ 14 ∧ c * (m + 1) = 2 ^ (v - 7) * 135 * m ∧
      m ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at profile
    rcases profile with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  obtain ⟨hmp, hm19, hv7, hv14, hcert, hmnot⟩ := hprof
  have hmS : m ∉ S := fun h => by have := (prS m h).2.1; omega
  let R : Finset ℕ := insert m S
  have h5R : 5 ∉ R := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | hs
    · omega
    · have := (prS 5 hs).2.1; omega
  let T : Finset ℕ := insert 5 R
  have balR : (2 ^ d + 1) * (∏ r ∈ R, (r + 1)) = 2 ^ (d - 7) * 135 * (∏ r ∈ R, r) := by
    have hd : d - 7 = (d - v) + (v - 7) := by omega
    rw [Finset.prod_insert hmS, Finset.prod_insert hmS, hd, pow_add]
    calc
      (2 ^ d + 1) * ((m + 1) * ∏ r ∈ S, (r + 1))
          = (m + 1) * ((2 ^ d + 1) * ∏ r ∈ S, (r + 1)) := by ring
      _ = (m + 1) * (2 ^ (d - v) * c * ∏ r ∈ S, r) := by rw [eqS]
      _ = 2 ^ (d - v) * (c * (m + 1)) * ∏ r ∈ S, r := by ring
      _ = 2 ^ (d - v) * (2 ^ (v - 7) * 135 * m) * ∏ r ∈ S, r := by rw [hcert]
      _ = 2 ^ (d - v) * 2 ^ (v - 7) * 135 * (m * ∏ r ∈ S, r) := by ring
  have balT : (2 ^ d + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (d - 6) * 3 ^ 4 * (∏ r ∈ T, r) := by
    have sh : d - 6 = (d - 7) + 1 := by omega
    rw [Finset.prod_insert h5R, Finset.prod_insert h5R, sh, pow_succ]
    linear_combination 6 * balR
  have hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrR
    · decide
    · rcases Finset.mem_insert.mp hrR with rfl | hrS
      · exact ⟨hmp, by omega, hmnot⟩
      · obtain ⟨hrp, hmr, _, hrnot⟩ := prS r hrS
        refine ⟨hrp, by omega, fun hbad => hrnot ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbad ⊢
        omega
  exact False.elim (S19E1052Fr.step_false (by omega) odd hT balT)
