import OMAStatements.S_oeis_a164760

/-!
# Proof of A164760: Hardin's connected four-color rectangles with bounded same-color degree

We characterize `valid` colorings of `Fin n × Fin 3` (`2 ≤ n`) by a row-by-row finite-state
automaton with 66 reachable states (`r0, r1, r2, s0, s1, s2, s3, forbid`). We prove the exact
equivalence between `valid` and acceptance by this automaton via row-prefix connectivity
invariants, deduce the transfer-matrix recurrence `vecSeq (m + 1) = stepVec (vecSeq m)`,
verify the degree-10 Krylov relation `x^2 * (x - 1)^5 * (x - 2)^3` on `vecSeq`, and derive
the order-7 recurrence (`n ≥ 9`), rational generating function, and closed form.
-/

namespace OMA.A164760

open OMA.S_oeis_a164760 PowerSeries

abbrev Row := Fin 4 × Fin 4 × Fin 4

structure State where
  r0 : Fin 4
  r1 : Fin 4
  r2 : Fin 4
  s0 : Fin 4
  s1 : Fin 4
  s2 : Fin 4
  s3 : Fin 4
  forbid : Bool
  deriving DecidableEq

def State.getS (s : State) (c : Fin 4) : Fin 4 :=
  match c with
  | 0 => s.s0
  | 1 => s.s1
  | 2 => s.s2
  | 3 => s.s3

def Row.get (r : Row) (j : Fin 3) : Fin 4 :=
  match j with
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2

def updateColor (oldR newR : Row) (s : Fin 4) (c : Fin 4) : Option (Fin 4) :=
  let b0 := newR.1 == c
  let b1 := newR.2.1 == c
  let b2 := newR.2.2 == c
  if !b0 && !b1 && !b2 then
    match s with
    | 0 => some 0
    | 1 => some 3
    | 2 => none
    | 3 => some 3
  else
    match s with
    | 3 => none
    | 0 => some (if b0 && !b1 && b2 then 2 else 1)
    | 1 =>
      if b0 && !b1 && b2 then
        let c0 := oldR.1 == c
        let c2 := oldR.2.2 == c
        if c0 && c2 then some 1 else if c0 || c2 then some 2 else none
      else
        if (b0 && oldR.1 == c) || (b1 && oldR.2.1 == c) || (b2 && oldR.2.2 == c) then some 1 else none
    | 2 =>
      if b0 && b1 && b2 then some 1
      else if b0 && !b1 && b2 then some 2
      else none

def stepState (st : State) (r : Row) : Option State := do
  if st.forbid && r.2.1 == st.r1 then none
  let oldR : Row := (st.r0, st.r1, st.r2)
  let s0 ← updateColor oldR r st.s0 0
  let s1 ← updateColor oldR r st.s1 1
  let s2 ← updateColor oldR r st.s2 2
  let s3 ← updateColor oldR r st.s3 3
  if s2 == 3 || s3 == 3 then none
  let nf := (r.1 == r.2.1) && (r.2.1 == r.2.2) && (st.r1 == r.2.1)
  some ⟨r.1, r.2.1, r.2.2, s0, s1, s2, s3, nf⟩

def initState (b : Fin 4) : State :=
  ⟨0, b, 1, 1, 1, if b == 2 then 1 else 0, if b == 3 then 1 else 0, false⟩

def reachFun (i : Fin 66) : State := match i.1 with
  | 0 => ⟨0, 0, 0, 1, 3, 0, 0, false⟩
  | 1 => ⟨0, 0, 0, 1, 3, 0, 0, true⟩
  | 2 => ⟨0, 0, 1, 1, 1, 0, 0, false⟩
  | 3 => ⟨0, 0, 2, 1, 3, 1, 0, false⟩
  | 4 => ⟨0, 0, 3, 1, 3, 0, 1, false⟩
  | 5 => ⟨0, 1, 0, 2, 1, 0, 0, false⟩
  | 6 => ⟨0, 1, 1, 1, 1, 0, 0, false⟩
  | 7 => ⟨0, 1, 2, 1, 1, 1, 0, false⟩
  | 8 => ⟨0, 1, 3, 1, 1, 0, 1, false⟩
  | 9 => ⟨0, 2, 0, 1, 3, 1, 0, false⟩
  | 10 => ⟨0, 2, 0, 2, 3, 1, 0, false⟩
  | 11 => ⟨0, 2, 1, 1, 1, 1, 0, false⟩
  | 12 => ⟨0, 2, 2, 1, 3, 1, 0, false⟩
  | 13 => ⟨0, 2, 3, 1, 3, 1, 1, false⟩
  | 14 => ⟨0, 3, 0, 1, 3, 0, 1, false⟩
  | 15 => ⟨0, 3, 0, 2, 3, 0, 1, false⟩
  | 16 => ⟨0, 3, 1, 1, 1, 0, 1, false⟩
  | 17 => ⟨0, 3, 2, 1, 3, 1, 1, false⟩
  | 18 => ⟨0, 3, 3, 1, 3, 0, 1, false⟩
  | 19 => ⟨1, 0, 1, 1, 2, 0, 0, false⟩
  | 20 => ⟨1, 1, 1, 3, 1, 0, 0, false⟩
  | 21 => ⟨1, 1, 1, 3, 1, 0, 0, true⟩
  | 22 => ⟨1, 1, 2, 3, 1, 1, 0, false⟩
  | 23 => ⟨1, 1, 3, 3, 1, 0, 1, false⟩
  | 24 => ⟨1, 2, 1, 3, 1, 1, 0, false⟩
  | 25 => ⟨1, 2, 1, 3, 2, 1, 0, false⟩
  | 26 => ⟨1, 2, 2, 3, 1, 1, 0, false⟩
  | 27 => ⟨1, 2, 3, 3, 1, 1, 1, false⟩
  | 28 => ⟨1, 3, 1, 3, 1, 0, 1, false⟩
  | 29 => ⟨1, 3, 1, 3, 2, 0, 1, false⟩
  | 30 => ⟨1, 3, 2, 3, 1, 1, 1, false⟩
  | 31 => ⟨1, 3, 3, 3, 1, 0, 1, false⟩
  | 32 => ⟨2, 0, 0, 1, 3, 1, 0, false⟩
  | 33 => ⟨2, 0, 1, 1, 1, 1, 0, false⟩
  | 34 => ⟨2, 0, 2, 1, 3, 2, 0, false⟩
  | 35 => ⟨2, 0, 3, 1, 3, 1, 1, false⟩
  | 36 => ⟨2, 1, 1, 3, 1, 1, 0, false⟩
  | 37 => ⟨2, 1, 2, 3, 1, 2, 0, false⟩
  | 38 => ⟨2, 1, 3, 3, 1, 1, 1, false⟩
  | 39 => ⟨2, 2, 0, 1, 3, 1, 0, false⟩
  | 40 => ⟨2, 2, 1, 3, 1, 1, 0, false⟩
  | 41 => ⟨2, 2, 2, 3, 3, 1, 0, false⟩
  | 42 => ⟨2, 2, 2, 3, 3, 1, 0, true⟩
  | 43 => ⟨2, 2, 3, 3, 3, 1, 1, false⟩
  | 44 => ⟨2, 3, 0, 1, 3, 1, 1, false⟩
  | 45 => ⟨2, 3, 1, 3, 1, 1, 1, false⟩
  | 46 => ⟨2, 3, 2, 3, 3, 1, 1, false⟩
  | 47 => ⟨2, 3, 2, 3, 3, 2, 1, false⟩
  | 48 => ⟨2, 3, 3, 3, 3, 1, 1, false⟩
  | 49 => ⟨3, 0, 0, 1, 3, 0, 1, false⟩
  | 50 => ⟨3, 0, 1, 1, 1, 0, 1, false⟩
  | 51 => ⟨3, 0, 2, 1, 3, 1, 1, false⟩
  | 52 => ⟨3, 0, 3, 1, 3, 0, 2, false⟩
  | 53 => ⟨3, 1, 1, 3, 1, 0, 1, false⟩
  | 54 => ⟨3, 1, 2, 3, 1, 1, 1, false⟩
  | 55 => ⟨3, 1, 3, 3, 1, 0, 2, false⟩
  | 56 => ⟨3, 2, 0, 1, 3, 1, 1, false⟩
  | 57 => ⟨3, 2, 1, 3, 1, 1, 1, false⟩
  | 58 => ⟨3, 2, 2, 3, 3, 1, 1, false⟩
  | 59 => ⟨3, 2, 3, 3, 3, 1, 1, false⟩
  | 60 => ⟨3, 2, 3, 3, 3, 1, 2, false⟩
  | 61 => ⟨3, 3, 0, 1, 3, 0, 1, false⟩
  | 62 => ⟨3, 3, 1, 3, 1, 0, 1, false⟩
  | 63 => ⟨3, 3, 2, 3, 3, 1, 1, false⟩
  | 64 => ⟨3, 3, 3, 3, 3, 0, 1, false⟩
  | 65 => ⟨3, 3, 3, 3, 3, 0, 1, true⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, false⟩

def findReach (s : State) : ℕ → Option (Fin 66)
  | 0 => none
  | k + 1 =>
    if hk : k < 66 then
      if s == reachFun ⟨k, hk⟩ then some ⟨k, hk⟩ else findReach s k
    else findReach s k

def toIdx (s : State) : Option (Fin 66) := findReach s 66

lemma findReach_sound (s : State) : ∀ k i, findReach s k = some i → reachFun i = s
  | 0, _, h => by simp [findReach] at h
  | k + 1, i, h => by
    simp only [findReach] at h
    split_ifs at h with hk heq
    · simp only [Option.some.injEq] at h
      subst h
      exact (beq_iff_eq.mp heq).symm
    · exact findReach_sound s k i h
    · exact findReach_sound s k i h

lemma toIdx_sound {s : State} {i : Fin 66} (h : toIdx s = some i) : reachFun i = s :=
  findReach_sound s 66 i h



def outEdges (i : Fin 66) : List (Fin 66) := match i.1 with
  | 0 => [1, 3, 4, 9, 12, 13, 14, 17, 18, 32, 34, 35, 39, 41, 43, 44, 47, 48, 49, 51, 52, 56, 58, 60, 61, 63, 64]
  | 1 => [9, 12, 13, 14, 17, 18, 39, 41, 43, 44, 47, 48, 56, 58, 60, 61, 63, 64]
  | 2 => [1, 2, 3, 4, 6, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 25, 29, 32, 33, 34, 35, 36, 40, 41, 43, 45, 47, 48, 49, 50, 51, 52, 53, 57, 58, 60, 62, 63, 64]
  | 3 => [3, 12, 17, 34, 41, 47, 51, 58, 63]
  | 4 => [4, 13, 18, 35, 43, 48, 52, 60, 64]
  | 5 => [0, 5, 10, 15]
  | 6 => [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 25, 29, 36, 37, 38, 40, 41, 43, 45, 47, 48, 53, 54, 55, 57, 58, 60, 62, 63, 64]
  | 7 => [3, 7, 12, 17, 22, 37, 41, 47, 54, 58, 63]
  | 8 => [4, 8, 13, 18, 23, 38, 43, 48, 55, 60, 64]
  | 9 => [9, 12, 13, 39, 42, 43, 56, 58, 60]
  | 10 => [10]
  | 11 => [10, 11, 12, 13, 25, 40, 42, 43, 57, 58, 60]
  | 12 => [3, 10, 12, 13, 17, 42, 43, 47, 58, 60, 63]
  | 13 => [13, 43, 60]
  | 14 => [14, 17, 18, 44, 47, 48, 61, 63, 65]
  | 15 => [15]
  | 16 => [15, 16, 17, 18, 29, 45, 47, 48, 62, 63, 65]
  | 17 => [17, 47, 63]
  | 18 => [4, 13, 15, 17, 18, 43, 47, 48, 60, 63, 65]
  | 19 => [19, 20, 25, 29]
  | 20 => [21, 22, 23, 24, 26, 27, 28, 30, 31, 36, 37, 38, 40, 41, 43, 45, 47, 48, 53, 54, 55, 57, 58, 60, 62, 63, 64]
  | 21 => [24, 26, 27, 28, 30, 31, 40, 41, 43, 45, 47, 48, 57, 58, 60, 62, 63, 64]
  | 22 => [22, 26, 30, 37, 41, 47, 54, 58, 63]
  | 23 => [23, 27, 31, 38, 43, 48, 55, 60, 64]
  | 24 => [24, 26, 27, 40, 42, 43, 57, 58, 60]
  | 25 => [25]
  | 26 => [22, 25, 26, 27, 30, 42, 43, 47, 58, 60, 63]
  | 27 => [27, 43, 60]
  | 28 => [28, 30, 31, 45, 47, 48, 62, 63, 65]
  | 29 => [29]
  | 30 => [30, 47, 63]
  | 31 => [23, 27, 29, 30, 31, 43, 47, 48, 60, 63, 65]
  | 32 => [32, 34, 35, 39, 41, 43, 44, 47, 48]
  | 33 => [32, 33, 34, 35, 36, 40, 41, 43, 45, 47, 48]
  | 34 => [34, 41, 47]
  | 35 => [35, 43, 48]
  | 36 => [36, 37, 38, 40, 41, 43, 45, 47, 48]
  | 37 => [37, 41, 47]
  | 38 => [38, 43, 48]
  | 39 => [10, 32, 39, 42, 43, 44, 47, 48, 56, 58, 60]
  | 40 => [25, 36, 40, 42, 43, 45, 47, 48, 57, 58, 60]
  | 41 => [42, 43, 46, 48, 58, 60, 63]
  | 42 => [46, 48, 63]
  | 43 => [43, 48, 60]
  | 44 => [44, 47, 48]
  | 45 => [45, 47, 48]
  | 46 => [46, 48, 63]
  | 47 => [47]
  | 48 => [43, 47, 48]
  | 49 => [49, 51, 52, 56, 58, 60, 61, 63, 64]
  | 50 => [49, 50, 51, 52, 53, 57, 58, 60, 62, 63, 64]
  | 51 => [51, 58, 63]
  | 52 => [52, 60, 64]
  | 53 => [53, 54, 55, 57, 58, 60, 62, 63, 64]
  | 54 => [54, 58, 63]
  | 55 => [55, 60, 64]
  | 56 => [56, 58, 60]
  | 57 => [57, 58, 60]
  | 58 => [58, 60, 63]
  | 59 => [43, 58, 59]
  | 60 => [60]
  | 61 => [15, 44, 47, 48, 49, 56, 58, 60, 61, 63, 65]
  | 62 => [29, 45, 47, 48, 53, 57, 58, 60, 62, 63, 65]
  | 63 => [47, 58, 63]
  | 64 => [43, 47, 48, 58, 59, 63, 65]
  | 65 => [43, 58, 59]
  | _ => []

def inEdges (j : Fin 66) : List (Fin 66 × ℤ) := match j.1 with
  | 0 => [(5, 1), (6, 1)]
  | 1 => [(0, 1), (2, 1)]
  | 2 => [(2, 1), (6, 1)]
  | 3 => [(0, 1), (2, 1), (3, 1), (6, 1), (7, 1), (12, 1)]
  | 4 => [(0, 1), (2, 1), (4, 1), (6, 1), (8, 1), (18, 1)]
  | 5 => [(5, 1), (6, 1)]
  | 6 => [(2, 1), (6, 1)]
  | 7 => [(6, 1), (7, 1)]
  | 8 => [(6, 1), (8, 1)]
  | 9 => [(0, 1), (1, 1), (9, 1)]
  | 10 => [(2, 1), (5, 1), (6, 1), (10, 1), (11, 1), (12, 1), (39, 1)]
  | 11 => [(2, 1), (6, 1), (11, 1)]
  | 12 => [(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (9, 1), (11, 1), (12, 1)]
  | 13 => [(0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (8, 1), (9, 1), (11, 1), (12, 1), (13, 1), (18, 1)]
  | 14 => [(0, 1), (1, 1), (14, 1)]
  | 15 => [(2, 1), (5, 1), (6, 1), (15, 1), (16, 1), (18, 1), (61, 1)]
  | 16 => [(2, 1), (6, 1), (16, 1)]
  | 17 => [(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, 1)]
  | 18 => [(0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (8, 1), (14, 1), (16, 1), (18, 1)]
  | 19 => [(2, 1), (19, 1)]
  | 20 => [(2, 1), (19, 1)]
  | 21 => [(6, 1), (20, 1)]
  | 22 => [(6, 1), (7, 1), (20, 1), (22, 1), (26, 1)]
  | 23 => [(6, 1), (8, 1), (20, 1), (23, 1), (31, 1)]
  | 24 => [(20, 1), (21, 1), (24, 1)]
  | 25 => [(2, 1), (6, 1), (11, 1), (19, 1), (25, 1), (26, 1), (40, 1)]
  | 26 => [(20, 1), (21, 1), (22, 1), (24, 1), (26, 1)]
  | 27 => [(20, 1), (21, 1), (23, 1), (24, 1), (26, 1), (27, 1), (31, 1)]
  | 28 => [(20, 1), (21, 1), (28, 1)]
  | 29 => [(2, 1), (6, 1), (16, 1), (19, 1), (29, 1), (31, 1), (62, 1)]
  | 30 => [(20, 1), (21, 1), (22, 1), (26, 1), (28, 1), (30, 1), (31, 1)]
  | 31 => [(20, 1), (21, 1), (23, 1), (28, 1), (31, 1)]
  | 32 => [(0, 1), (2, 1), (32, 1), (33, 1), (39, 1)]
  | 33 => [(2, 1), (33, 1)]
  | 34 => [(0, 1), (2, 1), (3, 1), (32, 1), (33, 1), (34, 1)]
  | 35 => [(0, 1), (2, 1), (4, 1), (32, 1), (33, 1), (35, 1)]
  | 36 => [(2, 1), (6, 1), (20, 1), (33, 1), (36, 1), (40, 1)]
  | 37 => [(6, 1), (7, 1), (20, 1), (22, 1), (36, 1), (37, 1)]
  | 38 => [(6, 1), (8, 1), (20, 1), (23, 1), (36, 1), (38, 1)]
  | 39 => [(0, 1), (1, 1), (9, 1), (32, 1), (39, 1)]
  | 40 => [(2, 1), (6, 1), (11, 1), (20, 1), (21, 1), (24, 1), (33, 1), (36, 1), (40, 1)]
  | 41 => [(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (20, 1), (21, 1), (22, 1), (32, 1), (33, 1), (34, 1), (36, 1), (37, 1)]
  | 42 => [(9, 1), (11, 1), (12, 1), (24, 1), (26, 1), (39, 1), (40, 1), (41, 1)]
  | 43 => [(0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (8, 1), (9, 1), (11, 1), (12, 1), (13, 1), (18, 1), (20, 1), (21, 1), (23, 1), (24, 1), (26, 1), (27, 1), (31, 1), (32, 1), (33, 1), (35, 1), (36, 1), (38, 1), (39, 1), (40, 1), (41, 1), (43, 1), (48, 1), (59, 1), (64, 1), (65, 1)]
  | 44 => [(0, 1), (1, 1), (14, 1), (32, 1), (39, 1), (44, 1), (61, 1)]
  | 45 => [(2, 1), (6, 1), (16, 1), (20, 1), (21, 1), (28, 1), (33, 1), (36, 1), (40, 1), (45, 1), (62, 1)]
  | 46 => [(41, 1), (42, 1), (46, 1)]
  | 47 => [(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, 1), (20, 1), (21, 1), (22, 1), (26, 1), (28, 1), (30, 1), (31, 1), (32, 1), (33, 1), (34, 1), (36, 1), (37, 1), (39, 1), (40, 1), (44, 1), (45, 1), (47, 1), (48, 1), (61, 1), (62, 1), (63, 1), (64, 1)]
  | 48 => [(0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (8, 1), (14, 1), (16, 1), (18, 1), (20, 1), (21, 1), (23, 1), (28, 1), (31, 1), (32, 1), (33, 1), (35, 1), (36, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (43, 1), (44, 1), (45, 1), (46, 1), (48, 1), (61, 1), (62, 1), (64, 1)]
  | 49 => [(0, 1), (2, 1), (49, 1), (50, 1), (61, 1)]
  | 50 => [(2, 1), (50, 1)]
  | 51 => [(0, 1), (2, 1), (3, 1), (49, 1), (50, 1), (51, 1)]
  | 52 => [(0, 1), (2, 1), (4, 1), (49, 1), (50, 1), (52, 1)]
  | 53 => [(2, 1), (6, 1), (20, 1), (50, 1), (53, 1), (62, 1)]
  | 54 => [(6, 1), (7, 1), (20, 1), (22, 1), (53, 1), (54, 1)]
  | 55 => [(6, 1), (8, 1), (20, 1), (23, 1), (53, 1), (55, 1)]
  | 56 => [(0, 1), (1, 1), (9, 1), (39, 1), (49, 1), (56, 1), (61, 1)]
  | 57 => [(2, 1), (6, 1), (11, 1), (20, 1), (21, 1), (24, 1), (40, 1), (50, 1), (53, 1), (57, 1), (62, 1)]
  | 58 => [(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (9, 1), (11, 1), (12, 1), (20, 1), (21, 1), (22, 1), (24, 1), (26, 1), (39, 1), (40, 1), (41, 1), (49, 1), (50, 1), (51, 1), (53, 1), (54, 1), (56, 1), (57, 1), (58, 1), (59, 1), (61, 1), (62, 1), (63, 1), (64, 1), (65, 1)]
  | 59 => [(59, 1), (64, 1), (65, 1)]
  | 60 => [(0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (8, 1), (9, 1), (11, 1), (12, 1), (13, 1), (18, 1), (20, 1), (21, 1), (23, 1), (24, 1), (26, 1), (27, 1), (31, 1), (39, 1), (40, 1), (41, 1), (43, 1), (49, 1), (50, 1), (52, 1), (53, 1), (55, 1), (56, 1), (57, 1), (58, 1), (60, 1), (61, 1), (62, 1)]
  | 61 => [(0, 1), (1, 1), (14, 1), (49, 1), (61, 1)]
  | 62 => [(2, 1), (6, 1), (16, 1), (20, 1), (21, 1), (28, 1), (50, 1), (53, 1), (62, 1)]
  | 63 => [(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, 1), (20, 1), (21, 1), (22, 1), (26, 1), (28, 1), (30, 1), (31, 1), (41, 1), (42, 1), (46, 1), (49, 1), (50, 1), (51, 1), (53, 1), (54, 1), (58, 1), (61, 1), (62, 1), (63, 1), (64, 1)]
  | 64 => [(0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (8, 1), (20, 1), (21, 1), (23, 1), (49, 1), (50, 1), (52, 1), (53, 1), (55, 1)]
  | 65 => [(14, 1), (16, 1), (18, 1), (28, 1), (31, 1), (61, 1), (62, 1), (64, 1)]
  | _ => []

def outWeight (i : Fin 66) : ℤ := match i.1 with
  | 0 => 3
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | 4 => 3
  | 5 => 0
  | 6 => 3
  | 7 => 0
  | 8 => 3
  | 9 => 1
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 0
  | 16 => 1
  | 17 => 0
  | 18 => 2
  | 19 => 0
  | 20 => 3
  | 21 => 2
  | 22 => 0
  | 23 => 3
  | 24 => 1
  | 25 => 0
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 0
  | 30 => 0
  | 31 => 2
  | 32 => 3
  | 33 => 3
  | 34 => 0
  | 35 => 3
  | 36 => 3
  | 37 => 0
  | 38 => 3
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 42 => 1
  | 43 => 2
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 0
  | 48 => 2
  | 49 => 0
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 0
  | 54 => 0
  | 55 => 0
  | 56 => 0
  | 57 => 0
  | 58 => 0
  | 59 => 1
  | 60 => 0
  | 61 => 1
  | 62 => 1
  | 63 => 0
  | 64 => 2
  | 65 => 1
  | _ => 0

def allRows : List Row :=
  (List.finRange 4).flatMap fun a =>
  (List.finRange 4).flatMap fun b =>
  (List.finRange 4).map fun c => (a, b, c)

def checkRow (i : Fin 66) : Bool :=
  (allRows.all fun r =>
    match stepState (reachFun i) r with
    | none => true
    | some s' => (toIdx s').isSome) &&
  ((allRows.filterMap fun r => (stepState (reachFun i) r).bind toIdx) == outEdges i)

lemma checkRow_ok : (List.finRange 66).all checkRow = true := by decide

lemma init_ok : ∀ b : Fin 4, (toIdx (initState b)).isSome = true := by decide

lemma outWeight_ok : ∀ i : Fin 66,
    outWeight i = (((List.finRange 4).filter (fun b =>
      (stepState (reachFun i) (2, b, 3)).isSome)).length : ℤ) := by decide

def inWeight (i j : Fin 66) : ℤ :=
  match (inEdges j).find? (fun p => p.1 == i) with
  | none => 0
  | some p => p.2

lemma inEdges_nodup : (List.finRange 66).all (fun j => ((inEdges j).map Prod.fst).Nodup) = true := by decide

lemma inWeight_eq : (List.finRange 66).all (fun j =>
    (List.finRange 66).all (fun i => inWeight i j == ((outEdges i).count j : ℤ))) = true := by decide

def stepVec (v : Fin 66 → ℤ) (j : Fin 66) : ℤ :=
  (inEdges j).foldl (fun acc p => acc + p.2 * v p.1) 0

def dotW (v : Fin 66 → ℤ) : ℤ :=
  ∑ i : Fin 66, v i * outWeight i

def litV0 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 1
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 1
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 0
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 0
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 0
  | 54 => 0
  | 55 => 0
  | 56 => 0
  | 57 => 0
  | 58 => 0
  | 59 => 0
  | 60 => 0
  | 61 => 0
  | 62 => 0
  | 63 => 0
  | 64 => 0
  | 65 => 0
  | _ => 0

def litV1 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 1
  | 6 => 2
  | 7 => 1
  | 8 => 1
  | 9 => 0
  | 10 => 3
  | 11 => 3
  | 12 => 3
  | 13 => 3
  | 14 => 0
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 0
  | 25 => 3
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 3
  | 30 => 0
  | 31 => 0
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 2
  | 37 => 1
  | 38 => 1
  | 39 => 0
  | 40 => 3
  | 41 => 2
  | 42 => 1
  | 43 => 3
  | 44 => 0
  | 45 => 3
  | 46 => 0
  | 47 => 3
  | 48 => 3
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 2
  | 54 => 1
  | 55 => 1
  | 56 => 0
  | 57 => 3
  | 58 => 3
  | 59 => 0
  | 60 => 3
  | 61 => 0
  | 62 => 3
  | 63 => 3
  | 64 => 2
  | 65 => 1
  | _ => 0

def litV2 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 3
  | 1 => 3
  | 2 => 4
  | 3 => 11
  | 4 => 11
  | 5 => 3
  | 6 => 4
  | 7 => 3
  | 8 => 3
  | 9 => 2
  | 10 => 14
  | 11 => 7
  | 12 => 15
  | 13 => 21
  | 14 => 2
  | 15 => 14
  | 16 => 7
  | 17 => 21
  | 18 => 15
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 5
  | 23 => 5
  | 24 => 2
  | 25 => 14
  | 26 => 3
  | 27 => 3
  | 28 => 2
  | 29 => 14
  | 30 => 3
  | 31 => 3
  | 32 => 5
  | 33 => 3
  | 34 => 8
  | 35 => 8
  | 36 => 11
  | 37 => 8
  | 38 => 8
  | 39 => 3
  | 40 => 15
  | 41 => 18
  | 42 => 11
  | 43 => 44
  | 44 => 3
  | 45 => 21
  | 46 => 3
  | 47 => 50
  | 48 => 44
  | 49 => 5
  | 50 => 3
  | 51 => 8
  | 52 => 8
  | 53 => 11
  | 54 => 8
  | 55 => 8
  | 56 => 3
  | 57 => 21
  | 58 => 44
  | 59 => 3
  | 60 => 50
  | 61 => 3
  | 62 => 15
  | 63 => 44
  | 64 => 18
  | 65 => 11
  | _ => 0

def litV3 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 7
  | 1 => 7
  | 2 => 8
  | 3 => 40
  | 4 => 40
  | 5 => 7
  | 6 => 8
  | 7 => 7
  | 8 => 7
  | 9 => 8
  | 10 => 50
  | 11 => 15
  | 12 => 52
  | 13 => 88
  | 14 => 8
  | 15 => 50
  | 16 => 15
  | 17 => 88
  | 18 => 52
  | 19 => 7
  | 20 => 7
  | 21 => 7
  | 22 => 18
  | 23 => 18
  | 24 => 8
  | 25 => 50
  | 26 => 16
  | 27 => 22
  | 28 => 8
  | 29 => 50
  | 30 => 22
  | 31 => 16
  | 32 => 18
  | 33 => 7
  | 34 => 34
  | 35 => 34
  | 36 => 40
  | 37 => 34
  | 38 => 34
  | 39 => 16
  | 40 => 52
  | 41 => 74
  | 42 => 65
  | 43 => 301
  | 44 => 22
  | 45 => 88
  | 46 => 32
  | 47 => 361
  | 48 => 301
  | 49 => 18
  | 50 => 7
  | 51 => 34
  | 52 => 34
  | 53 => 40
  | 54 => 34
  | 55 => 34
  | 56 => 22
  | 57 => 88
  | 58 => 301
  | 59 => 32
  | 60 => 361
  | 61 => 16
  | 62 => 52
  | 63 => 301
  | 64 => 74
  | 65 => 65
  | _ => 0

def litV4 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 15
  | 1 => 15
  | 2 => 16
  | 3 => 122
  | 4 => 122
  | 5 => 15
  | 6 => 16
  | 7 => 15
  | 8 => 15
  | 9 => 22
  | 10 => 156
  | 11 => 31
  | 12 => 152
  | 13 => 292
  | 14 => 22
  | 15 => 156
  | 16 => 31
  | 17 => 292
  | 18 => 152
  | 19 => 15
  | 20 => 15
  | 21 => 15
  | 22 => 56
  | 23 => 56
  | 24 => 22
  | 25 => 156
  | 26 => 56
  | 27 => 94
  | 28 => 22
  | 29 => 156
  | 30 => 94
  | 31 => 56
  | 32 => 56
  | 33 => 15
  | 34 => 114
  | 35 => 114
  | 36 => 122
  | 37 => 114
  | 38 => 114
  | 39 => 56
  | 40 => 152
  | 41 => 242
  | 42 => 241
  | 43 => 1434
  | 44 => 94
  | 45 => 292
  | 46 => 171
  | 47 => 1802
  | 48 => 1434
  | 49 => 56
  | 50 => 15
  | 51 => 114
  | 52 => 114
  | 53 => 122
  | 54 => 114
  | 55 => 114
  | 56 => 94
  | 57 => 292
  | 58 => 1434
  | 59 => 171
  | 60 => 1802
  | 61 => 56
  | 62 => 152
  | 63 => 1434
  | 64 => 242
  | 65 => 241
  | _ => 0

def litV5 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 31
  | 1 => 31
  | 2 => 32
  | 3 => 336
  | 4 => 336
  | 5 => 31
  | 6 => 32
  | 7 => 31
  | 8 => 31
  | 9 => 52
  | 10 => 442
  | 11 => 63
  | 12 => 404
  | 13 => 848
  | 14 => 52
  | 15 => 442
  | 16 => 63
  | 17 => 848
  | 18 => 404
  | 19 => 31
  | 20 => 31
  | 21 => 31
  | 22 => 158
  | 23 => 158
  | 24 => 52
  | 25 => 442
  | 26 => 164
  | 27 => 314
  | 28 => 52
  | 29 => 442
  | 30 => 314
  | 31 => 164
  | 32 => 158
  | 33 => 31
  | 34 => 338
  | 35 => 338
  | 36 => 336
  | 37 => 338
  | 38 => 338
  | 39 => 164
  | 40 => 404
  | 41 => 706
  | 42 => 733
  | 43 => 5555
  | 44 => 314
  | 45 => 848
  | 46 => 654
  | 47 => 7297
  | 48 => 5555
  | 49 => 158
  | 50 => 31
  | 51 => 338
  | 52 => 338
  | 53 => 336
  | 54 => 338
  | 55 => 338
  | 56 => 314
  | 57 => 848
  | 58 => 5555
  | 59 => 654
  | 60 => 7297
  | 61 => 164
  | 62 => 404
  | 63 => 5555
  | 64 => 706
  | 65 => 733
  | _ => 0

def litV6 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 63
  | 1 => 63
  | 2 => 64
  | 3 => 866
  | 4 => 866
  | 5 => 63
  | 6 => 64
  | 7 => 63
  | 8 => 63
  | 9 => 114
  | 10 => 1168
  | 11 => 127
  | 12 => 1012
  | 13 => 2264
  | 14 => 114
  | 15 => 1168
  | 16 => 127
  | 17 => 2264
  | 18 => 1012
  | 19 => 63
  | 20 => 63
  | 21 => 63
  | 22 => 416
  | 23 => 416
  | 24 => 114
  | 25 => 1168
  | 26 => 436
  | 27 => 914
  | 28 => 114
  | 29 => 1168
  | 30 => 914
  | 31 => 436
  | 32 => 416
  | 33 => 63
  | 34 => 926
  | 35 => 926
  | 36 => 866
  | 37 => 926
  | 38 => 926
  | 39 => 436
  | 40 => 1012
  | 41 => 1914
  | 42 => 2009
  | 43 => 18856
  | 44 => 914
  | 45 => 2264
  | 46 => 2093
  | 47 => 25790
  | 48 => 18856
  | 49 => 416
  | 50 => 63
  | 51 => 926
  | 52 => 926
  | 53 => 866
  | 54 => 926
  | 55 => 926
  | 56 => 914
  | 57 => 2264
  | 58 => 18856
  | 59 => 2093
  | 60 => 25790
  | 61 => 436
  | 62 => 1012
  | 63 => 18856
  | 64 => 1914
  | 65 => 2009
  | _ => 0

def litV7 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 127
  | 1 => 127
  | 2 => 128
  | 3 => 2132
  | 4 => 2132
  | 5 => 127
  | 6 => 128
  | 7 => 127
  | 8 => 127
  | 9 => 240
  | 10 => 2934
  | 11 => 255
  | 12 => 2436
  | 13 => 5712
  | 14 => 240
  | 15 => 2934
  | 16 => 255
  | 17 => 5712
  | 18 => 2436
  | 19 => 127
  | 20 => 127
  | 21 => 127
  | 22 => 1042
  | 23 => 1042
  | 24 => 240
  | 25 => 2934
  | 26 => 1092
  | 27 => 2442
  | 28 => 240
  | 29 => 2934
  | 30 => 2442
  | 31 => 1092
  | 32 => 1042
  | 33 => 127
  | 34 => 2398
  | 35 => 2398
  | 36 => 2132
  | 37 => 2398
  | 38 => 2398
  | 39 => 1092
  | 40 => 2436
  | 41 => 4922
  | 42 => 5165
  | 43 => 58441
  | 44 => 2442
  | 45 => 5712
  | 46 => 6016
  | 47 => 82841
  | 48 => 58441
  | 49 => 1042
  | 50 => 127
  | 51 => 2398
  | 52 => 2398
  | 53 => 2132
  | 54 => 2398
  | 55 => 2398
  | 56 => 2442
  | 57 => 5712
  | 58 => 58441
  | 59 => 6016
  | 60 => 82841
  | 61 => 1092
  | 62 => 2436
  | 63 => 58441
  | 64 => 4922
  | 65 => 5165
  | _ => 0

def litV8 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 255
  | 1 => 255
  | 2 => 256
  | 3 => 5078
  | 4 => 5078
  | 5 => 255
  | 6 => 256
  | 7 => 255
  | 8 => 255
  | 9 => 494
  | 10 => 7100
  | 11 => 511
  | 12 => 5700
  | 13 => 13848
  | 14 => 494
  | 15 => 7100
  | 16 => 511
  | 17 => 13848
  | 18 => 5700
  | 19 => 255
  | 20 => 255
  | 21 => 255
  | 22 => 2516
  | 23 => 2516
  | 24 => 494
  | 25 => 7100
  | 26 => 2628
  | 27 => 6162
  | 28 => 494
  | 29 => 7100
  | 30 => 6162
  | 31 => 2628
  | 32 => 2516
  | 33 => 255
  | 34 => 5954
  | 35 => 5954
  | 36 => 5078
  | 37 => 5954
  | 38 => 5954
  | 39 => 2628
  | 40 => 5700
  | 41 => 12162
  | 42 => 12713
  | 43 => 169542
  | 44 => 6162
  | 45 => 13848
  | 46 => 16103
  | 47 => 247962
  | 48 => 169542
  | 49 => 2516
  | 50 => 255
  | 51 => 5954
  | 52 => 5954
  | 53 => 5078
  | 54 => 5954
  | 55 => 5954
  | 56 => 6162
  | 57 => 13848
  | 58 => 169542
  | 59 => 16103
  | 60 => 247962
  | 61 => 2628
  | 62 => 5700
  | 63 => 169542
  | 64 => 12162
  | 65 => 12713
  | _ => 0

def litV9 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 511
  | 1 => 511
  | 2 => 512
  | 3 => 11800
  | 4 => 11800
  | 5 => 511
  | 6 => 512
  | 7 => 511
  | 8 => 511
  | 9 => 1004
  | 10 => 16706
  | 11 => 1023
  | 12 => 13060
  | 13 => 32608
  | 14 => 1004
  | 15 => 16706
  | 16 => 1023
  | 17 => 32608
  | 18 => 13060
  | 19 => 511
  | 20 => 511
  | 21 => 511
  | 22 => 5910
  | 23 => 5910
  | 24 => 1004
  | 25 => 16706
  | 26 => 6148
  | 27 => 14938
  | 28 => 1004
  | 29 => 16706
  | 30 => 14938
  | 31 => 6148
  | 32 => 5910
  | 33 => 511
  | 34 => 14314
  | 35 => 14314
  | 36 => 11800
  | 37 => 14314
  | 38 => 14314
  | 39 => 6148
  | 40 => 13060
  | 41 => 29138
  | 42 => 30317
  | 43 => 467855
  | 44 => 14938
  | 45 => 32608
  | 46 => 40978
  | 47 => 703177
  | 48 => 467855
  | 49 => 5910
  | 50 => 511
  | 51 => 14314
  | 52 => 14314
  | 53 => 11800
  | 54 => 14314
  | 55 => 14314
  | 56 => 14938
  | 57 => 32608
  | 58 => 467855
  | 59 => 40978
  | 60 => 703177
  | 61 => 6148
  | 62 => 13060
  | 63 => 467855
  | 64 => 29138
  | 65 => 30317
  | _ => 0

def litV10 (i : Fin 66) : ℤ := match i.1 with
  | 0 => 1023
  | 1 => 1023
  | 2 => 1024
  | 3 => 26906
  | 4 => 26906
  | 5 => 1023
  | 6 => 1024
  | 7 => 1023
  | 8 => 1023
  | 9 => 2026
  | 10 => 38472
  | 11 => 2047
  | 12 => 29444
  | 13 => 75112
  | 14 => 2026
  | 15 => 38472
  | 16 => 2047
  | 17 => 75112
  | 18 => 29444
  | 19 => 1023
  | 20 => 1023
  | 21 => 1023
  | 22 => 13592
  | 23 => 13592
  | 24 => 2026
  | 25 => 38472
  | 26 => 14084
  | 27 => 35170
  | 28 => 2026
  | 29 => 38472
  | 30 => 35170
  | 31 => 14084
  | 32 => 13592
  | 33 => 1023
  | 34 => 33558
  | 35 => 33558
  | 36 => 26906
  | 37 => 33558
  | 38 => 33558
  | 39 => 14084
  | 40 => 29444
  | 41 => 68138
  | 42 => 70585
  | 43 => 1241620
  | 44 => 35170
  | 45 => 75112
  | 46 => 100433
  | 47 => 1911118
  | 48 => 1241620
  | 49 => 13592
  | 50 => 1023
  | 51 => 33558
  | 52 => 33558
  | 53 => 26906
  | 54 => 33558
  | 55 => 33558
  | 56 => 35170
  | 57 => 75112
  | 58 => 1241620
  | 59 => 100433
  | 60 => 1911118
  | 61 => 14084
  | 62 => 29444
  | 63 => 1241620
  | 64 => 68138
  | 65 => 70585
  | _ => 0

lemma hV0 : ∀ i : Fin 66, litV0 i = (if i == 2 || i == 6 || i == 11 || i == 16 then 1 else 0) := by decide
lemma hV1 : ∀ j : Fin 66, stepVec litV0 j = litV1 j := by decide
lemma hV2 : ∀ j : Fin 66, stepVec litV1 j = litV2 j := by decide
lemma hV3 : ∀ j : Fin 66, stepVec litV2 j = litV3 j := by decide
lemma hV4 : ∀ j : Fin 66, stepVec litV3 j = litV4 j := by decide
lemma hV5 : ∀ j : Fin 66, stepVec litV4 j = litV5 j := by decide
lemma hV6 : ∀ j : Fin 66, stepVec litV5 j = litV6 j := by decide
lemma hV7 : ∀ j : Fin 66, stepVec litV6 j = litV7 j := by decide
lemma hV8 : ∀ j : Fin 66, stepVec litV7 j = litV8 j := by decide
lemma hV9 : ∀ j : Fin 66, stepVec litV8 j = litV9 j := by decide
lemma hV10 : ∀ j : Fin 66, stepVec litV9 j = litV10 j := by decide

lemma krylov_dep : ∀ i : Fin 66,
    litV10 i =
      11 * litV9 i - 52 * litV8 i + 138 * litV7 i - 225 * litV6 i +
      231 * litV5 i - 146 * litV4 i + 52 * litV3 i - 8 * litV2 i := by
  decide

lemma hInit_vals :
    dotW litV0 = 8 ∧ dotW litV1 = 104 ∧ dotW litV2 = 670 ∧ dotW litV3 = 3096 ∧
    dotW litV4 = 11786 ∧ dotW litV5 = 39564 ∧ dotW litV6 = 121678 := by
  decide

def recComb (v0 v1 v2 v3 v4 v5 v6 v7 : Fin 66 → ℤ) : ℤ :=
  dotW v7 - 10 * dotW v6 + 42 * dotW v5 - 96 * dotW v4 +
  129 * dotW v3 - 102 * dotW v2 + 44 * dotW v1 - 8 * dotW v0

lemma hW7 : dotW litV7 = 350992 := by decide
lemma hW8 : dotW litV8 = 964338 := by decide
lemma hW9 : dotW litV9 = 2550356 := by decide

lemma hRec_base :
    recComb litV0 litV1 litV2 litV3 litV4 litV5 litV6 litV7 = 0 ∧
    recComb litV1 litV2 litV3 litV4 litV5 litV6 litV7 litV8 = 0 ∧
    recComb litV2 litV3 litV4 litV5 litV6 litV7 litV8 litV9 = 0 := by
  norm_num [recComb, hInit_vals, hW7, hW8, hW9]


/-! ### Structural equivalence between `valid` and the 66-state automaton -/

section Equivalence

lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨_ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

lemma fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨_ | _ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

lemma neighbors_symm {n : ℕ} {u v : Cell n} (h : neighbors u v) : neighbors v u := by
  dsimp [neighbors] at h ⊢
  rw [Nat.dist_comm v.1.val u.1.val, Nat.dist_comm v.2.val u.2.val]
  exact h

lemma neighbors_row_le {n : ℕ} {u v : Cell n} (h : neighbors u v) :
    u.1.val ≤ v.1.val + 1 ∧ v.1.val ≤ u.1.val + 1 := by
  dsimp [neighbors, Nat.dist] at h
  omega

lemma neighbors_same_col {n : ℕ} {u v : Cell n} (h : neighbors u v)
    (hne : u.1.val ≠ v.1.val) : u.2 = v.2 := by
  dsimp [neighbors, Nat.dist] at h
  have hc : Nat.dist u.2.val v.2.val = 0 := by
    dsimp [Nat.dist]
    omega
  dsimp [Nat.dist] at hc
  exact Fin.ext (by omega)

lemma neighbors_row_eq_mid {n : ℕ} {u v : Cell n} (h : neighbors u v)
    (heq : u.1.val = v.1.val) : u.2 = 1 ∨ v.2 = 1 := by
  dsimp [neighbors, Nat.dist] at h
  have hc : (u.2.val - v.2.val) + (v.2.val - u.2.val) = 1 := by omega
  have hu := u.2.isLt
  have hv := v.2.isLt
  have hm : u.2.val = 1 ∨ v.2.val = 1 := by omega
  exact hm.imp Fin.ext Fin.ext

def SameColorAdj {n : ℕ} (w : Cell n → Fin 4) (u v : Cell n) : Prop :=
  neighbors u v ∧ w u = w v

lemma sameColorAdj_symm {n : ℕ} {w : Cell n → Fin 4} {u v : Cell n}
    (h : SameColorAdj w u v) : SameColorAdj w v u :=
  ⟨neighbors_symm h.1, h.2.symm⟩

def ConnLe {n : ℕ} (w : Cell n → Fin 4) (r : ℕ) (u v : Cell n) : Prop :=
  Relation.ReflTransGen (fun a b => a.1.val ≤ r ∧ b.1.val ≤ r ∧ SameColorAdj w a b) u v

lemma connLe_symm {n : ℕ} {w : Cell n → Fin 4} {r : ℕ} {u v : Cell n}
    (h : ConnLe w r u v) : ConnLe w r v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, sameColorAdj_symm hstep.2.2⟩ ih

lemma connLe_mono {n : ℕ} {w : Cell n → Fin 4} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {u v : Cell n}
    (h : ConnLe w r₁ u v) : ConnLe w r₂ u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hstep.1.trans hr, hstep.2.1.trans hr, hstep.2.2⟩

lemma connLe_to_full {n : ℕ} {w : Cell n → Fin 4} {r : ℕ} {u v : Cell n}
    (h : ConnLe w r u v) : Relation.ReflTransGen (SameColorAdj w) u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.2.2



lemma connLe_isolated {n : ℕ} {w : Cell n → Fin 4} {r : ℕ} {x y : Cell n}
    (hno : ∀ z : Cell n, z.1.val ≤ r → ¬ SameColorAdj w x z)
    (h : ConnLe w r x y) : x = y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a b hab _ _ => exact absurd hab.2.2 (hno b hab.2.1)

lemma walk_hits_row {n : ℕ} (w : Cell n → Fin 4) {r : ℕ} {x y : Cell n}
    (hx : x.1.val ≤ r) (hy : r ≤ y.1.val)
    (hp : Relation.ReflTransGen (SameColorAdj w) x y) :
    ∃ z : Cell n, z.1.val = r ∧ ConnLe w r x z ∧ w z = w x := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_, by omega, .refl, rfl⟩
  | @head a b hab _ ih =>
    by_cases har : a.1.val = r
    · exact ⟨a, har, .refl, rfl⟩
    · have hbr : b.1.val ≤ r := by
        have := neighbors_row_le hab.1
        omega
      obtain ⟨z, hzr, hbz, hwz⟩ := ih hbr
      refine ⟨z, hzr, .head ⟨hx, hbr, hab⟩ hbz, ?_⟩
      rw [hwz, hab.2]

lemma bridge_exists {n : ℕ} (w : Cell n → Fin 4) {r : ℕ} (hr1 : r + 1 < n) {x y : Cell n}
    (hx : x.1.val ≤ r) (hy : r < y.1.val)
    (hp : Relation.ReflTransGen (SameColorAdj w) x y) :
    ∃ j : Fin 3, w (⟨r, by omega⟩, j) = w x ∧ w (⟨r + 1, hr1⟩, j) = w x := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => omega
  | @head a b hab _ ih =>
    by_cases hbr : b.1.val ≤ r
    · obtain ⟨j, hj1, hj2⟩ := ih hbr
      exact ⟨j, by rw [hj1, hab.2], by rw [hj2, hab.2]⟩
    · have hrow := neighbors_row_le hab.1
      have har : a.1.val = r := by omega
      have hb1 : b.1.val = r + 1 := by omega
      have hcol : a.2 = b.2 := neighbors_same_col hab.1 (by omega)
      refine ⟨a.2, ?_, ?_⟩
      · have ha : a = (⟨r, by omega⟩, a.2) := Prod.ext (Fin.ext har) rfl
        rw [← ha]
      · have hb : b = (⟨r + 1, hr1⟩, a.2) := Prod.ext (Fin.ext hb1) hcol.symm
        rw [← hb, ← hab.2]

lemma exit_from_comp {n : ℕ} (w : Cell n → Fin 4) {r : ℕ} (hr1 : r + 1 < n) {x y : Cell n}
    (hx : x.1.val ≤ r) (hy : y.1.val ≤ r) (hnot : ¬ ConnLe w r x y)
    (hp : Relation.ReflTransGen (SameColorAdj w) x y) :
    ∃ j : Fin 3, ConnLe w r x (⟨r, by omega⟩, j) ∧
      w (⟨r, by omega⟩, j) = w x ∧ w (⟨r + 1, hr1⟩, j) = w x := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd .refl hnot
  | @head a b hab _ ih =>
    by_cases hbr : b.1.val ≤ r
    · have hnotb : ¬ ConnLe w r b y := fun hb => hnot (.head ⟨hx, hbr, hab⟩ hb)
      obtain ⟨j, hbj, hw1, hw2⟩ := ih hbr hnotb
      exact ⟨j, .head ⟨hx, hbr, hab⟩ hbj, by rw [hw1, hab.2], by rw [hw2, hab.2]⟩
    · have hrow := neighbors_row_le hab.1
      have har : a.1.val = r := by omega
      have hb1 : b.1.val = r + 1 := by omega
      have hcol : a.2 = b.2 := neighbors_same_col hab.1 (by omega)
      have ha : a = (⟨r, by omega⟩, a.2) := Prod.ext (Fin.ext har) rfl
      have hb : b = (⟨r + 1, hr1⟩, a.2) := Prod.ext (Fin.ext hb1) hcol.symm
      refine ⟨a.2, ?_, ?_, ?_⟩
      · rw [← ha]; exact .refl
      · rw [← ha]
      · rw [← hb, ← hab.2]

lemma proj_connLe {n : ℕ} (w : Cell n → Fin 4) {r : ℕ} (hr1 : r + 1 < n) (c : Fin 4)
    (hmid : w (⟨r + 1, hr1⟩, 1) ≠ c)
    {x y : Cell n} (hxc : w x = c) (hp : ConnLe w (r + 1) x y) :
    ConnLe w r (if x.1.val = r + 1 then (⟨r, by omega⟩, x.2) else x)
      (if y.1.val = r + 1 then (⟨r, by omega⟩, y.2) else y) := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbp ih =>
    have hbc : w b = c := hab.2.2.2 ▸ hxc
    have ih' := ih hbc
    by_cases ha1 : a.1.val = r + 1 <;> by_cases hb1 : b.1.val = r + 1
    · exfalso
      rcases neighbors_row_eq_mid hab.2.2.1 (by omega) with hm | hm
      · apply hmid
        have : a = (⟨r + 1, hr1⟩, 1) := Prod.ext (Fin.ext ha1) hm
        rwa [← this]
      · apply hmid
        have : b = (⟨r + 1, hr1⟩, 1) := Prod.ext (Fin.ext hb1) hm
        rwa [← this]
    · have hrow := neighbors_row_le hab.2.2.1
      have hbr : b.1.val = r := by omega
      have hcol : a.2 = b.2 := neighbors_same_col hab.2.2.1 (by omega)
      have hpeq : (if a.1.val = r + 1 then (⟨r, by omega⟩, a.2) else a) =
          (if b.1.val = r + 1 then (⟨r, by omega⟩, b.2) else b) := by
        rw [if_pos ha1, if_neg hb1]
        exact Prod.ext (Fin.ext hbr.symm) hcol
      rwa [hpeq]
    · have hrow := neighbors_row_le hab.2.2.1
      have har : a.1.val = r := by omega
      have hcol : a.2 = b.2 := neighbors_same_col hab.2.2.1 (by omega)
      have hpeq : (if a.1.val = r + 1 then (⟨r, by omega⟩, a.2) else a) =
          (if b.1.val = r + 1 then (⟨r, by omega⟩, b.2) else b) := by
        rw [if_neg ha1, if_pos hb1]
        exact Prod.ext (Fin.ext har) hcol
      rwa [hpeq]
    · have hale : a.1.val ≤ r := by have := hab.1; omega
      have hble : b.1.val ≤ r := by have := hab.2.1; omega
      rw [if_neg ha1]
      rw [if_neg hb1] at ih'
      exact .head ⟨hale, hble, hab.2.2⟩ ih'

def rowOf {n : ℕ} (w : Cell n → Fin 4) (r : ℕ) (hr : r < n) : Row :=
  (w (⟨r, hr⟩, 0), w (⟨r, hr⟩, 1), w (⟨r, hr⟩, 2))

def rowVec {n : ℕ} (w : Cell n → Fin 4) (k : ℕ) (hk : k < n) : Fin (k + 1) → Row :=
  fun i => rowOf w i.1 (by omega)

def runRowsAux : ∀ k : ℕ, (Fin (k + 1) → Row) → Option State
  | 0, rs =>
    if (rs 0).1 == 0 && (rs 0).2.2 == 1 then some (initState (rs 0).2.1) else none
  | k + 1, rs =>
    (runRowsAux k (Fin.init rs)).bind (fun st => stepState st (rs (Fin.last (k + 1))))

lemma runRowsAux_rowVec_succ {n : ℕ} (w : Cell n → Fin 4) (k : ℕ) (hk : k + 1 < n) :
    runRowsAux (k + 1) (rowVec w (k + 1) hk) =
      (runRowsAux k (rowVec w k (by omega))).bind
        (fun st => stepState st (rowOf w (k + 1) hk)) := by
  have h1 : Fin.init (rowVec w (k + 1) hk) = rowVec w k (by omega) := rfl
  have h2 : rowVec w (k + 1) hk (Fin.last (k + 1)) = rowOf w (k + 1) hk := rfl
  dsimp [runRowsAux]
  rw [h1, h2]

def ColorInv {n : ℕ} (w : Cell n → Fin 4) (r : ℕ) (hr : r < n) (c s : Fin 4) : Prop :=
  match s with
  | 0 => ∀ x : Cell n, x.1.val ≤ r → w x ≠ c
  | 1 => (∃ j : Fin 3, w (⟨r, hr⟩, j) = c) ∧
      (∀ x y : Cell n, x.1.val ≤ r → y.1.val ≤ r → w x = c → w y = c → ConnLe w r x y)
  | 2 => w (⟨r, hr⟩, 0) = c ∧ w (⟨r, hr⟩, 1) ≠ c ∧ w (⟨r, hr⟩, 2) = c ∧
      ¬ ConnLe w r (⟨r, hr⟩, 0) (⟨r, hr⟩, 2) ∧
      (∀ x : Cell n, x.1.val ≤ r → w x = c →
        ConnLe w r x (⟨r, hr⟩, 0) ∨ ConnLe w r x (⟨r, hr⟩, 2))
  | _ => (∀ j : Fin 3, w (⟨r, hr⟩, j) ≠ c) ∧ (∃ x : Cell n, x.1.val ≤ r ∧ w x = c) ∧
      (∀ x y : Cell n, x.1.val ≤ r → y.1.val ≤ r → w x = c → w y = c → ConnLe w r x y)

def StateInv {n : ℕ} (w : Cell n → Fin 4) (r : ℕ) (hr : r < n) (st : State) : Prop :=
  st.r0 = w (⟨r, hr⟩, 0) ∧ st.r1 = w (⟨r, hr⟩, 1) ∧ st.r2 = w (⟨r, hr⟩, 2) ∧
  (st.forbid = true ↔ ∃ h0 : 0 < r,
    w (⟨r - 1, by omega⟩, 1) = w (⟨r, hr⟩, 1) ∧
    w (⟨r, hr⟩, 0) = w (⟨r, hr⟩, 1) ∧ w (⟨r, hr⟩, 2) = w (⟨r, hr⟩, 1)) ∧
  ∀ c : Fin 4, ColorInv w r hr c (st.getS c)

lemma adj_row_same {n : ℕ} {w : Cell n → Fin 4} {r : ℕ} (hr : r < n)
    {j₁ j₂ : Fin 3} (h1 : w (⟨r, hr⟩, j₁) = w (⟨r, hr⟩, 1))
    (h2 : w (⟨r, hr⟩, j₂) = w (⟨r, hr⟩, 1)) :
    ConnLe w r (⟨r, hr⟩, j₁) (⟨r, hr⟩, j₂) := by
  have step1 : ConnLe w r (⟨r, hr⟩, j₁) (⟨r, hr⟩, 1) := by
    fin_cases j₁
    · exact .head ⟨le_rfl, le_rfl, ⟨by simp [neighbors, Nat.dist], h1⟩⟩ .refl
    · exact .refl
    · exact .head ⟨le_rfl, le_rfl, ⟨by simp [neighbors, Nat.dist], h1⟩⟩ .refl
  have step2 : ConnLe w r (⟨r, hr⟩, 1) (⟨r, hr⟩, j₂) := by
    fin_cases j₂
    · exact .head ⟨le_rfl, le_rfl, ⟨by simp [neighbors, Nat.dist], h2.symm⟩⟩ .refl
    · exact .refl
    · exact .head ⟨le_rfl, le_rfl, ⟨by simp [neighbors, Nat.dist], h2.symm⟩⟩ .refl
  exact step1.trans step2

lemma stateInv_zero {n : ℕ} (w : Cell n → Fin 4) (h0 : 0 < n)
    (hw00 : w (⟨0, h0⟩, 0) = 0) (hw02 : w (⟨0, h0⟩, 2) = 1) :
    StateInv w 0 h0 (initState (w (⟨0, h0⟩, 1))) := by
  refine ⟨hw00.symm, rfl, hw02.symm, ?_, ?_⟩
  · simp [initState]
  · intro c
    have hcell : ∀ x : Cell n, x.1.val ≤ 0 → x = (⟨0, h0⟩, x.2) := by
      intro x hx
      exact Prod.ext (Fin.ext (Nat.eq_zero_of_le_zero hx)) rfl
    fin_cases c
    · dsimp [initState, State.getS, ColorInv]
      refine ⟨⟨0, hw00⟩, fun x y hx hy hwx hwy => ?_⟩
      rw [hcell x hx] at hwx ⊢
      rw [hcell y hy] at hwy ⊢
      have hnx : x.2 = 0 ∨ x.2 = 1 := by
        rcases fin3_cases x.2 with hx2 | hx2 | hx2 <;> simp_all
      have hny : y.2 = 0 ∨ y.2 = 1 := by
        rcases fin3_cases y.2 with hy2 | hy2 | hy2 <;> simp_all
      rcases hnx with hx0 | hx1 <;> rcases hny with hy0 | hy1
      · rw [hx0, hy0]; exact .refl
      · rw [hx0, hy1]
        have hb : w (⟨0, h0⟩, 1) = 0 := by rwa [← hy1]
        exact .head ⟨le_rfl, le_rfl, ⟨by simp [neighbors, Nat.dist], hw00.trans hb.symm⟩⟩ .refl
      · rw [hx1, hy0]
        have hb : w (⟨0, h0⟩, 1) = 0 := by rwa [← hx1]
        exact .head ⟨le_rfl, le_rfl, ⟨by simp [neighbors, Nat.dist], hb.trans hw00.symm⟩⟩ .refl
      · rw [hx1, hy1]; exact .refl
    · dsimp [initState, State.getS, ColorInv]
      refine ⟨⟨2, hw02⟩, fun x y hx hy hwx hwy => ?_⟩
      rw [hcell x hx] at hwx ⊢
      rw [hcell y hy] at hwy ⊢
      have hnx : x.2 = 2 ∨ x.2 = 1 := by
        rcases fin3_cases x.2 with hx2 | hx2 | hx2 <;> simp_all
      have hny : y.2 = 2 ∨ y.2 = 1 := by
        rcases fin3_cases y.2 with hy2 | hy2 | hy2 <;> simp_all
      rcases hnx with hx2 | hx1 <;> rcases hny with hy2 | hy1
      · rw [hx2, hy2]; exact .refl
      · rw [hx2, hy1]
        have hb : w (⟨0, h0⟩, 1) = 1 := by rwa [← hy1]
        exact .head ⟨le_rfl, le_rfl, ⟨by simp [neighbors, Nat.dist], hw02.trans hb.symm⟩⟩ .refl
      · rw [hx1, hy2]
        have hb : w (⟨0, h0⟩, 1) = 1 := by rwa [← hx1]
        exact .head ⟨le_rfl, le_rfl, ⟨by simp [neighbors, Nat.dist], hb.trans hw02.symm⟩⟩ .refl
      · rw [hx1, hy1]; exact .refl
    · dsimp [initState, State.getS]
      by_cases hb : w (⟨0, h0⟩, 1) = 2
      · simp only [hb, beq_self_eq_true, ↓reduceIte, ColorInv]
        refine ⟨⟨1, hb⟩, fun x y hx hy hwx hwy => ?_⟩
        rw [hcell x hx] at hwx ⊢
        rw [hcell y hy] at hwy ⊢
        have hx1 : x.2 = 1 := by rcases fin3_cases x.2 with hx2 | hx2 | hx2 <;> simp_all
        have hy1 : y.2 = 1 := by rcases fin3_cases y.2 with hy2 | hy2 | hy2 <;> simp_all
        rw [hx1, hy1]; exact .refl
      · have hbeq : (w (⟨0, h0⟩, 1) == 2) = false := beq_false_of_ne hb
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ColorInv]
        intro x hx
        rw [hcell x hx]
        rcases fin3_cases x.2 with hx2 | hx2 | hx2 <;> simp_all <;> decide
    · dsimp [initState, State.getS]
      by_cases hb : w (⟨0, h0⟩, 1) = 3
      · simp only [hb, beq_self_eq_true, ↓reduceIte, ColorInv]
        refine ⟨⟨1, hb⟩, fun x y hx hy hwx hwy => ?_⟩
        rw [hcell x hx] at hwx ⊢
        rw [hcell y hy] at hwy ⊢
        have hx1 : x.2 = 1 := by rcases fin3_cases x.2 with hx2 | hx2 | hx2 <;> simp_all
        have hy1 : y.2 = 1 := by rcases fin3_cases y.2 with hy2 | hy2 | hy2 <;> simp_all
        rw [hx1, hy1]; exact .refl
      · have hbeq : (w (⟨0, h0⟩, 1) == 3) = false := beq_false_of_ne hb
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ColorInv]
        intro x hx
        rw [hcell x hx]
        rcases fin3_cases x.2 with hx2 | hx2 | hx2 <;> simp_all <;> decide

lemma updateColor_step {n : ℕ} (w : Cell n → Fin 4) {r : ℕ} (hr : r < n) (hr1 : r + 1 < n)
    (c s s' : Fin 4) (hinv : ColorInv w r hr c s)
    (hupd : updateColor (rowOf w r hr) (rowOf w (r + 1) hr1) s c = some s') :
    ColorInv w (r + 1) hr1 c s' := by
  have vert : ∀ j : Fin 3, w (⟨r, hr⟩, j) = c → w (⟨r + 1, hr1⟩, j) = c →
      ConnLe w (r + 1) (⟨r, hr⟩, j) (⟨r + 1, hr1⟩, j) := by
    intro j hj1 hj2
    exact .head ⟨Nat.le_succ r, le_rfl, ⟨by simp [neighbors, Nat.dist], hj1.trans hj2.symm⟩⟩ .refl
  have vert_symm : ∀ j : Fin 3, w (⟨r, hr⟩, j) = c → w (⟨r + 1, hr1⟩, j) = c →
      ConnLe w (r + 1) (⟨r + 1, hr1⟩, j) (⟨r, hr⟩, j) :=
    fun j hj1 hj2 => connLe_symm (vert j hj1 hj2)
  have split_cell : ∀ x : Cell n, x.1.val ≤ r + 1 →
      x.1.val ≤ r ∨ ∃ j : Fin 3, x = (⟨r + 1, hr1⟩, j) := by
    intro x hx
    rcases Nat.lt_or_eq_of_le hx with hlt | heq
    · exact Or.inl (by omega)
    · exact Or.inr ⟨x.2, Prod.ext (Fin.ext heq) rfl⟩
  have hrow_conn : ∀ j₁ j₂ : Fin 3, w (⟨r + 1, hr1⟩, 1) = c →
      w (⟨r + 1, hr1⟩, j₁) = c → w (⟨r + 1, hr1⟩, j₂) = c →
      ConnLe w (r + 1) (⟨r + 1, hr1⟩, j₁) (⟨r + 1, hr1⟩, j₂) := by
    intro j₁ j₂ hm h1 h2
    exact adj_row_same hr1 (h1.trans hm.symm) (h2.trans hm.symm)
  dsimp [updateColor, rowOf] at hupd
  by_cases h0 : w (⟨r + 1, hr1⟩, 0) = c <;>
    by_cases h1 : w (⟨r + 1, hr1⟩, 1) = c <;>
    by_cases h2 : w (⟨r + 1, hr1⟩, 2) = c
  -- All 8 cases of (h0, h1, h2) and 4 cases of s
  all_goals
    try rw [h0] at hupd
    try rw [h1] at hupd
    try rw [h2] at hupd
    try rw [beq_false_of_ne h0] at hupd
    try rw [beq_false_of_ne h1] at hupd
    try rw [beq_false_of_ne h2] at hupd
    try simp only [beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, Bool.false_eq_true, eq_self, ↓reduceIte] at hupd
  all_goals
    rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
      (simp only [Option.some.injEq, reduceCtorEq] at hupd; try exact hupd.elim)
  -- Now solve all surviving valid transitions cleanly
  · -- s = 0, row r+1 = [0,1,2] -> s' = 1
    subst hupd
    refine ⟨⟨0, h0⟩, fun x y hx hy hwx hwy => ?_⟩
    rcases split_cell x hx with hle | ⟨jx, rfl⟩
    · exact absurd hwx (hinv x hle)
    · rcases split_cell y hy with hle | ⟨jy, rfl⟩
      · exact absurd hwy (hinv y hle)
      · exact hrow_conn jx jy h1 hwx hwy
  · -- s = 1, row r+1 = [0,1,2] -> s' = 1
    have hbr : (w (⟨r, hr⟩, 0) = c) ∨ (w (⟨r, hr⟩, 1) = c) ∨ (w (⟨r, hr⟩, 2) = c) := by
      by_cases c0 : w (⟨r, hr⟩, 0) = c
      · exact Or.inl c0
      · by_cases c1 : w (⟨r, hr⟩, 1) = c
        · exact Or.inr (Or.inl c1)
        · by_cases c2 : w (⟨r, hr⟩, 2) = c
          · exact Or.inr (Or.inr c2)
          · exfalso
            rw [beq_false_of_ne c0, beq_false_of_ne c1, beq_false_of_ne c2] at hupd
            simp at hupd
    have hs' : 1 = s' := by
      rcases hbr with c0 | c1 | c2 <;> [rw [c0] at hupd; rw [c1] at hupd; rw [c2] at hupd] <;>
        simpa using hupd
    subst hs'
    refine ⟨⟨0, h0⟩, fun x y hx hy hwx hwy => ?_⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, w (⟨r, hr⟩, j₀) = c ∧ w (⟨r + 1, hr1⟩, j₀) = c := by
      rcases hbr with c0 | c1 | c2
      · exact ⟨0, c0, h0⟩
      · exact ⟨1, c1, h1⟩
      · exact ⟨2, c2, h2⟩
    have to_j0 : ∀ z : Cell n, z.1.val ≤ r + 1 → w z = c →
        ConnLe w (r + 1) z (⟨r + 1, hr1⟩, j₀) := by
      intro z hz hwz
      rcases split_cell z hz with hle | ⟨jz, rfl⟩
      · exact (connLe_mono (Nat.le_succ r) (hinv.2 z (⟨r, hr⟩, j₀) hle le_rfl hwz hj₀.1)).trans
          (vert j₀ hj₀.1 hj₀.2)
      · exact hrow_conn jz j₀ h1 hwz hj₀.2
    exact (to_j0 x hx hwx).trans (connLe_symm (to_j0 y hy hwy))
  · -- s = 2, row r+1 = [0,1,2] -> s' = 1
    subst hupd
    refine ⟨⟨0, h0⟩, fun x y hx hy hwx hwy => ?_⟩
    have to_0 : ∀ z : Cell n, z.1.val ≤ r + 1 → w z = c →
        ConnLe w (r + 1) z (⟨r + 1, hr1⟩, 0) := by
      intro z hz hwz
      rcases split_cell z hz with hle | ⟨jz, rfl⟩
      · rcases hinv.2.2.2.2 z hle hwz with hz0 | hz2
        · exact (connLe_mono (Nat.le_succ r) hz0).trans (vert 0 hinv.1 h0)
        · exact (connLe_mono (Nat.le_succ r) hz2).trans
            ((vert 2 hinv.2.2.1 h2).trans (hrow_conn 2 0 h1 h2 h0))
      · exact hrow_conn jz 0 h1 hwz h0
    exact (to_0 x hx hwx).trans (connLe_symm (to_0 y hy hwy))
  · -- s = 0, row r+1 = [0,1] -> s' = 1
    subst hupd
    refine ⟨⟨0, h0⟩, fun x y hx hy hwx hwy => ?_⟩
    rcases split_cell x hx with hle | ⟨jx, rfl⟩
    · exact absurd hwx (hinv x hle)
    · rcases split_cell y hy with hle | ⟨jy, rfl⟩
      · exact absurd hwy (hinv y hle)
      · exact hrow_conn jx jy h1 hwx hwy
  · -- s = 1, row r+1 = [0,1] -> s' = 1
    have hbr : (w (⟨r, hr⟩, 0) = c) ∨ (w (⟨r, hr⟩, 1) = c) := by
      by_cases c0 : w (⟨r, hr⟩, 0) = c
      · exact Or.inl c0
      · by_cases c1 : w (⟨r, hr⟩, 1) = c
        · exact Or.inr c1
        · exfalso
          rw [beq_false_of_ne c0, beq_false_of_ne c1] at hupd
          simp at hupd
    have hs' : 1 = s' := by
      rcases hbr with c0 | c1 <;> [rw [c0] at hupd; rw [c1] at hupd] <;>
        simpa using hupd
    subst hs'
    refine ⟨⟨0, h0⟩, fun x y hx hy hwx hwy => ?_⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, w (⟨r, hr⟩, j₀) = c ∧ w (⟨r + 1, hr1⟩, j₀) = c := by
      rcases hbr with c0 | c1
      · exact ⟨0, c0, h0⟩
      · exact ⟨1, c1, h1⟩
    have to_j0 : ∀ z : Cell n, z.1.val ≤ r + 1 → w z = c →
        ConnLe w (r + 1) z (⟨r + 1, hr1⟩, j₀) := by
      intro z hz hwz
      rcases split_cell z hz with hle | ⟨jz, rfl⟩
      · exact (connLe_mono (Nat.le_succ r) (hinv.2 z (⟨r, hr⟩, j₀) hle le_rfl hwz hj₀.1)).trans
          (vert j₀ hj₀.1 hj₀.2)
      · exact hrow_conn jz j₀ h1 hwz hj₀.2
    exact (to_j0 x hx hwx).trans (connLe_symm (to_j0 y hy hwy))
  · -- s = 0, row r+1 = [0,2] -> s' = 2
    subst hupd
    refine ⟨h0, h1, h2, ?_, ?_⟩
    · intro hconn
      have heq := connLe_isolated (fun z hz hadj => by
        rcases split_cell z hz with hle | ⟨jz, rfl⟩
        · exact hinv z hle (hadj.2.symm.trans h0)
        · have hm := neighbors_row_eq_mid hadj.1 rfl
          rcases hm with hm0 | hm1
          · simp at hm0
          · exact h1 (hm1 ▸ hadj.2.symm.trans h0)) hconn
      simp at heq
    · intro x hx hwx
      rcases split_cell x hx with hle | ⟨jx, rfl⟩
      · exact absurd hwx (hinv x hle)
      · fin_cases jx
        · exact Or.inl .refl
        · exact absurd hwx h1
        · exact Or.inr .refl
  · -- s = 1, row r+1 = [0,2] -> s' = 1 or 2
    by_cases c0 : w (⟨r, hr⟩, 0) = c <;> by_cases c2 : w (⟨r, hr⟩, 2) = c <;>
      (try rw [c0] at hupd) <;> (try rw [c2] at hupd) <;>
      (try rw [beq_false_of_ne c0] at hupd) <;> (try rw [beq_false_of_ne c2] at hupd) <;>
      simp_all only [beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
        Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, eq_self, ↓reduceIte,
        Option.some.injEq, reduceCtorEq]
    · subst hupd
      refine ⟨⟨0, h0⟩, fun x y hx hy hwx hwy => ?_⟩
      have to_0 : ∀ z : Cell n, z.1.val ≤ r + 1 → w z = c →
          ConnLe w (r + 1) z (⟨r + 1, hr1⟩, 0) := by
        intro z hz hwz
        rcases split_cell z hz with hle | ⟨jz, rfl⟩
        · exact (connLe_mono (Nat.le_succ r) (hinv.2 z (⟨r, hr⟩, 0) hle le_rfl hwz c0)).trans
            (vert 0 c0 h0)
        · fin_cases jz
          · exact .refl
          · exact absurd hwz h1
          · exact (vert_symm 2 c2 h2).trans
              ((connLe_mono (Nat.le_succ r) (hinv.2 (⟨r, hr⟩, 2) (⟨r, hr⟩, 0) le_rfl le_rfl c2 c0)).trans
              (vert 0 c0 h0))
      exact (to_0 x hx hwx).trans (connLe_symm (to_0 y hy hwy))
    · subst hupd
      refine ⟨h0, h1, h2, ?_, ?_⟩
      · intro hconn
        have heq := connLe_isolated (fun z hz hadj => by
          rcases split_cell z hz with hle | ⟨jz, rfl⟩
          · have hrw := neighbors_row_le hadj.1
            dsimp at hrw
            have hzr : z.1.val = r := by omega
            have hzc : z.2 = 2 := (neighbors_same_col hadj.1 (by dsimp; omega)).symm
            have : z = (⟨r, hr⟩, 2) := Prod.ext (Fin.ext hzr) hzc
            rw [this] at hadj
            exact c2 (hadj.2.symm.trans h2)
          · have hm := neighbors_row_eq_mid hadj.1 rfl
            rcases hm with hm2 | hm1
            · simp at hm2
            · exact h1 (hm1 ▸ hadj.2.symm.trans h2)) (connLe_symm hconn)
        simp at heq
      · intro x hx hwx
        rcases split_cell x hx with hle | ⟨jx, rfl⟩
        · exact Or.inl ((connLe_mono (Nat.le_succ r) (hinv.2 x (⟨r, hr⟩, 0) hle le_rfl hwx c0)).trans
            (vert 0 c0 h0))
        · fin_cases jx
          · exact Or.inl .refl
          · exact absurd hwx h1
          · exact Or.inr .refl
    · subst hupd
      refine ⟨h0, h1, h2, ?_, ?_⟩
      · intro hconn
        have heq := connLe_isolated (fun z hz hadj => by
          rcases split_cell z hz with hle | ⟨jz, rfl⟩
          · have hrw := neighbors_row_le hadj.1
            dsimp at hrw
            have hzr : z.1.val = r := by omega
            have hzc : z.2 = 0 := (neighbors_same_col hadj.1 (by dsimp; omega)).symm
            have : z = (⟨r, hr⟩, 0) := Prod.ext (Fin.ext hzr) hzc
            rw [this] at hadj
            exact c0 (hadj.2.symm.trans h0)
          · have hm := neighbors_row_eq_mid hadj.1 rfl
            rcases hm with hm0 | hm1
            · simp at hm0
            · exact h1 (hm1 ▸ hadj.2.symm.trans h0)) hconn
        simp at heq
      · intro x hx hwx
        rcases split_cell x hx with hle | ⟨jx, rfl⟩
        · exact Or.inr ((connLe_mono (Nat.le_succ r) (hinv.2 x (⟨r, hr⟩, 2) hle le_rfl hwx c2)).trans
            (vert 2 c2 h2))
        · fin_cases jx
          · exact Or.inl .refl
          · exact absurd hwx h1
          · exact Or.inr .refl
  · -- s = 2, row r+1 = [0,2] -> s' = 2
    subst hupd
    refine ⟨h0, h1, h2, ?_, ?_⟩
    · intro hconn
      have hp := proj_connLe w hr1 c h1 h0 hconn
      simp only [↓reduceIte] at hp
      exact hinv.2.2.2.1 hp
    · intro x hx hwx
      rcases split_cell x hx with hle | ⟨jx, rfl⟩
      · rcases hinv.2.2.2.2 x hle hwx with hx0 | hx2
        · exact Or.inl ((connLe_mono (Nat.le_succ r) hx0).trans (vert 0 hinv.1 h0))
        · exact Or.inr ((connLe_mono (Nat.le_succ r) hx2).trans (vert 2 hinv.2.2.1 h2))
      · fin_cases jx
        · exact Or.inl .refl
        · exact absurd hwx h1
        · exact Or.inr .refl
  · -- s = 0, row r+1 = [0] -> s' = 1
    subst hupd
    refine ⟨⟨0, h0⟩, fun x y hx hy hwx hwy => ?_⟩
    rcases split_cell x hx with hle | ⟨jx, rfl⟩
    · exact absurd hwx (hinv x hle)
    · rcases split_cell y hy with hle | ⟨jy, rfl⟩
      · exact absurd hwy (hinv y hle)
      · have hjx : jx = 0 := by fin_cases jx <;> simp_all
        have hjy : jy = 0 := by fin_cases jy <;> simp_all
        rw [hjx, hjy]; exact .refl
  · -- s = 1, row r+1 = [0] -> s' = 1
    have c0 : w (⟨r, hr⟩, 0) = c := by
      by_contra hne
      rw [beq_false_of_ne hne] at hupd
      simp at hupd
    have hs' : 1 = s' := by rw [c0] at hupd; simpa using hupd
    subst hs'
    refine ⟨⟨0, h0⟩, fun x y hx hy hwx hwy => ?_⟩
    have to_0 : ∀ z : Cell n, z.1.val ≤ r + 1 → w z = c →
        ConnLe w (r + 1) z (⟨r + 1, hr1⟩, 0) := by
      intro z hz hwz
      rcases split_cell z hz with hle | ⟨jz, rfl⟩
      · exact (connLe_mono (Nat.le_succ r) (hinv.2 z (⟨r, hr⟩, 0) hle le_rfl hwz c0)).trans
          (vert 0 c0 h0)
      · have hjz : jz = 0 := by fin_cases jz <;> simp_all
        rw [hjz]; exact .refl
    exact (to_0 x hx hwx).trans (connLe_symm (to_0 y hy hwy))
  · -- s = 0, row r+1 = [1,2] -> s' = 1
    subst hupd
    refine ⟨⟨1, h1⟩, fun x y hx hy hwx hwy => ?_⟩
    rcases split_cell x hx with hle | ⟨jx, rfl⟩
    · exact absurd hwx (hinv x hle)
    · rcases split_cell y hy with hle | ⟨jy, rfl⟩
      · exact absurd hwy (hinv y hle)
      · exact hrow_conn jx jy h1 hwx hwy
  · -- s = 1, row r+1 = [1,2] -> s' = 1
    have hbr : (w (⟨r, hr⟩, 1) = c) ∨ (w (⟨r, hr⟩, 2) = c) := by
      by_cases c1 : w (⟨r, hr⟩, 1) = c
      · exact Or.inl c1
      · by_cases c2 : w (⟨r, hr⟩, 2) = c
        · exact Or.inr c2
        · exfalso
          rw [beq_false_of_ne c1, beq_false_of_ne c2] at hupd
          simp at hupd
    have hs' : 1 = s' := by
      rcases hbr with c1 | c2 <;> [rw [c1] at hupd; rw [c2] at hupd] <;>
        simpa using hupd
    subst hs'
    refine ⟨⟨1, h1⟩, fun x y hx hy hwx hwy => ?_⟩
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, w (⟨r, hr⟩, j₀) = c ∧ w (⟨r + 1, hr1⟩, j₀) = c := by
      rcases hbr with c1 | c2
      · exact ⟨1, c1, h1⟩
      · exact ⟨2, c2, h2⟩
    have to_j0 : ∀ z : Cell n, z.1.val ≤ r + 1 → w z = c →
        ConnLe w (r + 1) z (⟨r + 1, hr1⟩, j₀) := by
      intro z hz hwz
      rcases split_cell z hz with hle | ⟨jz, rfl⟩
      · exact (connLe_mono (Nat.le_succ r) (hinv.2 z (⟨r, hr⟩, j₀) hle le_rfl hwz hj₀.1)).trans
          (vert j₀ hj₀.1 hj₀.2)
      · exact hrow_conn jz j₀ h1 hwz hj₀.2
    exact (to_j0 x hx hwx).trans (connLe_symm (to_j0 y hy hwy))
  · -- s = 0, row r+1 = [1] -> s' = 1
    subst hupd
    refine ⟨⟨1, h1⟩, fun x y hx hy hwx hwy => ?_⟩
    rcases split_cell x hx with hle | ⟨jx, rfl⟩
    · exact absurd hwx (hinv x hle)
    · rcases split_cell y hy with hle | ⟨jy, rfl⟩
      · exact absurd hwy (hinv y hle)
      · have hjx : jx = 1 := by fin_cases jx <;> simp_all
        have hjy : jy = 1 := by fin_cases jy <;> simp_all
        rw [hjx, hjy]; exact .refl
  · -- s = 1, row r+1 = [1] -> s' = 1
    have c1 : w (⟨r, hr⟩, 1) = c := by
      by_contra hne
      rw [beq_false_of_ne hne] at hupd
      simp at hupd
    have hs' : 1 = s' := by rw [c1] at hupd; simpa using hupd
    subst hs'
    refine ⟨⟨1, h1⟩, fun x y hx hy hwx hwy => ?_⟩
    have to_1 : ∀ z : Cell n, z.1.val ≤ r + 1 → w z = c →
        ConnLe w (r + 1) z (⟨r + 1, hr1⟩, 1) := by
      intro z hz hwz
      rcases split_cell z hz with hle | ⟨jz, rfl⟩
      · exact (connLe_mono (Nat.le_succ r) (hinv.2 z (⟨r, hr⟩, 1) hle le_rfl hwz c1)).trans
          (vert 1 c1 h1)
      · have hjz : jz = 1 := by fin_cases jz <;> simp_all
        rw [hjz]; exact .refl
    exact (to_1 x hx hwx).trans (connLe_symm (to_1 y hy hwy))
  · -- s = 0, row r+1 = [2] -> s' = 1
    subst hupd
    refine ⟨⟨2, h2⟩, fun x y hx hy hwx hwy => ?_⟩
    rcases split_cell x hx with hle | ⟨jx, rfl⟩
    · exact absurd hwx (hinv x hle)
    · rcases split_cell y hy with hle | ⟨jy, rfl⟩
      · exact absurd hwy (hinv y hle)
      · have hjx : jx = 2 := by fin_cases jx <;> simp_all
        have hjy : jy = 2 := by fin_cases jy <;> simp_all
        rw [hjx, hjy]; exact .refl
  · -- s = 1, row r+1 = [2] -> s' = 1
    have c2 : w (⟨r, hr⟩, 2) = c := by
      by_contra hne
      rw [beq_false_of_ne hne] at hupd
      simp at hupd
    have hs' : 1 = s' := by rw [c2] at hupd; simpa using hupd
    subst hs'
    refine ⟨⟨2, h2⟩, fun x y hx hy hwx hwy => ?_⟩
    have to_2 : ∀ z : Cell n, z.1.val ≤ r + 1 → w z = c →
        ConnLe w (r + 1) z (⟨r + 1, hr1⟩, 2) := by
      intro z hz hwz
      rcases split_cell z hz with hle | ⟨jz, rfl⟩
      · exact (connLe_mono (Nat.le_succ r) (hinv.2 z (⟨r, hr⟩, 2) hle le_rfl hwz c2)).trans
          (vert 2 c2 h2)
      · have hjz : jz = 2 := by fin_cases jz <;> simp_all
        rw [hjz]; exact .refl
    exact (to_2 x hx hwx).trans (connLe_symm (to_2 y hy hwy))
  · -- s = 0, no c in r+1 -> s' = 0
    subst hupd
    intro x hx
    rcases split_cell x hx with hle | ⟨j, rfl⟩
    · exact hinv x hle
    · fin_cases j
      · simpa using h0
      · simpa using h1
      · simpa using h2
  · -- s = 1, no c in r+1 -> s' = 3
    subst hupd
    refine ⟨?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · simpa using h0
      · simpa using h1
      · simpa using h2
    · obtain ⟨j, hj⟩ := hinv.1
      exact ⟨(⟨r, hr⟩, j), Nat.le_succ r, hj⟩
    · intro x y hx hy hwx hwy
      have hx' : x.1.val ≤ r := by
        rcases split_cell x hx with hle | ⟨j, rfl⟩
        · exact hle
        · fin_cases j
          · exact absurd (by simpa using hwx) h0
          · exact absurd (by simpa using hwx) h1
          · exact absurd (by simpa using hwx) h2
      have hy' : y.1.val ≤ r := by
        rcases split_cell y hy with hle | ⟨j, rfl⟩
        · exact hle
        · fin_cases j
          · exact absurd (by simpa using hwy) h0
          · exact absurd (by simpa using hwy) h1
          · exact absurd (by simpa using hwy) h2
      exact connLe_mono (Nat.le_succ r) (hinv.2 x y hx' hy' hwx hwy)
  · -- s = 3, no c in r+1 -> s' = 3
    subst hupd
    refine ⟨?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · simpa using h0
      · simpa using h1
      · simpa using h2
    · obtain ⟨x, hx, hwx⟩ := hinv.2.1
      exact ⟨x, hx.trans (Nat.le_succ r), hwx⟩
    · intro x y hx hy hwx hwy
      have hx' : x.1.val ≤ r := by
        rcases split_cell x hx with hle | ⟨j, rfl⟩
        · exact hle
        · fin_cases j
          · exact absurd (by simpa using hwx) h0
          · exact absurd (by simpa using hwx) h1
          · exact absurd (by simpa using hwx) h2
      have hy' : y.1.val ≤ r := by
        rcases split_cell y hy with hle | ⟨j, rfl⟩
        · exact hle
        · fin_cases j
          · exact absurd (by simpa using hwy) h0
          · exact absurd (by simpa using hwy) h1
          · exact absurd (by simpa using hwy) h2
      exact connLe_mono (Nat.le_succ r) (hinv.2.2 x y hx' hy' hwx hwy)

lemma stateInv_step {n : ℕ} (w : Cell n → Fin 4) {r : ℕ} (hr : r < n) (hr1 : r + 1 < n)
    {st st' : State} (hinv : StateInv w r hr st)
    (hstep : stepState st (rowOf w (r + 1) hr1) = some st') :
    StateInv w (r + 1) hr1 st' := by
  dsimp [stepState] at hstep
  split_ifs at hstep with hforb
  simp only [Option.bind_eq_some_iff] at hstep
  rcases hstep with ⟨s0, hs0, s1, hs1, s2, hs2, s3, hs3, hrest⟩
  split_ifs at hrest
  simp only [Option.some.injEq] at hrest
  subst hrest
  rcases hinv with ⟨hr0, hr1s, hr2, hfb, hcol⟩
  have hrow_eq : (st.r0, st.r1, st.r2) = rowOf w r hr := by
    simp only [rowOf, hr0, hr1s, hr2]
  rw [hrow_eq] at hs0 hs1 hs2 hs3
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · dsimp [rowOf]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨Nat.succ_pos r, ?_, h1, h2.symm⟩
      simpa [hr1s] using h3
    · rintro ⟨_, hm1, hm0, hm2⟩
      refine ⟨⟨hm0, hm2.symm⟩, ?_⟩
      simpa [hr1s] using hm1
  · intro c
    fin_cases c
    · exact updateColor_step w hr hr1 0 st.s0 s0 (hcol 0) hs0
    · exact updateColor_step w hr hr1 1 st.s1 s1 (hcol 1) hs1
    · exact updateColor_step w hr hr1 2 st.s2 s2 (hcol 2) hs2
    · exact updateColor_step w hr hr1 3 st.s3 s3 (hcol 3) hs3

lemma deg_le_three_of_no_four {n : ℕ} (w : Cell n → Fin 4) (hno4 : ∀ r : ℕ, (h0 : 0 < r) →
    (hr1 : r + 1 < n) → ¬ (w (⟨r - 1, by omega⟩, 1) = w (⟨r, by omega⟩, 1) ∧
      w (⟨r, by omega⟩, 0) = w (⟨r, by omega⟩, 1) ∧ w (⟨r, by omega⟩, 2) = w (⟨r, by omega⟩, 1) ∧
      w (⟨r + 1, hr1⟩, 1) = w (⟨r, by omega⟩, 1))) :
    ∀ u : Cell n, Nat.card {v : Cell n // neighbors u v ∧ w u = w v} ≤ 3 := by
  intro u
  classical
  rw [Nat.card_eq_fintype_card]
  have hsub : ∀ v : Cell n, neighbors u v ∧ w u = w v →
      (v.1.val + 1 = u.1.val ∧ v.2 = u.2) ∨
      (v.1.val = u.1.val + 1 ∧ v.2 = u.2) ∨
      (v.1 = u.1 ∧ v.2.val + 1 = u.2.val) ∨
      (v.1 = u.1 ∧ u.2.val + 1 = v.2.val) := by
    intro v ⟨hn, _⟩
    dsimp [neighbors, Nat.dist] at hn
    by_cases h1 : u.1.val = v.1.val
    · have h1' : u.1 = v.1 := Fin.ext h1
      omega
    · have hc : u.2.val = v.2.val := by omega
      have hc' : v.2 = u.2 := Fin.ext hc.symm
      omega
  -- Map each neighbor into Fin 4, and show at least one of Fin 4 is missed
  let dir : {v : Cell n // neighbors u v ∧ w u = w v} → Fin 4 := fun ⟨v, _⟩ =>
    if v.1.val + 1 = u.1.val then 0
    else if v.1.val = u.1.val + 1 then 1
    else if v.2.val + 1 = u.2.val then 2
    else 3
  have hdir_inj : Function.Injective dir := by
    have coords : ∀ (x : {v : Cell n // neighbors u v ∧ w u = w v}),
        (dir x = 0 → x.1.1.val + 1 = u.1.val ∧ x.1.2 = u.2) ∧
        (dir x = 1 → x.1.1.val = u.1.val + 1 ∧ x.1.2 = u.2) ∧
        (dir x = 2 → x.1.1 = u.1 ∧ x.1.2.val + 1 = u.2.val) ∧
        (dir x = 3 → x.1.1 = u.1 ∧ u.2.val + 1 = x.1.2.val) := by
      intro ⟨v, hv⟩
      have hv4 := hsub v hv
      simp only [Fin.ext_iff] at hv4
      dsimp [dir]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp at h <;>
        (rcases hv4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
         first | exact ⟨by omega, Fin.ext (by omega)⟩ | exact ⟨Fin.ext (by omega), by omega⟩ | (exfalso; omega))
    intro a b heq
    have ha := coords a
    have hb := coords b
    rcases fin4_cases (dir a) with hd | hd | hd | hd
    · have ha' := ha.1 hd
      have hb' := hb.1 (heq.symm.trans hd)
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (ha'.2.trans hb'.2.symm))
    · have ha' := ha.2.1 hd
      have hb' := hb.2.1 (heq.symm.trans hd)
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (ha'.2.trans hb'.2.symm))
    · have ha' := ha.2.2.1 hd
      have hb' := hb.2.2.1 (heq.symm.trans hd)
      exact Subtype.ext (Prod.ext (ha'.1.trans hb'.1.symm) (Fin.ext (by omega)))
    · have ha' := ha.2.2.2 hd
      have hb' := hb.2.2.2 (heq.symm.trans hd)
      exact Subtype.ext (Prod.ext (ha'.1.trans hb'.1.symm) (Fin.ext (by omega)))
  have hex_miss : ∃ d : Fin 4, ∀ v : {v : Cell n // neighbors u v ∧ w u = w v}, dir v ≠ d := by
    by_cases hup : 0 < u.1.val
    · by_cases hdn : u.1.val + 1 < n
      · by_cases hmid : u.2 = 1
        · have hu_eq : u = (⟨u.1.val, u.1.isLt⟩, 1) := Prod.ext (Fin.ext rfl) hmid
          by_cases heq0 : w (⟨u.1.val - 1, by omega⟩, 1) = w u
          · by_cases heqL : w (⟨u.1.val, u.1.isLt⟩, 0) = w u
            · by_cases heqR : w (⟨u.1.val, u.1.isLt⟩, 2) = w u
              · refine ⟨1, fun ⟨v, hv⟩ h => ?_⟩
                dsimp [dir] at h
                split_ifs at h with c0 c1 <;> try simp at h
                have hvrow : v.1.val = u.1.val + 1 := c1
                have hvcol : v.2 = 1 := (neighbors_same_col hv.1 (by omega)).symm.trans hmid
                have hv_eq : v = (⟨u.1.val + 1, hdn⟩, 1) := Prod.ext (Fin.ext hvrow) hvcol
                apply hno4 u.1.val hup hdn
                refine ⟨?_, ?_, ?_, ?_⟩
                · simpa [← hu_eq] using heq0
                · simpa [← hu_eq] using heqL
                · simpa [← hu_eq] using heqR
                · simpa [← hu_eq, ← hv_eq] using hv.2.symm
              · refine ⟨3, fun ⟨v, hv⟩ h => ?_⟩
                dsimp [dir] at h
                split_ifs at h with c0 c1 c2 <;> try simp at h
                have hv4 := hsub v hv
                rcases hv4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨hrv, hcv⟩
                · omega
                · omega
                · omega
                · have hm : u.2.val = 1 := congrArg Fin.val hmid
                  have hvcol : v.2 = 2 := Fin.ext (by omega)
                  have hv_eq : v = (⟨u.1.val, u.1.isLt⟩, 2) := Prod.ext hrv hvcol
                  exact heqR (hv_eq ▸ hv.2.symm)
            · refine ⟨2, fun ⟨v, hv⟩ h => ?_⟩
              dsimp [dir] at h
              split_ifs at h with c0 c1 c2 <;> try simp at h
              have hv4 := hsub v hv
              rcases hv4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hrv, hcv⟩ | ⟨_, hcv⟩
              · omega
              · omega
              · have hvcol : v.2 = 0 := Fin.ext (by rw [hmid] at hcv; omega)
                have hv_eq : v = (⟨u.1.val, u.1.isLt⟩, 0) := Prod.ext hrv hvcol
                exact heqL (hv_eq ▸ hv.2.symm)
              · omega
          · refine ⟨0, fun ⟨v, hv⟩ h => ?_⟩
            dsimp [dir] at h
            split_ifs at h with c0 <;> try simp at h
            have hvcol : v.2 = 1 := (neighbors_same_col hv.1 (by omega)).symm.trans hmid
            have hv_eq : v = (⟨u.1.val - 1, by omega⟩, 1) := Prod.ext (Fin.ext (by dsimp; omega)) hvcol
            exact heq0 (hv_eq ▸ hv.2.symm)
        · by_cases hc0 : u.2 = 0
          · refine ⟨2, fun ⟨v, hv⟩ h => ?_⟩
            dsimp [dir] at h
            split_ifs at h with c0 c1 c2 <;> try simp at h
            have hv4 := hsub v hv
            rcases hv4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hcv⟩ | ⟨_, hcv⟩
            · omega
            · omega
            · rw [hc0] at hcv; simp at hcv
            · omega
          · have hc2 : u.2 = 2 := by rcases fin3_cases u.2 with hu2 | hu2 | hu2 <;> simp_all
            refine ⟨3, fun ⟨v, hv⟩ h => ?_⟩
            dsimp [dir] at h
            split_ifs at h with c0 c1 c2 <;> try simp at h
            have hv4 := hsub v hv
            rcases hv4 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hcv⟩ | ⟨_, hcv⟩
            · omega
            · omega
            · omega
            · have : u.2.val = 2 := congrArg Fin.val hc2; have := v.2.isLt; omega
      · refine ⟨1, fun ⟨v, hv⟩ h => ?_⟩
        dsimp [dir] at h
        split_ifs at h with c0 c1 <;> try simp at h
        have := v.1.isLt
        omega
    · refine ⟨0, fun ⟨v, hv⟩ h => ?_⟩
      dsimp [dir] at h
      split_ifs at h with c0 <;> try simp at h
      omega
  obtain ⟨d, hd⟩ := hex_miss
  have hle : (Finset.univ.image dir).card ≤ 3 := by
    have hsubd : Finset.univ.image dir ⊆ Finset.univ.erase d := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨v, -, rfl⟩ := hx
      exact Finset.mem_erase.mpr ⟨hd v, Finset.mem_univ _⟩
    calc (Finset.univ.image dir).card ≤ (Finset.univ.erase d).card := Finset.card_le_card hsubd
      _ = 3 := by simp
  rwa [Finset.card_image_of_injective _ hdir_inj, Finset.card_univ] at hle

lemma card_four_gt_three {n : ℕ} (w : Cell n → Fin 4) {r : ℕ} (h0 : 0 < r) (hr1 : r + 1 < n)
    (h1 : w (⟨r - 1, by omega⟩, 1) = w (⟨r, by omega⟩, 1))
    (h2 : w (⟨r, by omega⟩, 0) = w (⟨r, by omega⟩, 1))
    (h3 : w (⟨r, by omega⟩, 2) = w (⟨r, by omega⟩, 1))
    (h4 : w (⟨r + 1, hr1⟩, 1) = w (⟨r, by omega⟩, 1)) :
    3 < Nat.card {v : Cell n // neighbors (⟨r, by omega⟩, 1) v ∧ w (⟨r, by omega⟩, 1) = w v} := by
  classical
  rw [Nat.card_eq_fintype_card]
  let u : Cell n := (⟨r, by omega⟩, 1)
  let p1 : Cell n := (⟨r - 1, by omega⟩, 1)
  let p2 : Cell n := (⟨r + 1, hr1⟩, 1)
  let p3 : Cell n := (⟨r, by omega⟩, 0)
  let p4 : Cell n := (⟨r, by omega⟩, 2)
  have hp1 : neighbors u p1 ∧ w u = w p1 := ⟨by simp [u, p1, neighbors, Nat.dist]; omega, h1.symm⟩
  have hp2 : neighbors u p2 ∧ w u = w p2 := ⟨by simp [u, p2, neighbors, Nat.dist], h4.symm⟩
  have hp3 : neighbors u p3 ∧ w u = w p3 := ⟨by simp [u, p3, neighbors, Nat.dist], h2.symm⟩
  have hp4 : neighbors u p4 ∧ w u = w p4 := ⟨by simp [u, p4, neighbors, Nat.dist], h3.symm⟩
  let S : Finset {v : Cell n // neighbors u v ∧ w u = w v} :=
    {⟨p1, hp1⟩, ⟨p2, hp2⟩, ⟨p3, hp3⟩, ⟨p4, hp4⟩}
  have hS : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    all_goals simp [p1, p2, p3, p4, Fin.ext_iff]; try omega
  calc 3 < S.card := by omega
    _ ≤ Fintype.card {v : Cell n // neighbors u v ∧ w u = w v} := Finset.card_le_univ S

lemma valid_step_some {n : ℕ} {h : 2 ≤ n} {w : Cell n → Fin 4} (hv : valid h w)
    {r : ℕ} (hr : r < n) (hr1 : r + 1 < n) {st : State} (hinv : StateInv w r hr st) :
    ∃ st', stepState st (rowOf w (r + 1) hr1) = some st' := by
  obtain ⟨hw00, hw02, hwn0, hwn2, hconn, hdeg⟩ := hv
  have hforb_false : (st.forbid && (rowOf w (r + 1) hr1).2.1 == st.r1) = false := by
    by_contra htrue
    rw [Bool.not_eq_false] at htrue
    simp only [Bool.and_eq_true, beq_iff_eq] at htrue
    obtain ⟨h0, hm1, hm0, hm2⟩ := hinv.2.2.2.1.mp htrue.1
    have h4 : w (⟨r + 1, hr1⟩, 1) = w (⟨r, hr⟩, 1) := by simpa [rowOf, hinv.2.1] using htrue.2
    have hlt := card_four_gt_three w h0 hr1 hm1 hm0 hm2 h4
    have hle := hdeg (⟨r, hr⟩, 1)
    omega
  have hupd_some : ∀ c : Fin 4, ∃ sc', updateColor (rowOf w r hr) (rowOf w (r + 1) hr1) (st.getS c) c = some sc' := by
    intro c
    have hc := hinv.2.2.2.2 c
    dsimp [updateColor, rowOf]
    by_cases b0 : w (⟨r + 1, hr1⟩, 0) = c <;>
      by_cases b1 : w (⟨r + 1, hr1⟩, 1) = c <;>
      by_cases b2 : w (⟨r + 1, hr1⟩, 2) = c
    all_goals
      try rw [b0]
      try rw [b1]
      try rw [b2]
      try rw [beq_false_of_ne b0]
      try rw [beq_false_of_ne b1]
      try rw [beq_false_of_ne b2]
      try simp only [beq_self_eq_true, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
        Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, Bool.false_eq_true, eq_self, ↓reduceIte]
    all_goals
      rcases fin4_cases (st.getS c) with hs | hs | hs | hs <;> simp only [hs, ColorInv] at hc ⊢
    -- Eliminate impossible none cases using connectivity of w
    · exact ⟨1, rfl⟩
    · -- s=1, [0,1,2]
      by_cases c0 : w (⟨r, hr⟩, 0) = c <;> by_cases c1 : w (⟨r, hr⟩, 1) = c <;> by_cases c2 : w (⟨r, hr⟩, 2) = c
      all_goals
        (try rw [c0]) <;> (try rw [c1]) <;> (try rw [c2]) <;>
        (try rw [beq_false_of_ne c0]) <;> (try rw [beq_false_of_ne c1]) <;> (try rw [beq_false_of_ne c2]) <;>
        try simp only [beq_self_eq_true, Bool.true_and, Bool.false_and,
          Bool.or_true, Bool.or_false, Bool.false_eq_true, eq_self, ↓reduceIte]
      any_goals exact ⟨1, rfl⟩
      exfalso
      obtain ⟨j, hj⟩ := hc.1
      have hbr := bridge_exists w hr1 (x := (⟨r, hr⟩, j)) (y := (⟨r + 1, hr1⟩, 0)) le_rfl (by dsimp; omega)
        (hconn _ _ (hj.trans b0.symm))
      obtain ⟨jb, hjb1, _⟩ := hbr
      rw [hj] at hjb1
      fin_cases jb <;> contradiction
    · exact ⟨1, rfl⟩
    · exfalso -- s=3, [0,1,2]
      obtain ⟨x, hx, hwx⟩ := hc.2.1
      obtain ⟨jb, hjb1, _⟩ := bridge_exists w hr1 hx (by dsimp; omega) (hconn x (⟨r + 1, hr1⟩, 0) (hwx.trans b0.symm))
      exact hc.1 jb (hjb1.trans hwx)
    · exact ⟨1, rfl⟩
    · -- s=1, [0,1]
      by_cases c0 : w (⟨r, hr⟩, 0) = c <;> by_cases c1 : w (⟨r, hr⟩, 1) = c
      all_goals
        (try rw [c0]) <;> (try rw [c1]) <;>
        (try rw [beq_false_of_ne c0]) <;> (try rw [beq_false_of_ne c1]) <;>
        try simp only [beq_self_eq_true, Bool.true_and, Bool.false_and,
          Bool.or_true, Bool.or_false, Bool.false_eq_true, eq_self, ↓reduceIte]
      any_goals exact ⟨1, rfl⟩
      exfalso
      obtain ⟨j, hj⟩ := hc.1
      obtain ⟨jb, hjb1, hjb2⟩ := bridge_exists w hr1 (x := (⟨r, hr⟩, j)) (y := (⟨r + 1, hr1⟩, 0))
        le_rfl (by dsimp; omega) (hconn _ _ (hj.trans b0.symm))
      rw [hj] at hjb1 hjb2
      fin_cases jb <;> contradiction
    · exfalso -- s=2, [0,1]
      obtain ⟨j, hconnj, hj0, hj1⟩ := exit_from_comp w hr1 le_rfl le_rfl
        (fun h => hc.2.2.2.1 (connLe_symm h))
        (hconn (⟨r, hr⟩, 2) (⟨r, hr⟩, 0) (hc.2.2.1.trans hc.1.symm))
      rw [hc.2.2.1] at hj0 hj1
      have hj2 : j = 2 := by
        fin_cases j
        · exact absurd (by simpa using connLe_symm hconnj) hc.2.2.2.1
        · exact absurd hj0 hc.2.1
        · rfl
      rw [hj2] at hj1
      exact b2 hj1
    · exfalso -- s=3, [0,1]
      obtain ⟨x, hx, hwx⟩ := hc.2.1
      obtain ⟨jb, hjb1, _⟩ := bridge_exists w hr1 hx (by dsimp; omega) (hconn x (⟨r + 1, hr1⟩, 0) (hwx.trans b0.symm))
      exact hc.1 jb (hjb1.trans hwx)
    · exact ⟨2, rfl⟩
    · -- s=1, [0,2]
      by_cases c0 : w (⟨r, hr⟩, 0) = c <;> by_cases c2 : w (⟨r, hr⟩, 2) = c
      all_goals
        (try rw [c0]) <;> (try rw [c2]) <;>
        (try rw [beq_false_of_ne c0]) <;> (try rw [beq_false_of_ne c2]) <;>
        try simp only [beq_self_eq_true, Bool.and_true, Bool.and_false,
          Bool.or_true, Bool.or_false, Bool.false_eq_true, eq_self, ↓reduceIte]
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨2, rfl⟩
      · exfalso
        obtain ⟨j, hj⟩ := hc.1
        obtain ⟨jb, hjb1, hjb2⟩ := bridge_exists w hr1 (x := (⟨r, hr⟩, j)) (y := (⟨r + 1, hr1⟩, 0))
          le_rfl (by dsimp; omega) (hconn _ _ (hj.trans b0.symm))
        rw [hj] at hjb1 hjb2
        fin_cases jb <;> contradiction
    · exact ⟨2, rfl⟩
    · exfalso -- s=3, [0,2]
      obtain ⟨x, hx, hwx⟩ := hc.2.1
      obtain ⟨jb, hjb1, _⟩ := bridge_exists w hr1 hx (by dsimp; omega) (hconn x (⟨r + 1, hr1⟩, 0) (hwx.trans b0.symm))
      exact hc.1 jb (hjb1.trans hwx)
    · exact ⟨1, rfl⟩
    · -- s=1, [0]
      by_cases c0 : w (⟨r, hr⟩, 0) = c
      · exact ⟨1, by simp [c0]⟩
      · exfalso
        obtain ⟨j, hj⟩ := hc.1
        obtain ⟨jb, hjb1, hjb2⟩ := bridge_exists w hr1 (x := (⟨r, hr⟩, j)) (y := (⟨r + 1, hr1⟩, 0))
          le_rfl (by dsimp; omega) (hconn _ _ (hj.trans b0.symm))
        rw [hj] at hjb1 hjb2
        fin_cases jb <;> contradiction
    · exfalso -- s=2, [0]
      obtain ⟨j, hconnj, hj0, hj1⟩ := exit_from_comp w hr1 le_rfl le_rfl
        (fun h => hc.2.2.2.1 (connLe_symm h))
        (hconn (⟨r, hr⟩, 2) (⟨r, hr⟩, 0) (hc.2.2.1.trans hc.1.symm))
      rw [hc.2.2.1] at hj0 hj1
      have hj2 : j = 2 := by
        fin_cases j
        · exact absurd (by simpa using connLe_symm hconnj) hc.2.2.2.1
        · exact absurd hj0 hc.2.1
        · rfl
      rw [hj2] at hj1
      exact b2 hj1
    · exfalso -- s=3, [0]
      obtain ⟨x, hx, hwx⟩ := hc.2.1
      obtain ⟨jb, hjb1, _⟩ := bridge_exists w hr1 hx (by dsimp; omega) (hconn x (⟨r + 1, hr1⟩, 0) (hwx.trans b0.symm))
      exact hc.1 jb (hjb1.trans hwx)
    · exact ⟨1, rfl⟩
    · -- s=1, [1,2]
      by_cases c1 : w (⟨r, hr⟩, 1) = c <;> by_cases c2 : w (⟨r, hr⟩, 2) = c
      all_goals
        (try rw [c1]) <;> (try rw [c2]) <;>
        (try rw [beq_false_of_ne c1]) <;> (try rw [beq_false_of_ne c2]) <;>
        try simp only [beq_self_eq_true, Bool.true_and, Bool.false_and,
          Bool.or_true, Bool.or_false, Bool.false_eq_true, eq_self, ↓reduceIte]
      any_goals exact ⟨1, rfl⟩
      exfalso
      obtain ⟨j, hj⟩ := hc.1
      obtain ⟨jb, hjb1, hjb2⟩ := bridge_exists w hr1 (x := (⟨r, hr⟩, j)) (y := (⟨r + 1, hr1⟩, 1))
        le_rfl (by dsimp; omega) (hconn _ _ (hj.trans b1.symm))
      rw [hj] at hjb1 hjb2
      fin_cases jb <;> contradiction
    · exfalso -- s=2, [1,2]
      obtain ⟨j, hconnj, hj0, hj1⟩ := exit_from_comp w hr1 le_rfl le_rfl hc.2.2.2.1
        (hconn (⟨r, hr⟩, 0) (⟨r, hr⟩, 2) (hc.1.trans hc.2.2.1.symm))
      rw [hc.1] at hj0 hj1
      have hjz : j = 0 := by
        fin_cases j
        · rfl
        · exact absurd hj0 hc.2.1
        · exact absurd hconnj hc.2.2.2.1
      rw [hjz] at hj1
      exact b0 hj1
    · exfalso -- s=3, [1,2]
      obtain ⟨x, hx, hwx⟩ := hc.2.1
      obtain ⟨jb, hjb1, _⟩ := bridge_exists w hr1 hx (by dsimp; omega) (hconn x (⟨r + 1, hr1⟩, 1) (hwx.trans b1.symm))
      exact hc.1 jb (hjb1.trans hwx)
    · exact ⟨1, rfl⟩
    · -- s=1, [1]
      by_cases c1 : w (⟨r, hr⟩, 1) = c
      · exact ⟨1, by simp [c1]⟩
      · exfalso
        obtain ⟨j, hj⟩ := hc.1
        obtain ⟨jb, hjb1, hjb2⟩ := bridge_exists w hr1 (x := (⟨r, hr⟩, j)) (y := (⟨r + 1, hr1⟩, 1))
          le_rfl (by dsimp; omega) (hconn _ _ (hj.trans b1.symm))
        rw [hj] at hjb1 hjb2
        fin_cases jb <;> contradiction
    · exfalso -- s=2, [1]
      obtain ⟨j, hconnj, hj0, hj1⟩ := exit_from_comp w hr1 le_rfl le_rfl hc.2.2.2.1
        (hconn (⟨r, hr⟩, 0) (⟨r, hr⟩, 2) (hc.1.trans hc.2.2.1.symm))
      rw [hc.1] at hj0 hj1
      have hjz : j = 0 := by
        fin_cases j
        · rfl
        · exact absurd hj0 hc.2.1
        · exact absurd hconnj hc.2.2.2.1
      rw [hjz] at hj1
      exact b0 hj1
    · exfalso -- s=3, [1]
      obtain ⟨x, hx, hwx⟩ := hc.2.1
      obtain ⟨jb, hjb1, _⟩ := bridge_exists w hr1 hx (by dsimp; omega) (hconn x (⟨r + 1, hr1⟩, 1) (hwx.trans b1.symm))
      exact hc.1 jb (hjb1.trans hwx)
    · exact ⟨1, rfl⟩
    · -- s=1, [2]
      by_cases c2 : w (⟨r, hr⟩, 2) = c
      · exact ⟨1, by simp [c2]⟩
      · exfalso
        obtain ⟨j, hj⟩ := hc.1
        obtain ⟨jb, hjb1, hjb2⟩ := bridge_exists w hr1 (x := (⟨r, hr⟩, j)) (y := (⟨r + 1, hr1⟩, 2))
          le_rfl (by dsimp; omega) (hconn _ _ (hj.trans b2.symm))
        rw [hj] at hjb1 hjb2
        fin_cases jb <;> contradiction
    · exfalso -- s=2, [2]
      obtain ⟨j, hconnj, hj0, hj1⟩ := exit_from_comp w hr1 le_rfl le_rfl hc.2.2.2.1
        (hconn (⟨r, hr⟩, 0) (⟨r, hr⟩, 2) (hc.1.trans hc.2.2.1.symm))
      rw [hc.1] at hj0 hj1
      have hjz : j = 0 := by
        fin_cases j
        · rfl
        · exact absurd hj0 hc.2.1
        · exact absurd hconnj hc.2.2.2.1
      rw [hjz] at hj1
      exact b0 hj1
    · exfalso -- s=3, [2]
      obtain ⟨x, hx, hwx⟩ := hc.2.1
      obtain ⟨jb, hjb1, _⟩ := bridge_exists w hr1 hx (by dsimp; omega) (hconn x (⟨r + 1, hr1⟩, 2) (hwx.trans b2.symm))
      exact hc.1 jb (hjb1.trans hwx)
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exfalso -- s=2, no c in r+1
      have hnot : ¬ ConnLe w r (⟨r, hr⟩, 0) (⟨r, hr⟩, 2) := hc.2.2.2.1
      have hp := hconn (⟨r, hr⟩, 0) (⟨r, hr⟩, 2) (hc.1.trans hc.2.2.1.symm)
      obtain ⟨j, -, -, hj1⟩ := exit_from_comp w hr1 le_rfl le_rfl hnot hp
      rw [hc.1] at hj1
      fin_cases j
      · exact b0 hj1
      · exact b1 hj1
      · exact b2 hj1
    · exact ⟨3, rfl⟩
  obtain ⟨s0, hs0⟩ := hupd_some 0
  obtain ⟨s1, hs1⟩ := hupd_some 1
  obtain ⟨s2, hs2⟩ := hupd_some 2
  obtain ⟨s3, hs3⟩ := hupd_some 3
  have hrow_eq : (st.r0, st.r1, st.r2) = rowOf w r hr := by
    simp only [rowOf, hinv.1, hinv.2.1, hinv.2.2.1]
  have hs2_ne3 : s2 ≠ 3 := by
    intro hs23
    have hinv2 := updateColor_step w hr hr1 2 (st.getS 2) s2 (hinv.2.2.2.2 2) hs2
    rw [hs23] at hinv2
    obtain ⟨hno, ⟨x, hx, hwx⟩, _⟩ := hinv2
    have hle : r + 1 ≤ n - 1 := by omega
    obtain ⟨z, hzr, -, hwz⟩ := walk_hits_row w (r := r + 1) hx hle (hconn x (⟨n - 1, by omega⟩, 0) (hwx.trans hwn0.symm))
    have hz_eq : z = (⟨r + 1, hr1⟩, z.2) := Prod.ext (Fin.ext hzr) rfl
    exact hno z.2 (hz_eq ▸ hwz.trans hwx)
  have hs3_ne3 : s3 ≠ 3 := by
    intro hs33
    have hinv3 := updateColor_step w hr hr1 3 (st.getS 3) s3 (hinv.2.2.2.2 3) hs3
    rw [hs33] at hinv3
    obtain ⟨hno, ⟨x, hx, hwx⟩, _⟩ := hinv3
    have hle : r + 1 ≤ n - 1 := by omega
    obtain ⟨z, hzr, -, hwz⟩ := walk_hits_row w (r := r + 1) hx hle (hconn x (⟨n - 1, by omega⟩, 2) (hwx.trans hwn2.symm))
    have hz_eq : z = (⟨r + 1, hr1⟩, z.2) := Prod.ext (Fin.ext hzr) rfl
    exact hno z.2 (hz_eq ▸ hwz.trans hwx)
  dsimp [stepState]
  rw [hforb_false, hrow_eq]
  simp only [State.getS] at hs0 hs1 hs2 hs3
  simp only [Bool.false_eq_true, ↓reduceIte, hs0, hs1, hs2, hs3, Option.bind_some,
    beq_false_of_ne hs2_ne3, beq_false_of_ne hs3_ne3, Bool.or_self]
  exact ⟨_, rfl⟩

lemma runPrefix_inv {n : ℕ} (w : Cell n → Fin 4) :
    ∀ (r : ℕ) (hr : r < n) {st : State},
      runRowsAux r (rowVec w r hr) = some st → StateInv w r hr st
  | 0, hr, st, hrun => by
    simp [runRowsAux, rowVec, rowOf] at hrun
    rcases hrun with ⟨⟨hw0, hw2⟩, rfl⟩
    exact stateInv_zero w hr hw0 hw2
  | r + 1, hr, st', hrun => by
    rw [runRowsAux_rowVec_succ] at hrun
    obtain ⟨st, hpre, hstep⟩ := Option.bind_eq_some_iff.mp hrun
    exact stateInv_step w (by omega) hr (runPrefix_inv w r (by omega) hpre) hstep

lemma valid_iff_accept {n : ℕ} (h : 2 ≤ n) (w : Cell n → Fin 4) :
    valid h w ↔
      w (⟨n - 1, by omega⟩, 0) = 2 ∧ w (⟨n - 1, by omega⟩, 2) = 3 ∧
        (runRowsAux (n - 1) (rowVec w (n - 1) (by omega))).isSome := by
  constructor
  · intro hv
    have hv' := hv
    obtain ⟨hw00, hw02, hwn0, hwn2, -, -⟩ := hv'
    refine ⟨hwn0, hwn2, ?_⟩
    have hrun : ∀ k (hk : k < n), ∃ st, runRowsAux k (rowVec w k hk) = some st := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨initState (w (⟨0, hk⟩, 1)), ?_⟩
        simp [runRowsAux, rowVec, rowOf, hw00, hw02]
      | succ k ih =>
        obtain ⟨st, hst⟩ := ih (by omega)
        have hinv := runPrefix_inv w k (by omega) hst
        obtain ⟨st', hst'⟩ := valid_step_some hv (by omega) hk hinv
        refine ⟨st', ?_⟩
        rw [runRowsAux_rowVec_succ, hst, Option.bind_some, hst']
    obtain ⟨st, hst⟩ := hrun (n - 1) (by omega)
    simp [hst]
  · rintro ⟨hwn0, hwn2, hsome⟩
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hsome
    have hinv := runPrefix_inv w (n - 1) (by omega) hst
    have h00_02 : w (⟨0, by omega⟩, 0) = 0 ∧ w (⟨0, by omega⟩, 2) = 1 := by
      have hpre : ∀ k (hk : k < n), (runRowsAux k (rowVec w k hk)).isSome →
          w (⟨0, by omega⟩, 0) = 0 ∧ w (⟨0, by omega⟩, 2) = 1 := by
        intro k hk hsk
        induction k with
        | zero =>
          dsimp [runRowsAux, rowVec, rowOf] at hsk
          split_ifs at hsk with h02
          · simpa [Bool.and_eq_true, beq_iff_eq] using h02
          · simp_all
        | succ k ih =>
          rw [runRowsAux_rowVec_succ] at hsk
          obtain ⟨st1, hst1⟩ := Option.isSome_iff_exists.mp hsk
          obtain ⟨st0, hst0, -⟩ := Option.bind_eq_some_iff.mp hst1
          exact ih (by omega) (by simp [hst0])
      exact hpre (n - 1) (by omega) hsome
    have hno4 : ∀ r : ℕ, 0 < r → (hr1 : r + 1 < n) → ¬ (w (⟨r - 1, by omega⟩, 1) = w (⟨r, by omega⟩, 1) ∧
        w (⟨r, by omega⟩, 0) = w (⟨r, by omega⟩, 1) ∧ w (⟨r, by omega⟩, 2) = w (⟨r, by omega⟩, 1) ∧
        w (⟨r + 1, hr1⟩, 1) = w (⟨r, by omega⟩, 1)) := by
      intro r hr0 hr1 ⟨hm1, hm0, hm2, hm4⟩
      have hpull : ∀ m k (hm : m < n) (hk : k < n), k ≤ m →
          (runRowsAux m (rowVec w m hm)).isSome → (runRowsAux k (rowVec w k hk)).isSome := by
        intro m
        induction m with
        | zero =>
          intro k hm hk hkm hsm
          obtain rfl : k = 0 := by omega
          exact hsm
        | succ m ihm =>
          intro k hm hk hkm hsm
          by_cases heq : k = m + 1
          · subst heq; exact hsm
          · rw [runRowsAux_rowVec_succ] at hsm
            obtain ⟨stm1, hstm1⟩ := Option.isSome_iff_exists.mp hsm
            obtain ⟨stm, hstm, -⟩ := Option.bind_eq_some_iff.mp hstm1
            exact ihm k (by omega) hk (by omega) (by simp [hstm])
      have hsr1 := hpull (n - 1) (r + 1) (by omega) hr1 (by omega) hsome
      obtain ⟨st1, hst1⟩ := Option.isSome_iff_exists.mp hsr1
      rw [runRowsAux_rowVec_succ] at hst1
      obtain ⟨st0, hst0, hstep⟩ := Option.bind_eq_some_iff.mp hst1
      have hinv0 := runPrefix_inv w r (by omega) hst0
      have hfb : st0.forbid = true := hinv0.2.2.2.1.mpr ⟨hr0, hm1, hm0, hm2⟩
      have hmid : (rowOf w (r + 1) hr1).2.1 = st0.r1 := by
        simpa [rowOf, hinv0.2.1] using hm4
      dsimp [stepState] at hstep
      simp [hfb, hmid] at hstep
    refine ⟨h00_02.1, h00_02.2, hwn0, hwn2, ?_, deg_le_three_of_no_four w hno4⟩
    intro u v huv
    set c := w u
    have hc := hinv.2.2.2.2 c
    rcases fin4_cases (st.getS c) with hsc | hsc | hsc | hsc <;> simp only [hsc, ColorInv] at hc
    · exact absurd rfl (hc u (by have := u.1.isLt; omega))
    · exact connLe_to_full (hc.2 u v (by have := u.1.isLt; omega) (by have := v.1.isLt; omega) rfl huv.symm)
    · exfalso
      have h2 := hc.2.2.1
      have hc2 : c = 2 := by rw [← hc.1, hwn0]
      have hc3 : c = 3 := by rw [← h2, hwn2]
      exact absurd (hc2.symm.trans hc3) (by decide)
    · exact connLe_to_full (hc.2.2 u v (by have := u.1.isLt; omega) (by have := v.1.isLt; omega) rfl huv.symm)

end Equivalence

/-! ### Counting via the 66-state automaton and Krylov recurrence -/

section Counting

lemma checkRow_step_some (i : Fin 66) (r : Row) (s' : State)
    (hstep : stepState (reachFun i) r = some s') : (toIdx s').isSome = true := by
  have hi := List.all_eq_true.mp checkRow_ok i (List.mem_finRange i)
  dsimp [checkRow] at hi
  rw [Bool.and_eq_true] at hi
  have hr : r ∈ allRows := by
    have : ∀ x : Row, x ∈ allRows := by decide
    exact this r
  have h1 := List.all_eq_true.mp hi.1 r hr
  simpa [hstep] using h1

lemma outEdges_eq_filterMap (i : Fin 66) :
    outEdges i = allRows.filterMap (fun r => (stepState (reachFun i) r).bind toIdx) := by
  have hi := List.all_eq_true.mp checkRow_ok i (List.mem_finRange i)
  dsimp [checkRow] at hi
  rw [Bool.and_eq_true] at hi
  exact (beq_iff_eq.mp hi.2).symm

lemma allRows_nodup : allRows.Nodup := by decide
lemma allRows_mem : ∀ r : Row, r ∈ allRows := by decide

lemma count_filterMap_eq {α β : Type} [DecidableEq β] (f : α → Option β) (j : β) :
    ∀ l : List α, (l.filterMap f).count j = (l.filter (fun a => f a == some j)).length
  | [] => by simp
  | a :: as => by
    simp only [List.filterMap_cons, List.filter_cons]
    cases h : f a with
    | none => simp [h, count_filterMap_eq f j as]
    | some b =>
      by_cases hb : b = j
      · subst hb
        simp [h, List.count_cons, count_filterMap_eq f b as]
      · simp [h, List.count_cons, hb, Ne.symm hb, count_filterMap_eq f j as]

lemma length_filter_allRows_eq_card (p : Row → Bool) :
    (allRows.filter p).length = Fintype.card { r : Row // p r = true } := by
  have hnd : (allRows.filter p).Nodup := allRows_nodup.filter p
  rw [← List.toFinset_card_of_nodup hnd]
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine ⟨fun ⟨x, hx⟩ => ⟨x, (List.mem_filter.mp (List.mem_toFinset.mp hx)).2⟩,
    fun ⟨x, hx⟩ => ⟨x, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨allRows_mem x, hx⟩)⟩,
    fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

lemma count_outEdges_eq_card (i j : Fin 66) :
    (outEdges i).count j = Fintype.card { r : Row // (stepState (reachFun i) r).bind toIdx = some j } := by
  rw [outEdges_eq_filterMap, count_filterMap_eq]
  simpa [beq_iff_eq] using length_filter_allRows_eq_card (fun r => (stepState (reachFun i) r).bind toIdx == some j)

lemma foldl_add_init {α : Type} (f : α → ℤ) :
    ∀ (l : List α) (acc : ℤ), l.foldl (fun a x => a + f x) acc = acc + l.foldl (fun a x => a + f x) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_init f xs (acc + f x), foldl_add_init f xs (f x)]
    ring

lemma find?_none_of_not_mem {l : List (Fin 66 × ℤ)} {i : Fin 66}
    (h : i ∉ l.map Prod.fst) : l.find? (fun p => p.1 == i) = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.find?_cons, beq_iff_eq, beq_false_of_ne (Ne.symm h.1)]
    exact ih h.2

lemma foldl_inEdges_eq_sum (v : Fin 66 → ℤ) :
    ∀ (l : List (Fin 66 × ℤ)), (l.map Prod.fst).Nodup →
      l.foldl (fun acc p => acc + p.2 * v p.1) 0 =
        ∑ i : Fin 66, (match l.find? (fun p => p.1 == i) with | none => 0 | some p => p.2) * v i
  | [], _ => by simp
  | p :: ps, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_init (fun q => q.2 * v q.1) ps (p.2 * v p.1), foldl_inEdges_eq_sum v ps hnd.2]
    have hsplit : ∑ i : Fin 66, (match (p :: ps).find? (fun q => q.1 == i) with | none => 0 | some q => q.2) * v i =
        p.2 * v p.1 + ∑ i : Fin 66, (match ps.find? (fun q => q.1 == i) with | none => 0 | some q => q.2) * v i := by
      have hterm : ∀ i : Fin 66,
          (match (p :: ps).find? (fun q => q.1 == i) with | none => 0 | some q => q.2) * v i =
          (if i = p.1 then p.2 * v p.1 else 0) +
          (match ps.find? (fun q => q.1 == i) with | none => 0 | some q => q.2) * v i := by
        intro i
        by_cases hi : i = p.1
        · subst hi
          simp [find?_none_of_not_mem hnd.1]
        · simp [List.find?_cons, beq_false_of_ne (Ne.symm hi), hi]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hsplit.symm

lemma stepVec_eq_stepMath (v : Fin 66 → ℤ) (j : Fin 66) :
    stepVec v j = ∑ i : Fin 66, v i * ((outEdges i).count j : ℤ) := by
  have hnd : ((inEdges j).map Prod.fst).Nodup := by
    have := List.all_eq_true.mp inEdges_nodup j (List.mem_finRange j)
    simpa using this
  dsimp [stepVec]
  rw [foldl_inEdges_eq_sum v (inEdges j) hnd]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have heq : inWeight i j = ((outEdges i).count j : ℤ) := by
    have h1 := List.all_eq_true.mp inWeight_eq j (List.mem_finRange j)
    have h2 := List.all_eq_true.mp h1 i (List.mem_finRange i)
    exact beq_iff_eq.mp h2
  dsimp [inWeight] at heq
  rw [heq, mul_comm]



def runRowsIdx : ∀ k : ℕ, (Fin (k + 1) → Row) → Option (Fin 66)
  | 0, rs => if (rs 0).1 == 0 && (rs 0).2.2 == 1 then toIdx (initState (rs 0).2.1) else none
  | k + 1, rs => (runRowsIdx k (Fin.init rs)).bind (fun i => (stepState (reachFun i) (rs (Fin.last (k + 1)))).bind toIdx)

lemma runRowsAux_toIdx_isSome : ∀ (k : ℕ) (rs : Fin (k + 1) → Row) {st : State},
    runRowsAux k rs = some st → (toIdx st).isSome = true
  | 0, rs, st, h => by
    dsimp [runRowsAux] at h
    split_ifs at h
    simp only [Option.some.injEq] at h
    subst h
    exact init_ok _
  | k + 1, rs, st', h => by
    dsimp [runRowsAux] at h
    obtain ⟨st, hst, hstep⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (runRowsAux_toIdx_isSome k (Fin.init rs) hst)
    have hreach := toIdx_sound hi
    rw [← hreach] at hstep
    exact checkRow_step_some i _ st' hstep

lemma runRowsAux_bind_toIdx : ∀ (k : ℕ) (rs : Fin (k + 1) → Row),
    (runRowsAux k rs).bind toIdx = runRowsIdx k rs
  | 0, rs => by
    dsimp [runRowsAux, runRowsIdx]
    split_ifs
    · simp only [Option.bind_some]
    · rfl
  | k + 1, rs => by
    dsimp [runRowsAux, runRowsIdx]
    have ih := runRowsAux_bind_toIdx k (Fin.init rs)
    cases h : runRowsAux k (Fin.init rs) with
    | none => simp [h] at ih; simp [← ih]
    | some st =>
      simp only [h, Option.bind_some] at ih
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (runRowsAux_toIdx_isSome k (Fin.init rs) h)
      have hreach := toIdx_sound hi
      simp only [← ih, hi, Option.bind_some, hreach]

lemma runRowsAux_isSome_iff_idx (k : ℕ) (rs : Fin (k + 1) → Row) :
    (runRowsAux k rs).isSome ↔ (runRowsIdx k rs).isSome := by
  induction k with
  | zero =>
    dsimp [runRowsAux, runRowsIdx]
    split_ifs with h02
    · simp [init_ok]
    · simp
  | succ k ih =>
    dsimp [runRowsAux, runRowsIdx]
    cases h : runRowsAux k (Fin.init rs) with
    | none =>
      have hnone : runRowsIdx k (Fin.init rs) = none := by
        have := runRowsAux_bind_toIdx k (Fin.init rs)
        simpa [h] using this.symm
      simp [hnone]
    | some st =>
      have hidx : ∃ i, runRowsIdx k (Fin.init rs) = some i := by
        have := runRowsAux_bind_toIdx k (Fin.init rs)
        rcases Option.isSome_iff_exists.mp ((ih (Fin.init rs)).mp (by simp [h])) with ⟨i, hi⟩
        exact ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hidx
      have heq_st : reachFun i = st := by
        have := runRowsAux_bind_toIdx k (Fin.init rs)
        rw [h, hi] at this
        exact toIdx_sound this
      rw [hi, ← heq_st]
      simp only [Option.bind_some]
      cases hs : stepState (reachFun i) (rs (Fin.last (k + 1))) with
      | none => simp
      | some s' => simp [checkRow_step_some i _ s' hs]

def vecNat (m : ℕ) (i : Fin 66) : ℕ :=
  Fintype.card { rs : Fin (m + 1) → Row // runRowsIdx m rs = some i }

def vecSeq : ℕ → Fin 66 → ℤ
  | 0 => litV0
  | k + 1 => stepVec (vecSeq k)

lemma vecNat_zero (i : Fin 66) : (vecNat 0 i : ℤ) = vecSeq 0 i := by
  dsimp [vecNat, vecSeq]
  have heq : litV0 i = if i == 2 || i == 6 || i == 11 || i == 16 then 1 else 0 := hV0 i
  rw [heq]
  have e : { rs : Fin 1 → Row // runRowsIdx 0 rs = some i } ≃
      { b : Fin 4 // toIdx (initState b) = some i } :=
    { toFun := fun ⟨rs, hrs⟩ => ⟨(rs 0).2.1, by
        dsimp [runRowsIdx] at hrs
        split_ifs at hrs
        exact hrs⟩
      invFun := fun ⟨b, hb⟩ => ⟨fun _ => (0, b, 1), by simpa [runRowsIdx] using hb⟩
      left_inv := fun ⟨rs, hrs⟩ => by
        dsimp [runRowsIdx] at hrs
        split_ifs at hrs with h02
        simp only [Bool.and_eq_true, beq_iff_eq] at h02
        apply Subtype.ext
        funext x
        have hx0 : x = 0 := Subsingleton.elim x 0
        rw [hx0]
        ext <;> simp [h02.1, h02.2]
      right_inv := fun ⟨b, hb⟩ => rfl }
  rw [Fintype.card_congr e]
  have hdec : ∀ j : Fin 66,
      (Fintype.card { b : Fin 4 // toIdx (initState b) = some j } : ℤ) =
      if j == 2 || j == 6 || j == 11 || j == 16 then 1 else 0 := by
    intro j
    have hcard_list : Fintype.card { b : Fin 4 // toIdx (initState b) = some j } =
        ((List.finRange 4).filter (fun b => toIdx (initState b) == some j)).length := by
      have hnd : ((List.finRange 4).filter (fun b => toIdx (initState b) == some j)).Nodup :=
        (List.nodup_finRange 4).filter _
      rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun ⟨b, hb⟩ => ⟨b, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange b, by simpa [beq_iff_eq] using hb⟩)⟩,
        fun ⟨b, hb⟩ => ⟨b, by simpa [beq_iff_eq] using (List.mem_filter.mp (List.mem_toFinset.mp hb)).2⟩,
        fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [hcard_list]
    have hfin : ∀ k : Fin 66, (((List.finRange 4).filter (fun b => toIdx (initState b) == some k)).length : ℤ) =
        if k == 2 || k == 6 || k == 11 || k == 16 then 1 else 0 := by decide
    exact hfin j
  exact hdec i

lemma vecNat_eq_vecSeq : ∀ (m : ℕ) (i : Fin 66), (vecNat m i : ℤ) = vecSeq m i
  | 0, i => vecNat_zero i
  | m + 1, j => by
    dsimp [vecNat, vecSeq]
    rw [stepVec_eq_stepMath]
    have e1 : { rs : Fin (m + 2) → Row // runRowsIdx (m + 1) rs = some j } ≃
        Σ i : Fin 66, { rs₀ : Fin (m + 1) → Row // runRowsIdx m rs₀ = some i } ×
          { r : Row // (stepState (reachFun i) r).bind toIdx = some j } :=
      { toFun := fun ⟨rs, hrs⟩ =>
          let i := (runRowsIdx m (Fin.init rs)).get (by
            dsimp [runRowsIdx] at hrs
            cases h : runRowsIdx m (Fin.init rs) <;> simp_all)
          ⟨i, ⟨Fin.init rs, by simp [i]⟩, ⟨rs (Fin.last (m + 1)), by
            dsimp [runRowsIdx] at hrs
            have hi : runRowsIdx m (Fin.init rs) = some i := by simp [i]
            simpa [hi] using hrs⟩⟩
        invFun := fun ⟨i, ⟨rs₀, hrs₀⟩, ⟨r, hr⟩⟩ =>
          ⟨Fin.snoc rs₀ r, by
            dsimp [runRowsIdx]
            rw [Fin.init_snoc, hrs₀, Fin.snoc_last]
            simpa using hr⟩
        left_inv := fun ⟨rs, hrs⟩ => by
          apply Subtype.ext
          exact Fin.snoc_init_self rs
        right_inv := fun ⟨i, ⟨rs₀, hrs₀⟩, ⟨r, hr⟩⟩ => by
          have hinit : Fin.init (Fin.snoc (α := fun _ => Row) rs₀ r) = rs₀ := by simp [Fin.init_snoc]
          have hlast : Fin.snoc (α := fun _ => Row) rs₀ r (Fin.last (m + 1)) = r := by simp [Fin.snoc_last]
          have hi : (runRowsIdx m (Fin.init (Fin.snoc (α := fun _ => Row) rs₀ r))).get (by
              rw [hinit, hrs₀]; rfl) = i := by
            simp [hinit, hrs₀]
          have hpair : ∀ {a b : Fin 66} (ha : a = b)
              {x : { rs₀ // runRowsIdx m rs₀ = some a }} {y : { rs₀ // runRowsIdx m rs₀ = some b }}
              {u : { r // (stepState (reachFun a) r).bind toIdx = some j }}
              {v : { r // (stepState (reachFun b) r).bind toIdx = some j }},
              x.1 = y.1 → u.1 = v.1 →
                (⟨a, x, u⟩ : Σ k : Fin 66, { rs₀ // runRowsIdx m rs₀ = some k } ×
                  { r // (stepState (reachFun k) r).bind toIdx = some j }) = ⟨b, y, v⟩ := by
            rintro a b rfl ⟨x, hx⟩ ⟨y, hy⟩ ⟨u, hu⟩ ⟨v, hv⟩ hxy huv
            dsimp at hxy huv
            subst hxy; subst huv; rfl
          exact hpair hi hinit hlast }
    rw [Fintype.card_congr e1, Fintype.card_sigma]
    simp only [Fintype.card_prod, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change (vecNat m i : ℤ) * ↑(Fintype.card { r // (stepState (reachFun i) r).bind toIdx = some j }) = _
    rw [vecNat_eq_vecSeq m i, ← count_outEdges_eq_card i j]

lemma option_some_get_eq {α : Type*} (o : Option α) (h : o.isSome = true) :
    o = some (o.get h) := by
  cases o with
  | none => simp at h
  | some _ => rfl

lemma a_eq_dotW (m : ℕ) : (a (m + 2) : ℤ) = dotW (vecSeq m) := by
  have hm : 2 ≤ m + 2 := by omega
  have ha : a (m + 2) = Nat.card { w : Cell (m + 2) → Fin 4 // valid hm w } := by
    dsimp [a]
  rw [ha]
  classical
  rw [Nat.card_eq_fintype_card]
  dsimp [dotW]
  let equivCellRow : (Cell (m + 2) → Fin 4) ≃ (Fin (m + 2) → Row) :=
    { toFun := fun w r => (w (r, 0), w (r, 1), w (r, 2))
      invFun := fun rs c => Row.get (rs c.1) c.2
      left_inv := fun w => funext fun ⟨r, j⟩ => by fin_cases j <;> rfl
      right_inv := fun rs => funext fun r => by ext <;> rfl }
  have e : { w : Cell (m + 2) → Fin 4 // valid hm w } ≃
      Σ i : Fin 66, { rs₀ : Fin (m + 1) → Row // runRowsIdx m rs₀ = some i } ×
        { b : Fin 4 // (stepState (reachFun i) (2, b, 3)).isSome = true } :=
    { toFun := fun ⟨w, hw⟩ =>
        have hacc := (valid_iff_accept hm w).mp hw
        have hidx : (runRowsIdx (m + 1) (rowVec w (m + 1) (by omega))).isSome :=
          (runRowsAux_isSome_iff_idx (m + 1) (rowVec w (m + 1) (by omega))).mp hacc.2.2
        have hinit : Fin.init (rowVec w (m + 1) (by omega)) = rowVec w m (by omega) := rfl
        have hlast : rowVec w (m + 1) (by omega) (Fin.last (m + 1)) = (2, w (⟨m + 1, by omega⟩, 1), 3) := by
          dsimp [rowVec, rowOf]
          exact Prod.ext hacc.1 (Prod.ext rfl hacc.2.1)
        have hm_isSome : (runRowsIdx m (rowVec w m (by omega))).isSome = true := by
          dsimp [runRowsIdx] at hidx
          rw [hinit] at hidx
          cases h : runRowsIdx m (rowVec w m (by omega)) with
          | none => simp [h] at hidx
          | some _ => rfl
        let i : Fin 66 := (runRowsIdx m (rowVec w m (by omega))).get hm_isSome
        have hi : runRowsIdx m (rowVec w m (by omega)) = some i :=
          option_some_get_eq _ hm_isSome
        have hsome : (stepState (reachFun i) (2, w (⟨m + 1, by omega⟩, 1), 3)).isSome = true := by
          dsimp [runRowsIdx] at hidx
          rw [hinit, hlast, hi, Option.bind_some] at hidx
          cases hs : stepState (reachFun i) (2, w (⟨m + 1, by omega⟩, 1), 3) <;> simp_all
        ⟨i, ⟨rowVec w m (by omega), hi⟩, ⟨w (⟨m + 1, by omega⟩, 1), hsome⟩⟩
      invFun := fun ⟨i, ⟨rs₀, hrs₀⟩, ⟨b, hb⟩⟩ =>
        let rs : Fin (m + 2) → Row := Fin.snoc (α := fun _ => Row) rs₀ ((2 : Fin 4), b, (3 : Fin 4))
        let w : Cell (m + 2) → Fin 4 := fun c => Row.get (rs c.1) c.2
        ⟨w, (valid_iff_accept hm w).mpr (by
          have hrowv : rowVec w (m + 1) (by omega) = rs := by
            funext r
            dsimp [rowVec, rowOf, w]
            exact Prod.ext rfl (Prod.ext rfl rfl)
          have h1 : w (⟨m + 2 - 1, by omega⟩, 0) = 2 := by
            change (rs (Fin.last (m + 1))).1 = 2
            simp [rs]
          have h2 : w (⟨m + 2 - 1, by omega⟩, 2) = 3 := by
            change (rs (Fin.last (m + 1))).2.2 = 3
            simp [rs]
          refine ⟨h1, h2, ?_⟩
          change (runRowsAux (m + 1) (rowVec w (m + 1) (by omega))).isSome = true
          rw [hrowv, runRowsAux_isSome_iff_idx]
          dsimp [runRowsIdx, rs]
          rw [Fin.init_snoc, hrs₀, Fin.snoc_last, Option.bind_some]
          obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hb
          rw [hs', Option.bind_some]
          exact checkRow_step_some i (2, b, 3) s' hs')⟩
      left_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext
        funext ⟨r, j⟩
        have hacc := (valid_iff_accept hm w).mp hw
        change Row.get (Fin.snoc (α := fun _ => Row) (rowVec w m (by omega))
          ((2 : Fin 4), w (⟨m + 1, by omega⟩, 1), (3 : Fin 4)) r) j = w (r, j)
        by_cases hrm : r.1 < m + 1
        · have hr_eq : r = Fin.castSucc ⟨r.1, hrm⟩ := Fin.ext rfl
          rw [hr_eq, Fin.snoc_castSucc]
          fin_cases j <;> rfl
        · have hr_eq : r = Fin.last (m + 1) := Fin.ext (by dsimp [Fin.last]; have := r.isLt; omega)
          rw [hr_eq, Fin.snoc_last]
          fin_cases j
          · exact hacc.1.symm
          · rfl
          · exact hacc.2.1.symm
      right_inv := fun ⟨i, ⟨rs₀, hrs₀⟩, ⟨b, hb⟩⟩ => by
        let rs : Fin (m + 2) → Row := Fin.snoc (α := fun _ => Row) rs₀ ((2 : Fin 4), b, (3 : Fin 4))
        let w : Cell (m + 2) → Fin 4 := fun c => Row.get (rs c.1) c.2
        have hrowm : rowVec w m (by omega) = rs₀ := by
          funext r
          dsimp [rowVec, rowOf, w, rs]
          have : Fin.snoc (α := fun _ => Row) rs₀ ((2 : Fin 4), b, (3 : Fin 4)) ⟨r.1, by omega⟩ = rs₀ r := by
            have heq : (⟨r.1, by omega⟩ : Fin (m + 2)) = Fin.castSucc r := Fin.ext rfl
            rw [heq, Fin.snoc_castSucc]
          rw [this]
          exact Prod.ext rfl (Prod.ext rfl rfl)
        have hw1 : w (⟨m + 1, by omega⟩, 1) = b := by
          dsimp [w, rs]
          have heq : (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext rfl
          rw [heq, Fin.snoc_last]
          rfl
        have hi_eq : ∀ h : (runRowsIdx m (rowVec w m (by omega))).isSome = true,
            (runRowsIdx m (rowVec w m (by omega))).get h = i := by
          intro h
          simp [hrowm, hrs₀]
        have hpair : ∀ {a b' : Fin 66} (ha : a = b')
            {x : { rs₀ // runRowsIdx m rs₀ = some a }} {y : { rs₀ // runRowsIdx m rs₀ = some b' }}
            {u : { c : Fin 4 // (stepState (reachFun a) (2, c, 3)).isSome = true }}
            {v : { c : Fin 4 // (stepState (reachFun b') (2, c, 3)).isSome = true }},
            x.1 = y.1 → u.1 = v.1 →
              (⟨a, x, u⟩ : Σ k : Fin 66, { rs₀ // runRowsIdx m rs₀ = some k } ×
                { c : Fin 4 // (stepState (reachFun k) (2, c, 3)).isSome = true }) = ⟨b', y, v⟩ := by
          rintro a b' rfl ⟨x, hx⟩ ⟨y, hy⟩ ⟨u, hu⟩ ⟨v, hv⟩ hxy huv
          dsimp at hxy huv
          subst hxy; subst huv; rfl
        exact hpair (hi_eq _) hrowm hw1 }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_prod, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (vecNat m i : ℤ) * ↑(Fintype.card { b : Fin 4 // (stepState (reachFun i) (2, b, 3)).isSome = true }) = _
  rw [vecNat_eq_vecSeq m i]
  congr 1
  rw [outWeight_ok i]
  congr 1
  have hnd : ((List.finRange 4).filter (fun b => (stepState (reachFun i) (2, b, 3)).isSome)).Nodup :=
    (List.nodup_finRange 4).filter _
  rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe]
  exact Fintype.card_congr ⟨fun ⟨b, hb⟩ => ⟨b, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange b, hb⟩)⟩,
    fun ⟨b, hb⟩ => ⟨b, (List.mem_filter.mp (List.mem_toFinset.mp hb)).2⟩,
    fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

lemma vecSeq_lit :
    vecSeq 0 = litV0 ∧ vecSeq 1 = litV1 ∧ vecSeq 2 = litV2 ∧ vecSeq 3 = litV3 ∧
    vecSeq 4 = litV4 ∧ vecSeq 5 = litV5 ∧ vecSeq 6 = litV6 ∧ vecSeq 7 = litV7 ∧
    vecSeq 8 = litV8 ∧ vecSeq 9 = litV9 ∧ vecSeq 10 = litV10 := by
  decide +kernel


lemma stepVec_comb (a1 a2 a3 a4 a5 a6 a7 a8 : ℤ) (v1 v2 v3 v4 v5 v6 v7 v8 : Fin 66 → ℤ) :
    ∀ j, stepVec (fun i => a1 * v1 i + a2 * v2 i + a3 * v3 i + a4 * v4 i +
        a5 * v5 i + a6 * v6 i + a7 * v7 i + a8 * v8 i) j =
      a1 * stepVec v1 j + a2 * stepVec v2 j + a3 * stepVec v3 j + a4 * stepVec v4 j +
      a5 * stepVec v5 j + a6 * stepVec v6 j + a7 * stepVec v7 j + a8 * stepVec v8 j := by
  intro j
  simp only [stepVec_eq_stepMath, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]


lemma vecSeq_rec (k : ℕ) (i : Fin 66) :
    vecSeq (k + 10) i =
      11 * vecSeq (k + 9) i - 52 * vecSeq (k + 8) i + 138 * vecSeq (k + 7) i -
      225 * vecSeq (k + 6) i + 231 * vecSeq (k + 5) i - 146 * vecSeq (k + 4) i +
      52 * vecSeq (k + 3) i - 8 * vecSeq (k + 2) i := by
  induction k generalizing i with
  | zero =>
    obtain ⟨_, _, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := vecSeq_lit
    simpa [h2, h3, h4, h5, h6, h7, h8, h9, h10] using krylov_dep i
  | succ k ih =>
    have hfn : vecSeq (k + 10) = fun j =>
        11 * vecSeq (k + 9) j + (-52) * vecSeq (k + 8) j + 138 * vecSeq (k + 7) j +
        (-225) * vecSeq (k + 6) j + 231 * vecSeq (k + 5) j + (-146) * vecSeq (k + 4) j +
        52 * vecSeq (k + 3) j + (-8) * vecSeq (k + 2) j := by
      funext j
      have := ih j
      linarith
    change stepVec (vecSeq (k + 10)) i = _
    rw [hfn, stepVec_comb]
    have hstep : ∀ m, stepVec (vecSeq m) = vecSeq (m + 1) := fun _ => rfl
    simp only [hstep]
    have h10 := ih i
    have h9 : k + 1 + 8 = k + 9 := by omega
    have h8 : k + 1 + 7 = k + 8 := by omega
    have h7 : k + 1 + 6 = k + 7 := by omega
    have h6 : k + 1 + 5 = k + 6 := by omega
    have h5 : k + 1 + 4 = k + 5 := by omega
    have h4 : k + 1 + 3 = k + 4 := by omega
    have h3 : k + 1 + 2 = k + 3 := by omega
    rw [h9, h8, h7, h6, h5, h4, h3]
    linarith

lemma dotW_rec (k : ℕ) :
    dotW (vecSeq (k + 10)) =
      11 * dotW (vecSeq (k + 9)) - 52 * dotW (vecSeq (k + 8)) + 138 * dotW (vecSeq (k + 7)) -
      225 * dotW (vecSeq (k + 6)) + 231 * dotW (vecSeq (k + 5)) - 146 * dotW (vecSeq (k + 4)) +
      52 * dotW (vecSeq (k + 3)) - 8 * dotW (vecSeq (k + 2)) := by
  dsimp [dotW]
  have hfn : ∀ i : Fin 66, vecSeq (k + 10) i * outWeight i =
      11 * (vecSeq (k + 9) i * outWeight i) + (-52) * (vecSeq (k + 8) i * outWeight i) +
      138 * (vecSeq (k + 7) i * outWeight i) + (-225) * (vecSeq (k + 6) i * outWeight i) +
      231 * (vecSeq (k + 5) i * outWeight i) + (-146) * (vecSeq (k + 4) i * outWeight i) +
      52 * (vecSeq (k + 3) i * outWeight i) + (-8) * (vecSeq (k + 2) i * outWeight i) := by
    intro i
    have := vecSeq_rec k i
    linear_combination outWeight i * this
  simp_rw [hfn, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma recComb_vecSeq (m : ℕ) :
    recComb (vecSeq m) (vecSeq (m + 1)) (vecSeq (m + 2)) (vecSeq (m + 3))
      (vecSeq (m + 4)) (vecSeq (m + 5)) (vecSeq (m + 6)) (vecSeq (m + 7)) = 0 := by
  induction m with
  | zero =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, _, _⟩ := vecSeq_lit
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact hRec_base.1
  | succ m ih =>
    rcases m with _ | m
    · obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ := vecSeq_lit
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      exact hRec_base.2.1
    · rcases m with _ | m
      · obtain ⟨_, _, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := vecSeq_lit
        rw [h2, h3, h4, h5, h6, h7, h8, h9]
        exact hRec_base.2.2
      · have hdot := dotW_rec m
        dsimp [recComb] at ih ⊢
        linarith

lemma a_recurrence : ∀ n : ℕ, 9 ≤ n →
    (a n : ℤ) = 10 * a (n - 1) - 42 * a (n - 2) + 96 * a (n - 3) -
      129 * a (n - 4) + 102 * a (n - 5) - 44 * a (n - 6) + 8 * a (n - 7) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have heq1 : m + 9 - 1 = m + 6 + 2 := by omega
  have heq2 : m + 9 - 2 = m + 5 + 2 := by omega
  have heq3 : m + 9 - 3 = m + 4 + 2 := by omega
  have heq4 : m + 9 - 4 = m + 3 + 2 := by omega
  have heq5 : m + 9 - 5 = m + 2 + 2 := by omega
  have heq6 : m + 9 - 6 = m + 1 + 2 := by omega
  have heq7 : m + 9 - 7 = m + 2 := by omega
  rw [show m + 9 = m + 7 + 2 by omega, heq1, heq2, heq3, heq4, heq5, heq6, heq7]
  simp only [a_eq_dotW]
  have hrec := recComb_vecSeq m
  dsimp [recComb] at hrec
  linarith

lemma a_small_vals :
    (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 0 ∧ (a 2 : ℤ) = 8 ∧ (a 3 : ℤ) = 104 ∧
    (a 4 : ℤ) = 670 ∧ (a 5 : ℤ) = 3096 ∧ (a 6 : ℤ) = 11786 ∧ (a 7 : ℤ) = 39564 ∧
    (a 8 : ℤ) = 121678 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, _, _, _, _⟩ := vecSeq_lit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a]
  · simp [a]
  · rw [show (2 : ℕ) = 0 + 2 from rfl, a_eq_dotW, h0]; exact hInit_vals.1
  · rw [show (3 : ℕ) = 1 + 2 from rfl, a_eq_dotW, h1]; exact hInit_vals.2.1
  · rw [show (4 : ℕ) = 2 + 2 from rfl, a_eq_dotW, h2]; exact hInit_vals.2.2.1
  · rw [show (5 : ℕ) = 3 + 2 from rfl, a_eq_dotW, h3]; exact hInit_vals.2.2.2.1
  · rw [show (6 : ℕ) = 4 + 2 from rfl, a_eq_dotW, h4]; exact hInit_vals.2.2.2.2.1
  · rw [show (7 : ℕ) = 5 + 2 from rfl, a_eq_dotW, h5]; exact hInit_vals.2.2.2.2.2.1
  · rw [show (8 : ℕ) = 6 + 2 from rfl, a_eq_dotW, h6]; exact hInit_vals.2.2.2.2.2.2

lemma coeff_C_mul_X_pow (f : ℕ → ℤ) (c : ℤ) (k n : ℕ) :
    PowerSeries.coeff n (C c * X ^ k * mk f) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp [coeff_mk]



lemma a_gf :
    ((1 - X) ^ 4 * (1 - 2 * X) ^ 3 : PowerSeries ℤ) * PowerSeries.mk (fun n => (a n : ℤ)) =
      2 * X ^ 2 * (4 + 12 * X - 17 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 + 8 * X ^ 5 + 4 * X ^ 6) := by
  have hexp : ((1 - X) ^ 4 * (1 - 2 * X) ^ 3 : PowerSeries ℤ) =
      1 - C 10 * X ^ 1 + C 42 * X ^ 2 - C 96 * X ^ 3 + C 129 * X ^ 4 -
      C 102 * X ^ 5 + C 44 * X ^ 6 - C 8 * X ^ 7 := by
    simp only [map_ofNat]
    ring
  have hrhs : (2 * X ^ 2 * (4 + 12 * X - 17 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 + 8 * X ^ 5 + 4 * X ^ 6) :
      PowerSeries ℤ) =
      C 8 * X ^ 2 + C 24 * X ^ 3 - C 34 * X ^ 4 - C 4 * X ^ 5 + C 14 * X ^ 6 +
      C 16 * X ^ 7 + C 8 * X ^ 8 := by
    simp only [map_ofNat]
    ring
  rw [hexp, hrhs]
  ext n
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_mk, coeff_C_mul_X_pow,
    coeff_C_mul, coeff_X_pow]
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := a_small_vals
  by_cases hn9 : 9 ≤ n
  · have hrec := a_recurrence n hn9
    have c1 : (1 : ℕ) ≤ n := by omega
    have c2 : (2 : ℕ) ≤ n := by omega
    have c3 : (3 : ℕ) ≤ n := by omega
    have c4 : (4 : ℕ) ≤ n := by omega
    have c5 : (5 : ℕ) ≤ n := by omega
    have c6 : (6 : ℕ) ≤ n := by omega
    have c7 : (7 : ℕ) ≤ n := by omega
    have n2 : n ≠ 2 := by omega
    have n3 : n ≠ 3 := by omega
    have n4 : n ≠ 4 := by omega
    have n5 : n ≠ 5 := by omega
    have n6 : n ≠ 6 := by omega
    have n7 : n ≠ 7 := by omega
    have n8 : n ≠ 8 := by omega
    simp [c1, c2, c3, c4, c5, c6, c7, n2, n3, n4, n5, n6, n7, n8]
    linarith
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

def cf (n : ℕ) : ℤ :=
  -4236 + 4281 * (2 : ℤ) ^ n - 4 * (421 + 339 * (2 : ℤ) ^ n) * n +
    6 * (-32 + 25 * (2 : ℤ) ^ n) * (n : ℤ) ^ 2 - 32 * (n : ℤ) ^ 3

lemma cf_rec (m : ℕ) :
    cf (m + 7) = 10 * cf (m + 6) - 42 * cf (m + 5) + 96 * cf (m + 4) -
      129 * cf (m + 3) + 102 * cf (m + 2) - 44 * cf (m + 1) + 8 * cf m := by
  dsimp [cf]
  have h1 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have h2 : (2 : ℤ) ^ (m + 2) = 4 * 2 ^ m := by ring
  have h3 : (2 : ℤ) ^ (m + 3) = 8 * 2 ^ m := by ring
  have h4 : (2 : ℤ) ^ (m + 4) = 16 * 2 ^ m := by ring
  have h5 : (2 : ℤ) ^ (m + 5) = 32 * 2 ^ m := by ring
  have h6 : (2 : ℤ) ^ (m + 6) = 64 * 2 ^ m := by ring
  have h7 : (2 : ℤ) ^ (m + 7) = 128 * 2 ^ m := by ring
  rw [h1, h2, h3, h4, h5, h6, h7]
  ring

lemma a_closed_form : ∀ n : ℕ, 2 ≤ n → 6 * (a n : ℤ) = cf n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn9 : 9 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have hrec := a_recurrence (m + 7) hn9
      have hcf := cf_rec m
      have i1 := ih (m + 6) (by omega) (by omega)
      have i2 := ih (m + 5) (by omega) (by omega)
      have i3 := ih (m + 4) (by omega) (by omega)
      have i4 := ih (m + 3) (by omega) (by omega)
      have i5 := ih (m + 2) (by omega) (by omega)
      have i6 := ih (m + 1) (by omega) (by omega)
      have i7 := ih m (by omega) (by omega)
      simp only [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
        show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
        show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega,
        show m + 7 - 7 = m by omega] at hrec
      linarith
    · have ⟨_, _, h2, h3, h4, h5, h6, h7, h8⟩ := a_small_vals
      interval_cases n <;> simp [cf, h2, h3, h4, h5, h6, h7, h8]

end Counting

end OMA.A164760

theorem OMA.solution : type_of% @OMA.S_oeis_a164760.main :=
  ⟨OMA.A164760.a_recurrence, OMA.A164760.a_gf, OMA.A164760.a_closed_form⟩
