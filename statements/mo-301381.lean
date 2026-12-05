import Mathlib

/-!
# Generating sets of partitions in which every pair occurs together once

Source: https://mathoverflow.net/questions/301381 (Lisa Vibbert)
Credit: @saphitv

A round is a partition of the participants. Its pair set consists of the
distinct participants that meet in that round. This encodes singleton
blocks implicitly. Two participants are in the same block precisely when
they coincide or their pair is present.

We follow the written definition: the all-singleton round, whose pair set is
empty, can be added or removed independently. A round containing everyone
is also allowed. Thus the tentative counts in the question do not serve as
constraints on the generator.

The search extends partitions one participant at a time. It branches on a
still-uncovered pair, tries only compatible rounds containing that pair, and
then removes all pairs covered by the chosen round. At the last stage it
selects a representative and removes its entire orbit of label permutations.
-/

namespace OMA.S_mo_301381

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Round (n : ℕ) := Finset (Edge n)

def edges (n : ℕ) : Finset (Edge n) := Finset.univ.filter (fun e => e.1 < e.2)

def pairMask {n : ℕ} (f : Fin n → Fin n) : Round n :=
  (edges n).filter (fun e => f e.1 = f e.2)

/-- Each block is named by the first vertex in it. When a vertex is added,
it can join any existing block or start a new block of its own. -/
def partitionCodes : (n : ℕ) → Finset (Fin n → Fin n)
  | 0 => {Fin.elim0}
  | n+1 => (partitionCodes n).biUnion fun c =>
    (insert (Fin.last n) (Finset.univ.image fun i => (c i).castSucc)).image fun t =>
      Fin.lastCases t (fun i => (c i).castSucc)

/-- Possible rounds, represented by their sets of meeting pairs. -/
def rounds (n : ℕ) : Finset (Round n) := (partitionCodes n).image pairMask

section
variable {E : Type*} [LinearOrder E]

/-- The members of K are allowed, nonempty subsets of U which cover each
element of U exactly once. -/
def IsExactCover (rows : Finset (Finset E)) (U : Finset E) (K : Finset (Finset E)) : Prop :=
  (∀ r ∈ K, r ∈ rows ∧ r.Nonempty ∧ r ⊆ U) ∧
  ∀ u ∈ U, ∃! r, r ∈ K ∧ u ∈ r

/-- One branch chooses the row of the cover containing the least remaining
element. Removing this row's elements leaves a strictly smaller universe. -/
def coverSearch (rows : Finset (Finset E)) : ℕ → Finset E → Finset (Finset (Finset E))
  | 0, U => if U = ∅ then {∅} else ∅
  | t+1, U =>
    if hu : U.Nonempty then
      (rows.filter (fun r => U.min' hu ∈ r ∧ r ⊆ U)).biUnion fun r =>
        (coverSearch rows t (U \ r)).image (insert r)
    else {∅}

def exactCovers (rows : Finset (Finset E)) (U : Finset E) : Finset (Finset (Finset E)) :=
  coverSearch rows U.card U
end

abbrev Schedule (n : ℕ) := Finset (Round n)

/-- A round is an equality partition, and every pair meets exactly once. -/
def IsKlatsch {n : ℕ} (K : Schedule n) : Prop :=
  (∀ r ∈ K, ∃ f : Fin n → Fin n, pairMask f = r) ∧
  ∀ e ∈ edges n, ∃! r, r ∈ K ∧ e ∈ r

local instance edgeOrder (n : ℕ) : LinearOrder (Edge n) :=
  LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective

/-- An exact cover uses all nonempty rows; the discrete round is independently optional. -/
def labeled (n : ℕ) : Finset (Schedule n) :=
  let X := exactCovers (rounds n) (edges n)
  X ∪ X.image (insert ∅)


/-- Relabel genuine unordered pairs and keep all unused encodings fixed. -/
def moveEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  if e.1 < e.2 then (min (σ e.1) (σ e.2), max (σ e.1) (σ e.2)) else e

def moveRound {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Round n) : Round n :=
  r.image (moveEdge σ)

def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (K : Schedule n) : Schedule n :=
  K.image (moveRound σ)

section
variable {A G : Type*} [LinearOrder A] [Fintype G]

/-- The permutations are applied to one schedule to remove its entire orbit. -/
def orbitOf (act : G → A → A) (x : A) : Finset A :=
  Finset.univ.image (fun g : G => act g x)

/-- Take the least unused schedule, then discard all its relabelings. -/
def fastOrbitAux (act : G → A → A) : ℕ → Finset A → Finset A
  | 0, _ => ∅
  | k + 1, X =>
      if h : X.Nonempty then
        let a := X.min' h
        insert a (fastOrbitAux act k (X \ orbitOf act a))
      else ∅

def fastOrbitReps (act : G → A → A) (X : Finset A) : Finset A :=
  fastOrbitAux act X.card X
end

/-- Whether two participants lie in the same block of a round. -/
def Meets {n : ℕ} (r : Round n) (i j : Fin n) : Prop :=
  i = j ∨ (min i j, max i j) ∈ r

/-- The sorted list is an injective, executable encoding of a finite set. -/
def sortedKey {α : Type*} [LinearOrder α] : Finset α ↪ List α where
  toFun s := s.sort (· ≤ ·)
  inj' := by
    intro s t he
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset he

def roundKey (n : ℕ) : Round n ↪ List (Fin (n*n)) :=
  (Finset.mapEmbedding finProdFinEquiv.toEmbedding).toEmbedding.trans sortedKey

def scheduleKey (n : ℕ) : Schedule n ↪ List (List (Fin (n*n))) :=
  (Finset.mapEmbedding (roundKey n)).toEmbedding.trans sortedKey

/-- Generate labeled exact covers, then keep one schedule per orbit of renamings. -/
def generate (n : ℕ) : Finset (Schedule n) :=
  letI := LinearOrder.lift' (scheduleKey n) (scheduleKey n).injective
  fastOrbitReps relabel (labeled n)

/-- The generator outputs only valid schedules. Every valid schedule occurs
up to relabeling exactly once, and uses at most one round per pair plus the
optional all-singleton round. -/
theorem main : ∀ n : ℕ,
    (∀ S : Setoid (Fin n), ∃! r, r ∈ rounds n ∧ ∀ i j, Meets r i j ↔ S.r i j) ∧
    (∀ K ∈ generate n, IsKlatsch K) ∧
    (∀ K : Schedule n, IsKlatsch K →
      (∃! R, R ∈ generate n ∧ ∃ σ : Equiv.Perm (Fin n), relabel σ K = R) ∧
      K.card ≤ (edges n).card + 1) := by
  sorry

end OMA.S_mo_301381
