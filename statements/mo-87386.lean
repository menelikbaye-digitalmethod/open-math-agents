import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Counting all and position-disjoint translated subsequences in a word

Source: https://mathoverflow.net/questions/87386
Credit: @davidNbreslauer

The alphabet 1 through 5 is relabeled 0 through 4. Occurrences are ordered index triples
and may have arbitrarily long gaps. Each source pattern family is the set of its in-range
translates. Interleaved triples may be used together when their index sets are disjoint.
`increasing` and `repeated` are the source's 123 and 121 translation families. The formula
allows any finite family of triples and hence includes every translation class.

The question asks for algorithms and asymptotics without specifying a distribution. The
finite claims hold for every word. For the limiting claims we state the hypothesis that
the frequencies of all five letters in the prefixes of an infinite input converge. This
includes uniform i.i.d. input almost surely and gives numeric packing constants in that case.
A capacity counts each repeated occurrence of a letter in a pattern separately.
-/

namespace OMA.S_mo_87386
abbrev Letter := Fin 5
abbrev Pattern := Fin 3 → Letter
abbrev Triple (n : ℕ) := Fin 3 → Fin n

def occurs {n : ℕ} (w : Fin n → Letter) (F : Finset Pattern) : Finset (Triple n) := by
  classical
  exact Finset.univ.filter fun v => StrictMono v ∧ (w ∘ v) ∈ F

def positionDisjoint {n : ℕ} (S : Finset (Triple n)) : Prop :=
  ∀ v ∈ S, ∀ u ∈ S, v ≠ u → ∀ i j, v i ≠ u j

noncomputable def packing {n : ℕ} (w : Fin n → Letter) (F : Finset Pattern) : ℕ := by
  classical
  exact ((occurs w F).powerset.filter positionDisjoint).sup Finset.card

def multiplicity (t : Pattern) (a : Letter) : ℕ := (Finset.univ.filter fun j => t j = a).card

def feasible (F : Finset Pattern) (p : Letter → ℝ) (x : Pattern → ℝ) : Prop :=
  (∀ t ∈ F, 0 ≤ x t) ∧ ∀ a, ∑ t ∈ F, (multiplicity t a : ℝ) * x t ≤ p a

def objectives (F : Finset Pattern) (p : Letter → ℝ) : Set ℝ :=
  {r | ∃ x, feasible F p x ∧ r = ∑ t ∈ F, x t}

def inc (i : Fin 3) : Pattern := fun j => ⟨i.val + j.val, by omega⟩
def zig (i : Fin 4) : Pattern := fun j => ⟨i.val + (if j.val=1 then 1 else 0), by split <;> omega⟩

def increasing : Finset Pattern := Finset.univ.image inc
def repeated : Finset Pattern := Finset.univ.image zig

open Filter Topology

def wordPrefix (w : ℕ → Letter) (n : ℕ) : Fin n → Letter := fun i => w i.val

noncomputable def letterFreq (w : ℕ → Letter) (n : ℕ) (a : Letter) : ℝ :=
  ((Finset.univ.filter fun i : Fin n => w i.val = a).card : ℝ) / n

def Freq (w : ℕ → Letter) (p : Letter → ℝ) : Prop :=
  ∀ a, Tendsto (fun n => letterFreq w n a) atTop (𝓝 (p a))

/-- Counts of one-, two-, and three-letter prefixes after a left-to-right scan.
Every increment reads the counters before the new letter is processed. -/
def scan (w : ℕ → Letter) (t : Pattern) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | n+1 =>
    let (a,b,c) := scan w t n
    (a+(if w n=t 0 then 1 else 0),
     b+(if w n=t 1 then a else 0),
     c+(if w n=t 2 then b else 0))

/-- A fixed-length scan for each translate. -/
def overlapCount (w : ℕ → Letter) (F : Finset Pattern) (n : ℕ) : ℕ :=
  ∑ t ∈ F, (scan w t n).2.2

abbrev footprint {n} (v : Triple n) : Finset (Fin n) := Finset.univ.image v

def best {n} : List (Triple n) → Finset (Fin n) → ℕ
  | [], _ => 0
  | v :: rest, used =>
    if Disjoint (footprint v) used then
      max (best rest used) (1 + best rest (used ∪ footprint v))
    else best rest used

theorem main :
    (∀ (w : ℕ → Letter) (F : Finset Pattern) (n : ℕ),
      overlapCount w F n = (occurs (wordPrefix w n) F).card) ∧
    (∀ (n : ℕ) (w : Fin n → Letter) (F : Finset Pattern) (l : List (Triple n)),
      l.toFinset = occurs w F → best l ∅ = packing w F) ∧
    (∀ (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern), Freq w p →
      Tendsto (fun n => (overlapCount w F n : ℝ) / (n:ℝ)^3) atTop
        (𝓝 ((∑ t ∈ F, p (t 0) * p (t 1) * p (t 2)) / 6)) ∧
      ∃ R, IsGreatest (objectives F p) R ∧
        Tendsto (fun n => (packing (wordPrefix w n) F : ℝ)/(n:ℝ)) atTop (𝓝 R)) ∧
    IsGreatest (objectives increasing (fun _ => 1/5)) (1/5) ∧
    IsGreatest (objectives repeated (fun _ => 1/5)) (23/80) := by
  sorry

end OMA.S_mo_87386
