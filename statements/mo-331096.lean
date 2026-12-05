import Mathlib

/-!
# Generating bitstring combinations using a butterfly network

Source: https://mathoverflow.net/questions/331096

The source uses powers of two for the wire count. Coordinate zero is the least
significant address bit. The four-wire example (as confirmed in the answer)
uses the most significant direction first and the least significant last.
-/

namespace OMA.S_mo_331096

open scoped BigOperators

abbrev Wire (d : ℕ) := Fin d → Bool
abbrev Word (d : ℕ) := Wire d → Bool

def wireIndex {d : ℕ} (v : Wire d) : ℕ :=
  ∑ j : Fin d, if v j then 2 ^ (j : ℕ) else 0

def prefixWord (d w : ℕ) : Word d :=
  fun v => decide (wireIndex v < w)

/-- Each switch is named by its endpoint with direction bit zero. -/
abbrev Switch {d : ℕ} (j : Fin d) := {v : Wire d // v j = false}
abbrev Controls {d : ℕ} (j : Fin d) := Switch j → Bool

def switchAt {d : ℕ} (j : Fin d) (v : Wire d) : Switch j :=
  ⟨Function.update v j false, by simp⟩

def readPair {d : ℕ} {j : Fin d} (x : Word d) (p : Switch j) : Bool → Bool :=
  fun side => x (Function.update p.val j side)

def sourceSide (cross side : Bool) : Bool :=
  if cross then !side else side

def stage {d : ℕ} (j : Fin d) (s : Controls j) (x : Word d) : Word d :=
  fun v => readPair x (switchAt j v) (sourceSide (s (switchAt j v)) (v j))

/-- Stages are stored in reverse execution order, with the last stage at the head. -/
def Settings {d : ℕ} : List (Fin d) → Type
  | [] => Unit
  | j :: js => Controls j × Settings js

instance settingsFintype {d : ℕ} (js : List (Fin d)) : Fintype (Settings js) :=
  match js with
  | [] => inferInstanceAs (Fintype Unit)
  | j :: rest =>
    letI := settingsFintype rest
    inferInstanceAs (Fintype (Controls j × Settings rest))

def run {d : ℕ} : (js : List (Fin d)) → Settings js → Word d → Word d
  | [], _, x => x
  | j :: js, (s, history), x => stage j s (run js history x)

def directions (d : ℕ) : List (Fin d) := List.finRange d

def count {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] : ℕ :=
  ∑ a : α, if p a then 1 else 0

def multiplicity {d : ℕ} (js : List (Fin d)) (x y : Word d) : ℕ :=
  count (fun h : Settings js => run js h x = y)

/-- Count the straight and crossed settings separately, even if they agree. -/
def pairCount (a b : Bool → Bool) : ℕ :=
  (if a = b then 1 else 0) + (if (fun side => a (!side)) = b then 1 else 0)

def transfer {d : ℕ} (j : Fin d) (x y : Word d) : ℕ :=
  ∏ p : Switch j, pairCount (readPair x p) (readPair y p)

def recurrence {d : ℕ} : List (Fin d) → Word d → Word d → ℕ
  | [], x, y => if x = y then 1 else 0
  | j :: js, x, y => ∑ z : Word d, recurrence js x z * transfer j z y

theorem main :
    ∀ (d w : ℕ) (y : Word d), w ≤ 2 ^ d →
    multiplicity (directions d) (prefixWord d w) y =
      recurrence (directions d) (prefixWord d w) y := by
  sorry

end OMA.S_mo_331096
