import Mathlib

/-! # Maximum weight matching with classes of edges in a multi-edge bipartite graph
https://mathoverflow.net/questions/385349

A plan has one entry per left vertex, in input order. A missing entry skips that
vertex; a present entry gives the right endpoint and the color (true = red).
The subset recurrence can be tabulated on suffix, available rights and quotas.
-/
namespace OMA.S_mo_385349

abbrev Move (n : ℕ) := Option (Fin n × Bool)
abbrev Row (n : ℕ) (W : Type) := Fin n → Bool → W

def moves {n : ℕ} (s : Finset (Fin n)) : List (Move n) :=
  none :: (s.sort (· ≤ ·)).flatMap (fun j => [some (j,true), some (j,false)])

def rest {n : ℕ} (s : Finset (Fin n)) : Move n → Finset (Fin n)
  | none => s
  | some (j,_) => s.erase j

def red {n : ℕ} : Move n → ℤ
  | some (_,true) => 1
  | _ => 0

def blue {n : ℕ} : Move n → ℤ
  | some (_,false) => 1
  | _ => 0

def gain {n : ℕ} {W : Type} [Zero W] (w : Row n W) : Move n → W
  | none => 0
  | some (j,c) => w j c

def score {n : ℕ} {W : Type} [AddMonoid W] : List (Row n W) → List (Move n) → W
  | w::ws, a::as => gain w a + score ws as
  | _,_ => 0

def legal {n : ℕ} (k : ℕ) (s : Finset (Fin n)) (r b : ℤ) (p : List (Move n)) : Prop :=
  p.length = k ∧ ((p.filterMap id).map Prod.fst).Nodup ∧
  (∀ j c, some (j,c) ∈ p → j ∈ s) ∧ (p.map red).sum = r ∧ (p.map blue).sum = b

def solve {n : ℕ} {W : Type} [AddMonoid W] [LinearOrder W] :
    List (Row n W) → Finset (Fin n) → ℤ → ℤ → Option (List (Move n))
  | [], _, r, b => if r = 0 ∧ b = 0 then some [] else none
  | w::ws, s, r, b =>
    ((moves s).filterMap (fun a => (solve ws (rest s a) (r-red a) (b-blue a)).map (a :: ·))).argmax (score (w::ws))

theorem main : ∀ (n : ℕ), 0 < n → ∀ (W : Type) [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] (ws : List (Row n W)), ws.length = n → ∀ (r b : ℕ),
    match solve ws Finset.univ r b with
    | none => ¬ ∃ p : List (Move n), legal n Finset.univ r b p
    | some p => legal n Finset.univ r b p ∧ ∀ q, legal n Finset.univ r b q → score ws q ≤ score ws p := by sorry

end OMA.S_mo_385349
