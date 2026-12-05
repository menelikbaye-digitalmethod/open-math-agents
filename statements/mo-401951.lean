import Mathlib
/-!
# Kostka–Foulkes charge on the weak-order interval
Source: https://mathoverflow.net/questions/401951
Credit: @RGerhardt-Pressmind.

Number positions in the tableau reading word starting at the bottom row.
The successive blocks of labels have the prescribed multiplicities mu.
Destandardize a word by replacing each label by its block number.
Standardization IsLift positions of each letter increasingly to labels
of its block. This first assertion is independent of the reading shape.
On a semistandard tableau the resulting word is its standard tableau;
on the weak-order interval the inverse is the block replacement
(Nzeutchap, Theorem 7.2). Apply the usual Lascoux–Schützenberger charge
to the resulting word. Its generating polynomial is Kostka–Foulkes by
the charge theorem. The second assertion verifies an obstruction to just
shifting the ordinary standard charge. For shape (4,1) the only cell
outside the top row may contain 2,3,4 or 5; the chosen content is (2,2,1).
-/
namespace OMA.S_mo_401951

abbrev Fiber {n k : ℕ} (f : Fin n → Fin k) (b : Fin k) := {i : Fin n // f i = b}

/-- One charge subword: scan left, taking the next consecutive label;
wrap to the right if necessary. A wrap before label j contributes the
number of positions from j through the last label in this pass. -/
def takePass (w : List ℕ) (height : ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, _, _ => ([],0)
  | fuel+1, cursor, letter =>
    let hits := (List.range w.length).filter (fun i => w[i]! == letter)
    let before := hits.filter (fun i => i < cursor)
    match hits.getLast? with
    | none => ([],0)
    | some last =>
      let pos := before.getLast?.getD last
      let tail := takePass w height fuel pos (letter+1)
      (pos::tail.1, tail.2 + if before.isEmpty then height+1-letter else 0)

def chargeAux : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | fuel+1, w =>
    let h := w.foldl max 0
    let pass := takePass w h h w.length 1
    let rest := ((List.range w.length).filter (fun i => !(pass.1.contains i))).map (fun i => w[i]!)
    pass.2 + chargeAux fuel rest

def charge (w : List ℕ) := chargeAux w.length w
def block221 (i : ℕ) := if i ≤ 2 then 1 else if i ≤ 4 then 2 else 3
def hookWord (j : ℕ) := j :: ([1,2,3,4,5].erase j)
def preservesBlocks (w : List ℕ) : Bool :=
  (List.range w.length).all (fun i => (List.range w.length).all (fun j =>
    !(i < j && block221 (w[i]!) == block221 (w[j]!)) || w[i]! < w[j]!))
def hookInterval := ([2,3,4,5].map hookWord).filter preservesBlocks

def contentOK {n k : ℕ} (w block : Fin n → Fin k) : Prop :=
  ∀ b, Fintype.card (Fiber w b) = Fintype.card (Fiber block b)

def IsLift {n k : ℕ} (w block : Fin n → Fin k) (p : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, block (p i) = w i) ∧
  ∀ b, ∃ o : Fiber w b ≃o Fiber block b, ∀ x : Fiber w b, p x.val = (o x).val

def UniqueLift : Prop := ∀ {n k : ℕ} (w block : Fin n → Fin k), contentOK w block →
    ∃! p : Equiv.Perm (Fin n), IsLift w block p

def standard {n : ℕ} (R C : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, R i j ∨ C i j → p i < p j
def semi {n k : ℕ} (R C : Fin n → Fin n → Prop) (w : Fin n → Fin k) : Prop :=
  (∀ i j, R i j → w i ≤ w j) ∧ (∀ i j, C i j → w i < w j)

/-- Reading positions grow from left to right within a row, and decrease
down a column. This includes every partition shape in English convention.
Membership in the interval amounts to standard shape inequalities and
increasing positions inside the fixed value blocks (equivalently, IsLift). -/
def TableauBijection : Prop := ∀ {n k : ℕ} (block : Fin n → Fin k) (R C : Fin n → Fin n → Prop),
    Monotone block → (∀ i j, R i j → i < j) → (∀ i j, C i j → j < i) →
    ∃ bij : {p : Equiv.Perm (Fin n) // standard R C p ∧ IsLift (block ∘ p) block p} ≃
      {w : Fin n → Fin k // contentOK w block ∧ semi R C w},
      ∀ p, (bij p).val = block ∘ p.val

theorem main : UniqueLift ∧ TableauBijection ∧
    (hookInterval.map charge = [7,9] ∧
     hookInterval.map (fun w => charge (w.map block221)) = [2,3]) := by
  sorry
end OMA.S_mo_401951
