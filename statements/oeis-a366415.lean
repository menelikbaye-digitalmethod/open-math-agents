import Mathlib

namespace OMA.S_oeis_a366415

/-- A top arch, with its ordered list of immediately enclosed arches. -/
inductive Arch where
  | wrap (inside : List Arch)
  deriving Inhabited

abbrev Forest := List Arch
def kids : Arch → Forest | .wrap f => f

/-- All choices of an exterior arch, recording its left and right siblings. -/
def cuts {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | a::s => ([],a,s)::(cuts s).map (fun (l,x,r) => (a::l,x,r))

def split (p : Forest × Arch × Forest) : Forest :=
  Arch.wrap p.1 :: (kids p.2.1 ++ [Arch.wrap p.2.2])

def children (f : Forest) := (cuts f).map split

/-- LaCroix's tree of semi-meanders with a bottom rainbow. The first
generation is the single arch; each step splits one exterior top arch. -/
def generation : ℕ → List Forest
  | 0 => []
  | 1 => [[.wrap []]]
  | n+2 => (generation (n+1)).flatMap children

/-- Total exterior top arches in the children of semi-meanders with precisely ⌊n/2⌋ exterior arches. -/
def a (n : ℕ) : ℕ :=
  (((generation n).filter (fun f => f.length=n/2)).flatMap children |>.map List.length).sum

/-- Ford's total exterior arches of these parents (OEIS A259689 and A366415). -/
def b (n : ℕ) : ℕ := ((n-4)*2^((n-1)/2)+2)*(n/2)

/-- Ford's A366415 limit, with a quantitative error bound, an exact
parity-sensitive count, and uniqueness of the generated arch diagrams. -/
def Statement : Prop :=
  Filter.Tendsto (fun n : ℕ => (a n:ℝ)/(b n:ℝ)) Filter.atTop (nhds 3) ∧
  (∀ n : ℕ, 4 ≤ n → |(a n:ℝ)/(b n:ℝ)-3| ≤ 4/(n/2:ℕ)) ∧
  (∀ n : ℕ, 4 ≤ n →
    a n+n+2+n%2 = (n+n/2-2)*((n-4)*2^((n-1)/2)+2)+(4-n%2)*2^((n-1)/2)) ∧
  ∀ n, (generation n).Nodup

theorem main : Statement := by sorry

end OMA.S_oeis_a366415
