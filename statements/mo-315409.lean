import Mathlib.Logic.Function.Iterate

/-!
# n-fold tensor products of D(A) for finite dimensional algebras

Source: https://mathoverflow.net/questions/315409

We state the three mathematical assertions for connected linear Nakayama algebras.
The algebra is presented by its ordered vertices and the exclusive right endpoints
of its indecomposable right projectives. These lists parametrize the admissible
path ideals of the oriented line over any field, with each such ideal counted once.

An interval `(a, b)` represents the right module supported on vertices
`a, ..., b - 1`, with one copy of the field at each vertex and identity arrow
maps between them. A list of intervals represents their direct sum. In this
model, tensoring on the right with the vector-space dual of the algebra has a
field-independent formula. If `l(j)` is the first vertex from which a path
to `j` survives, the indecomposable injective at `j` has interval
`[l(j), j + 1)`. The interval `[a, b)` has projective presentation
`P_b → P_a → [a, b) → 0` when it is not projective. Tensoring gives the
cokernel of `I_b → I_a`, whose image occupies `[l(b), a + 1)` if
nonempty. The resulting interval is `[l(a), min (a + 1) (l(b)))`.
The same formula applies to a projective interval, since then `l(b) > a`.
We take `l(n) = n` at the last exclusive endpoint.

Iteration starting from the right regular module therefore represents the
tensor powers over the algebra. A positive exponent is the last nonzero one
exactly when its interval list is nonempty and the next list is empty.
Injectivity of the last power is tested on its indecomposable summands.
The global dimension bound is tested on all simple modules using four
successive kernels of projective covers. For a finite-dimensional algebra
the projective dimensions of the simples determine the global dimension.

The one-vertex algebra is the field itself and every power of its dual is
nonzero, so it has no last nonzero power. The counting assertion for
`psi = 2` and the proposed generating function are stated for every
size of at least two vertices, where the statistic is finite. Coefficients
are counts over the ordered path presentations and over 321-avoiding
permutations, respectively. The permutation transformation is FindStat
Mp00086, with cycles formed from the blocks starting at left-to-right
maxima. The statistic on the resulting permutation is the number of
right-to-left minima, as in FindStat St000991.
-/

namespace OMA.S_mo_315409

/-- Lists of projective endpoints in reverse order for the first `k` vertices,
with each endpoint at most `cap`. Each arrow between consecutive vertices survives. -/
def reversedPrefixes : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, cap =>
      ((List.range (cap + 1)).filter (fun endpoint => k + 2 ≤ endpoint)).flatMap
        (fun endpoint => (reversedPrefixes k endpoint).map (endpoint :: ·))

/-- All ordered endpoint lists for the connected oriented line with `n` vertices. -/
def profiles : ℕ → List (List ℕ)
  | 0 => []
  | n + 1 => (reversedPrefixes n (n + 1)).map fun initial => ((n + 1) :: initial).reverse

/-- The first vertex with a surviving path to `j`, or the number of vertices
if no such vertex exists. -/
def leftEndpoint (ends : List ℕ) (j : ℕ) : ℕ :=
  (ends.filter (fun endpoint => endpoint ≤ j)).length

/-- Tensor a direct sum of intervals on the right with the dual of the algebra. -/
def tensorDual (ends : List ℕ) (intervals : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  intervals.filterMap fun (a, b) =>
    let left := leftEndpoint ends a
    let right := min (a + 1) (leftEndpoint ends b)
    if left < right then some (left, right) else none

/-- The interval list of the `m`-fold tensor power of the dual over the algebra.
At degree zero the list represents the regular module. -/
def dualPower (ends : List ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => ends.zipIdx.map fun (b, a) => (a, b)
  | m + 1 => tensorDual ends (dualPower ends m)

/-- The predicate that `m` is the last nonzero exponent. -/
def lastPower (ends : List ℕ) (m : ℕ) : Bool :=
  0 < m && !(dualPower ends m).isEmpty && (dualPower ends (m + 1)).isEmpty

/-- An interval is injective exactly when it is the full injective ending
at its last vertex. The exclusive endpoint is used in the test. -/
def injectiveInterval (ends : List ℕ) (interval : ℕ × ℕ) : Prop :=
  interval.1 = (ends.filter (fun endpoint => endpoint < interval.2)).length

/-- The kernel of the projective cover of an interval. -/
def syzygy (ends : List ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => none
  | some (a, b) =>
      let endpoint := ends[a]?.getD b
      if b < endpoint then some (b, endpoint) else none

/-- Every simple module has projective dimension at most three. -/
def globalDimensionAtMostThree (ends : List ℕ) : Prop :=
  ∀ a < ends.length, (syzygy ends)^[4] (some (a, a + 1)) = none

/-- Test whether a list is strictly increasing. -/
def increasing : List ℕ → Bool
  | a :: b :: tail => a < b && increasing (b :: tail)
  | _ => true

/-- Inserting the new maximum preserves 321-avoidance exactly at positions
where the suffix after that maximum is increasing. -/
def insertMaximum (maximum : ℕ) (word : List ℕ) : List (List ℕ) :=
  (List.range (word.length + 1)).filterMap fun i =>
    let suffix := word.drop i
    if increasing suffix then some (word.take i ++ maximum :: suffix) else none

/-- Enumerate the 321-avoiding permutations of the first `n` natural numbers.
Removing the maximum recovers a unique smaller permutation and insertion position. -/
def avoidingPermutations : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (avoidingPermutations n).flatMap (insertMaximum n)

/-- Accumulate the current block in reverse order until the next record high. -/
def cycleBlocksFrom (maximum : ℕ) (block : List ℕ) : List ℕ → List (List ℕ)
  | [] => [block.reverse]
  | a :: tail =>
      if maximum < a then block.reverse :: cycleBlocksFrom a [a] tail
      else cycleBlocksFrom maximum (a :: block) tail

/-- Split a permutation word at its left-to-right maxima, with each block
in one cycle of the first fundamental transformation. -/
def cycleBlocks : List ℕ → List (List ℕ)
  | [] => []
  | a :: tail => cycleBlocksFrom a [a] tail

/-- The one-line notation of the permutation with these cycles. The input
is a permutation of `0, ..., n - 1`, where `n` is its length. -/
def fundamental (permutation : List ℕ) : List ℕ :=
  let edges := (cycleBlocks permutation).flatMap fun block =>
    block.zip (block.drop 1 ++ block.take 1)
  (List.range permutation.length).map fun a =>
    ((edges.find? (fun edge => edge.1 == a)).map Prod.snd).getD a

/-- The number of right-to-left minima of a permutation word. -/
def rightToLeftMinima : List ℕ → ℕ
  | [] => 0
  | a :: tail => rightToLeftMinima tail + if tail.all (a < ·) then 1 else 0

/-- Coefficients of the proposed Nakayama statistic. -/
def algebraCoefficient (n m : ℕ) : ℕ :=
  ((profiles n).filter (lastPower · m)).length

/-- Coefficients of the proposed permutation statistic. -/
def permutationCoefficient (n m : ℕ) : ℕ :=
  ((avoidingPermutations n).filter fun permutation =>
    rightToLeftMinima (fundamental permutation) == m).length

theorem main :
    (∀ n ends, ends ∈ profiles n → ∀ m, lastPower ends m = true →
      ∀ interval ∈ dualPower ends m, injectiveInterval ends interval) ∧
    (∀ n, algebraCoefficient (n + 2) 2 = 2 ^ n ∧
      ∀ ends, ends ∈ profiles (n + 2) → lastPower ends 2 = true →
        globalDimensionAtMostThree ends) ∧
    (∀ n m, algebraCoefficient (n + 2) m = permutationCoefficient (n + 1) m) := by sorry

end OMA.S_mo_315409
