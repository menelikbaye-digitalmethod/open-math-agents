import Mathlib

/-!
# A301286. Partial sums of A301285 (coordination sequence at a V2 vertex of the car net)

Source: https://oeis.org/A301286
Credit: @kristianstoyl

Formula lines of the entry (both are marked as conjectures there):
  Conjectures from Chai Wah Wu, Sep 05 2023:
  a(n) = 2*a(n-1) - 3*a(n-2) + 5*a(n-3) - 5*a(n-4) + 5*a(n-5) - 5*a(n-6) + 3*a(n-7) - 2*a(n-8) + a(n-9)
  for n > 8.
  G.f.: (-x^8 - 2*x^7 - 5*x^6 - 7*x^5 - 7*x^4 - 7*x^3 - 5*x^2 - 2*x - 1)/((x - 1)^3*(x^2 + 1)^2*(x^2 + x + 1)).

Conventions.
* A301285 (offset 0) is the coordination sequence of the car net at a vertex of type V2. It is defined
  here exactly as in the project's statement of A301285: the net is the periodic graph on
  `ℤ × ℤ × Site` (12 vertices per fundamental cell) with the adjacency list of Rémy Sigrist's program
  https://oeis.org/A301285/a301285.gp.txt, the root is `(0,0,A)`, `ball n` is the set of vertices at
  graph distance at most n from the root, and `c n` (A301285) is the number of vertices at distance
  exactly n.
* A301286 (offset 0) is `b n = c 0 + c 1 + ... + c n`.
* The generating function is stated in the ring of formal power series over ℤ, cleared of its
  denominator: G * ((x-1)^3*(x^2+1)^2*(x^2+x+1)) = numerator, with G = Sum_{n>=0} b(n) x^n.
* The recurrence is stated for every n > 8, as in the entry; all indices n-1, ..., n-9 are then
  natural numbers and the subtraction of indices never truncates. Values are integers.
* Data check: `b 0, ..., b 18` were evaluated with this definition and agree with the 19 terms
  1, 4, 10, 20, 32, 46, 66, 89, 111, 138, 172, 206, 240, 280, 326, 373, 419, 470, 530 listed first
  in the entry.
-/

namespace OMA.S_oeis_a301286

inductive Site where
  | A | B | C | D | E | F | G | H | I | J | K | L
  deriving DecidableEq

abbrev Vertex := ℤ × ℤ × Site

/-- The three neighbours of a vertex of the car net. -/
def neighbors : Vertex → Finset Vertex
  | (x,y,.A) => {(x,y+1,.L), (x,y,.B), (x-1,y,.C)}
  | (x,y,.B) => {(x,y,.A), (x,y,.C), (x,y,.D)}
  | (x,y,.C) => {(x+1,y,.A), (x,y,.B), (x,y,.E)}
  | (x,y,.D) => {(x,y,.B), (x,y,.F), (x-1,y,.E)}
  | (x,y,.E) => {(x,y,.C), (x+1,y,.D), (x,y,.F)}
  | (x,y,.F) => {(x,y,.D), (x,y,.E), (x,y,.G)}
  | (x,y,.G) => {(x,y,.F), (x,y,.H), (x,y,.I)}
  | (x,y,.H) => {(x,y,.G), (x-1,y,.I), (x,y,.J)}
  | (x,y,.I) => {(x,y,.G), (x+1,y,.H), (x,y,.K)}
  | (x,y,.J) => {(x,y,.H), (x,y,.L), (x,y,.K)}
  | (x,y,.K) => {(x,y,.I), (x,y,.J), (x+1,y,.L)}
  | (x,y,.L) => {(x,y-1,.A), (x,y,.J), (x-1,y,.K)}

/-- The vertices at graph distance at most n from the root `(0,0,A)`. -/
def ball : ℕ → Finset Vertex
  | 0 => {(0,0,.A)}
  | n+1 => let S := ball n; S ∪ S.biUnion neighbors

/-- A301285: the number of vertices at distance exactly n from the root. -/
def a : ℕ → ℤ
  | 0 => 1
  | n+1 => ((ball (n+1)).card : ℤ) - (ball n).card

/-- A301286: partial sums of A301285, `b n = a 0 + ... + a n`. -/
def b (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), a k

/-- Chai Wah Wu's conjectured generating function and recurrence of Sep 05 2023. -/
def conjecture : Prop :=
  let T := PowerSeries.mk b
  let X : PowerSeries ℤ := PowerSeries.X
  T * ((X-1)^3*(X^2+1)^2*(X^2+X+1)) =
    -X^8-2*X^7-5*X^6-7*X^5-7*X^4-7*X^3-5*X^2-2*X-1 ∧
  (∀ n : ℕ, 8 < n → b n = 2*b (n-1)-3*b (n-2)+5*b (n-3)-5*b (n-4)+
    5*b (n-5)-5*b (n-6)+3*b (n-7)-2*b (n-8)+b (n-9))

theorem main : conjecture := by sorry

end OMA.S_oeis_a301286
