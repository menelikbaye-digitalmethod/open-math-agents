import Mathlib
/-! # Is the Weber problem a NP-hard problem?
https://mathoverflow.net/questions/347466

Finite candidate-site formulation in the question, with explicitly binary-encoded
nonnegative rational costs (not the continuous Euclidean location problem).
Each candidate carries its opening fee and the list of service costs, in client order.
The algorithm works even for ragged rows. Arithmetic is unreduced fraction arithmetic:
charge a quadratic schoolbook bit-cost budget per addition or comparison of fractions.
-/
namespace OMA.S_mo_347466
structure Fr where
  n : ℕ
  d : ℕ
  pos : 0 < d

def Fr.val (x : Fr) : ℚ := (x.n : ℚ) / x.d
def Fr.width (x : Fr) := max x.n.size x.d.size
def Fr.plus (x y : Fr) : Fr := ⟨x.n*y.d+x.d*y.n,x.d*y.d,Nat.mul_pos x.pos y.pos⟩
def Fr.leTest (x y : Fr) := decide (x.n*y.d ≤ y.n*x.d)
def charge (x y : Fr) := 16*(x.width+y.width+1)^2
def encodeBits (x : Fr) (xs : List Fr) : ℕ := x.width+1 + (xs.map (fun y => y.width+1)).sum
def total (x : Fr) : List Fr → Fr × ℕ
  | [] => (x,1)
  | y::ys => let r := total x ys; (y.plus r.1, r.2 + charge y r.1)
structure Site where
  fee : Fr
  clients : List Fr

def Site.cost (s : Site) := s.fee.val + (s.clients.map Fr.val).sum
def siteBits (s : Site) := encodeBits s.fee s.clients

def best (s : Site) : List Site → (Site × Fr) × ℕ
  | [] => let p := total s.fee s.clients; ((s,p.1),p.2)
  | t::ts => let r := best s ts; let p := total t.fee t.clients
             (if p.1.leTest r.1.2 then (t,p.1) else r.1, r.2+p.2+charge p.1 r.1.2)

theorem main : ∀ (s : Site) (ts : List Site),
  let r := best s ts
  let B := siteBits s + (ts.map siteBits).sum
  r.1.1 ∈ s::ts ∧ r.1.2.val = r.1.1.cost ∧ (∀ t ∈ s::ts, r.1.2.val ≤ t.cost) ∧
    r.2 ≤ 128*B^3 := by sorry
end OMA.S_mo_347466
