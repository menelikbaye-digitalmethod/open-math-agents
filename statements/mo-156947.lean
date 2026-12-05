import Mathlib
/-! Complexity of property of being vertex-transitive resp. of being a Cayley graph.
Source: https://mathoverflow.net/questions/156947

We use an adjacency-matrix input (one lookup per adjacency query). `run` executes a
batch of tests and returns acceptance and the number of test calls.
For vertex transitivity a test call is a rooted isomorphism oracle call. For
Cayley recognition it is a local RAM instruction with a bounded number of word
operations on the adjacency, multiplication, and inverse tables. -/
namespace OMA.S_mo_156947
def run {α : Type} (test : α → Bool) : List α → Bool × ℕ
| [] => (true,0)
| a::as => let b := test a; let r := run test as; (b && r.1, r.2+1)
def RootIso {V : Type} (G : SimpleGraph V) (v w : V) : Prop := ∃ f : G ≃g G, f v = w
def vtAlg {n : ℕ} (ask : Fin n → Fin n → Bool) : Bool × ℕ := match n with
| 0 => (true,0)
| k+1 => run (fun i : Fin k => ask 0 i.succ) (List.finRange k)
abbrev Cert (n : ℕ) := Fin n × (Fin n → Fin n) × (Fin n → Fin n → Fin n)
def words {n : ℕ} (C : Cert n) : List (Fin n) := C.1 :: (List.ofFn C.2.1 ++ ((List.finRange n).product (List.finRange n)).map (fun (a,b) => C.2.2 a b))
abbrev Op (n : ℕ) := Fin n ⊕ Fin n ⊕ (Fin n × Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n)
def program (n : ℕ) : List (Op n) :=
  let v := List.finRange n
  let t := v.product (v.product v)
  v.map Sum.inl ++ v.map (fun a => Sum.inr (.inl a)) ++ t.map (fun a => Sum.inr (.inr (.inl a))) ++ t.map (fun a => Sum.inr (.inr (.inr a)))
def localTest {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : Fin n → Fin n → Fin n) (e : Fin n) (inv : Fin n → Fin n) : Op n → Bool
| .inl a => decide (m e a = a ∧ m a e = a)
| .inr (.inl a) => decide (m (inv a) a = e ∧ m a (inv a) = e)
| .inr (.inr (.inl (a,b,c))) => decide (m (m a b) c = m a (m b c))
| .inr (.inr (.inr (a,b,c))) => decide (G.Adj (m a b) (m a c) ↔ G.Adj b c)
def verify {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C : Cert n) := run (localTest G C.2.2 C.1 C.2.1) (program n)
def IsCayley {V : Type} (G : SimpleGraph V) : Prop := ∃ (K : Type) (g : Group K) (f : V ≃ K) (S : Set K), (letI := g; 1 ∉ S ∧ (∀ a : K, a ∈ S ↔ a⁻¹ ∈ S) ∧ ∀ x y, G.Adj x y ↔ (f x)⁻¹ * f y ∈ S)
theorem main :
(∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ask : Fin n → Fin n → Bool), (∀ v w, ask v w = true ↔ RootIso G v w) → (vtAlg ask).2 = n-1 ∧ ((vtAlg ask).1 = true ↔ ∀ v w, RootIso G v w)) ∧
(∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ C : Cert n, (words C).length = 1+n+n*n ∧ (verify G C).2 = 2*n+2*n^3) ∧ (IsCayley G ↔ ∃ C : Cert n, (verify G C).1 = true)) := by sorry
end OMA.S_mo_156947
