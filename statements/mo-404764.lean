import Mathlib
/-! # Equivalent formulation of linear logic with more axioms and less inference rules
https://mathoverflow.net/questions/404764

One-sided MALL (negation moves inputs across the turnstile), with units.
The explicit nullary axiom schemata are `seed`, `edge` and `unpack`.
`Edge` is a syntactically generated collection of formula pairs, independent
of provability. Exchange represents the order independence of contexts. -/
namespace OMA.S_mo_404764
inductive F where
| atom : Nat → Bool → F
| one | bot | top | zero
| ten : F → F → F
| par : F → F → F
| plus : F → F → F
| conj : F → F → F
open F
def neg : F → F
| atom n b => atom n (!b)
| one => bot | bot => one | top => zero | zero => top
| ten a b => par (neg a) (neg b) | par a b => ten (neg a) (neg b)
| plus a b => conj (neg a) (neg b) | conj a b => plus (neg a) (neg b)
inductive M : List F → Prop where
| id {a : F} : M [neg a,a]
| cut {a : F} {g d : List F} : M (a::g) → M (neg a::d) → M (g++d)
| ex {g d : List F} : g.Perm d → M g → M d
| unit : M [one]
| bottom {g : List F} : M g → M (bot::g)
| truth {g : List F} : M (top::g)
| tensor {a b : F} {g d : List F} : M (a::g) → M (b::d) → M (ten a b::(g++d))
| parr {a b : F} {g : List F} : M (a::b::g) → M (par a b::g)
| left {a b : F} {g : List F} : M (a::g) → M (plus a b::g)
| right {a b : F} {g : List F} : M (b::g) → M (plus a b::g)
| both {a b : F} {g : List F} : M (a::g) → M (b::g) → M (conj a b::g)
def pack : List F → F
| [] => bot
| a::g => par a (pack g)
inductive Edge : F → F → Prop where
| id {a : F} : Edge one (pack [neg a,a])
| unit : Edge one (pack [one])
| truth {g : List F} : Edge one (pack (top::g))
| bottom {g : List F} : Edge (pack g) (pack (bot::g))
| ex {g d : List F} : g.Perm d → Edge (pack g) (pack d)
| parr {a b : F} {g : List F} : Edge (pack (a::b::g)) (pack (par a b::g))
| left {a b : F} {g : List F} : Edge (pack (a::g)) (pack (plus a b::g))
| right {a b : F} {g : List F} : Edge (pack (b::g)) (pack (plus a b::g))
| both {a b : F} {g : List F} : Edge (conj (pack (a::g)) (pack (b::g))) (pack (conj a b::g))
| tensor {a b : F} {g d : List F} : Edge (ten (pack (a::g)) (pack (b::d))) (pack (ten a b::(g++d)))
| cut {a : F} {g d : List F} : Edge (ten (pack (a::g)) (pack (neg a::d))) (pack (g++d))
| forkT : Edge one (ten one one)
| forkW : Edge one (conj one one)
| tl {a b c : F} : Edge a b → Edge (ten a c) (ten b c)
| tr {a b c : F} : Edge a b → Edge (ten c a) (ten c b)
| wl {a b c : F} : Edge a b → Edge (conj a c) (conj b c)
| wr {a b c : F} : Edge a b → Edge (conj c a) (conj c b)
inductive S : List F → Prop where
| id {a : F} : S [neg a,a]
| seed : S [one]
| edge {a b : F} : Edge a b → S [neg a,b]
| unpack {g : List F} : S (neg (pack g)::g)
| cut {a : F} {g d : List F} : S (a::g) → S (neg a::d) → S (g++d)
| ex {g d : List F} : g.Perm d → S g → S d
 theorem main : ∀ g : List F, M g ↔ S g := by sorry
end OMA.S_mo_404764
