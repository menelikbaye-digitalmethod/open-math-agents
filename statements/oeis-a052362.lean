import Mathlib

namespace OMA.S_oeis_a052362

/-- The American names in A052360, including the separators and omitting the word and. -/
def unitName (n : ℕ) := (#[['z','e','r','o'],['o','n','e'],['t','w','o'],['t','h','r','e','e'],['f','o','u','r'],['f','i','v','e'],['s','i','x'],['s','e','v','e','n'],['e','i','g','h','t'],['n','i','n','e'],
  ['t','e','n'],['e','l','e','v','e','n'],['t','w','e','l','v','e'],['t','h','i','r','t','e','e','n'],['f','o','u','r','t','e','e','n'],['f','i','f','t','e','e','n'],['s','i','x','t','e','e','n'],['s','e','v','e','n','t','e','e','n'],['e','i','g','h','t','e','e','n'],['n','i','n','e','t','e','e','n']][n]?).getD ([] : List Char)
def tenName (n : ℕ) := (#[([] : List Char),([] : List Char),['t','w','e','n','t','y'],['t','h','i','r','t','y'],['f','o','r','t','y'],['f','i','f','t','y'],['s','i','x','t','y'],['s','e','v','e','n','t','y'],['e','i','g','h','t','y'],['n','i','n','e','t','y']][n]?).getD ([] : List Char)
def pairLen (n : ℕ) : ℕ :=
  if n<20 then (unitName n).length else (tenName (n/10)).length +
    if n%10=0 then 0 else 1+(unitName (n%10)).length
def groupLen (n : ℕ) : ℕ :=
  if n<100 then pairLen n else (unitName (n/100)).length + [' ','h','u','n','d','r','e','d'].length +
    if n%100=0 then 0 else 1+pairLen (n%100)

/-- The scale names used by the English num2words program cited in A052362.
The parameter supplies any continuation past centillion (position 101). -/
def scale (extra : ℕ → ℕ) (h : ℕ) : ℕ :=
  if h=0 then 0 else if h=1 then ['t','h','o','u','s','a','n','d'].length else if h≤10 then
    ((#[['m'],['b'],['t','r'],['q','u','a','d','r'],['q','u','i','n','t'],['s','e','x','t'],['s','e','p','t'],['o','c','t'],['n','o','n']][h-2]?).getD ([] : List Char)).length + ['i','l','l','i','o','n'].length
  else if h≤100 then
    ((#[([] : List Char),['u','n'],['d','u','o'],['t','r','e'],['q','u','a','t','t','u','o','r'],['q','u','i','n'],['s','e','x'],['s','e','p','t'],['o','c','t','o'],['n','o','v','e','m']][(h-11)%10]?).getD ([] : List Char)).length +
    ((#[['d','e','c'],['v','i','g','i','n','t'],['t','r','i','g','i','n','t'],['q','u','a','d','r','a','g','i','n','t'],['q','u','i','n','q','u','a','g','i','n','t'],['s','e','x','a','g','i','n','t'],['s','e','p','t','u','a','g','i','n','t'],['o','c','t','o','g','i','n','t'],['n','o','n','a','g','i','n','t']][(h-11)/10]?).getD ([] : List Char)).length +
    ['i','l','l','i','o','n'].length
  else if h=101 then ['c','e','n','t','i','l','l','i','o','n'].length else extra h

/-- Cost of a nonempty group includes the separator following it. -/
def block (sc : ℕ → ℕ) (h g : ℕ) : ℕ :=
  if g=0 then 0 else groupLen g+1+(if h=0 then 0 else sc h+1)
def cost (sc : ℕ → ℕ) (h n : ℕ) : ℕ :=
  if _hn : n=0 then 0 else block sc h (n%1000)+cost sc (h+1) (n/1000)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)
def lengthName (sc : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n=0 then ['z','e','r','o'].length else cost sc 0 n - 1
def Record (sc : ℕ → ℕ) (n : ℕ) := ∀ m<n, lengthName sc m < lengthName sc n

def Prefix (p n : ℕ) := 0 < p ∧ ∃ k : ℕ, 0<k ∧ n / 10^k = p
def Suffix (r n : ℕ) := ∃ k : ℕ, 0<k ∧ 10^k≤n ∧ n % 10^k = r ∧
  (10^(k-1)≤r ∨ (k=1 ∧ r=0))

def Statement : Prop :=
  (∀ extra : ℕ → ℕ, Record (scale extra) 1023373373373373 ∧
    ¬ ∃ p, Prefix p 1023373373373373 ∧ Record (scale extra) p) ∧
  (∀ (extra : ℕ → ℕ), (∀ h, 101<h → extra h ≤ 15*h) →
    ∀ n, 103≤n → Record (scale extra) n → ∃ r, Suffix r n ∧ Record (scale extra) r) ∧
  (∀ (extra : ℕ → ℕ) (n : ℕ), n<1000^102 → 103≤n → Record (scale extra) n →
    ∃ r, Suffix r n ∧ Record (scale extra) r)

theorem main : Statement := by sorry
end OMA.S_oeis_a052362
