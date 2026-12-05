import Mathlib

namespace OMA.S_arxiv_2103_14318

abbrev K := RatFunc ℚ

/-- The parameter ℏ/16 in the Kontsevich–Witten expansion. -/
noncomputable def z : K := RatFunc.X / 16

/-- (2n−1)!!, including the empty product at n=0. -/
def oddHook : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+1) * oddHook n

noncomputable def scale (a : ℕ) : K :=
  (2/3 : K)^(a/3) / (Nat.factorial (a/3) : K)

/-- Two-part Schur Q at the third time 1/3, after removing the two scale factors. -/
noncomputable def core (a b : ℕ) : K :=
  let x : K := (a/3 : ℕ)
  let y : K := (b/3 : ℕ)
  match a%3, b%3 with
  | 0, 0 => (x-y)/(x+y)
  | 1, 2 => (4/3)/(x+y+1)
  | 2, 1 => -(4/3)/(x+y+1)
  | _, _ => 0

noncomputable def twoPart (a b : ℕ) : K := scale a * scale b * core a b

/-- Expansion of the Pfaffian along its first row. -/
noncomputable def pfAux (entry : ℕ → ℕ → K) : ℕ → List ℕ → K
  | _, [] => 1
  | 0, _ :: _ => 0
  | f+1, a :: tail => ∑ j : Fin tail.length,
      (-1 : K)^j.val * entry a (tail.get j) * pfAux entry f (tail.eraseIdx j.val)

def padded (xs : List ℕ) : List ℕ :=
  if xs.length % 2 = 0 then xs else xs ++ [0]

noncomputable def pf (entry : ℕ → ℕ → K) (xs : List ℕ) : K :=
  pfAux entry (padded xs).length (padded xs)

/-- The Mironov–Morozov coefficient of Qλ(t/2) in τKW(t/2).
The power of ℏ/16 and the hook factors are distributed over the matched pairs. -/
noncomputable def kw (xs : List ℕ) : K :=
  (2 : K)⁻¹ ^ xs.length * pf (fun a b =>
    z^((a+b)/3) * (oddHook a : K) * (oddHook b : K) * twoPart (2*a) (2*b)) xs

/-- Orlov's coefficient at second times t*k = 2δk,3/3 and row factors η. -/
noncomputable def orlov (η : ℕ → K) (xs : List ℕ) : K :=
  (2 : K)⁻¹ ^ xs.length * (xs.map η).prod * pf twoPart xs

theorem main : ∃ η : ℕ → K, η 0 = 1 ∧ (∀ n, η n ≠ 0) ∧
    ∀ xs : List ℕ, xs.Pairwise (· > ·) → (∀ n ∈ xs, 0 < n) → kw xs = orlov η xs := by
  sorry

end OMA.S_arxiv_2103_14318
