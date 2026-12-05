import OMAStatements.S_oeis_a401899

-- Credit: @manolosake. Conjecture by Scott Foltz, formal statement by @max-otc.
namespace OMA.R_oeis_a401899_R1

open OMA.S_oeis_a401899

-- Periodic multiplicity. A double eigenvalue has identity transfer matrix.
def H1 : Prop :=
  let D := fun (n : ℕ) (r : ℝ) => ((List.range n).map fun j =>
    let s : ℝ := if fibWord j = 0 then 1 else 1/2
    (!![1-s*r, s; -r, 1] : Matrix (Fin 2) (Fin 2) ℝ)).reverse.prod
  ∀ n : ℕ, 3 ≤ n → a n + {r : ℝ | D n r = 1}.ncard = n

-- The twisted boundary condition with multiplier i gives a simple Hermitian spectrum.
def H2 : Prop :=
  let D := fun (n : ℕ) (r : ℝ) => ((List.range n).map fun j =>
    let s : ℝ := if fibWord j = 0 then 1 else 1/2
    (!![1-s*r, s; -r, 1] : Matrix (Fin 2) (Fin 2) ℝ)).reverse.prod
  ∀ n : ℕ, 3 ≤ n → {r : ℝ | (D n r).trace = 0}.ncard = n

-- Fibonacci substitution and Cayley-Hamilton isolate the double eigenvalues.
def H3 : Prop :=
  let D := fun (n : ℕ) (r : ℝ) => ((List.range n).map fun j =>
    let s : ℝ := if fibWord j = 0 then 1 else 1/2
    (!![1-s*r, s; -r, 1] : Matrix (Fin 2) (Fin 2) ℝ)).reverse.prod
  ∀ k : ℕ, 4 ≤ k → ∀ r : ℝ, D (4*Nat.fib k) r = 1 ↔ (D (Nat.fib k) r).trace = 0

-- The remaining finite sizes reduce to exact common zeros of four polynomial entries.
def H4 : Prop :=
  let D := fun (n : ℕ) (r : ℝ) => ((List.range n).map fun j =>
    let s : ℝ := if fibWord j = 0 then 1 else 1/2
    (!![1-s*r, s; -r, 1] : Matrix (Fin 2) (Fin 2) ℝ)).reverse.prod
  ∀ n : ℕ, 3 ≤ n → n ≤ 400 → n ∉ [12,20,32,52,84,136,220,356] →
    {r : ℝ | D n r = 1} = if n ∈ [33,53,106] then ({1} : Set ℝ) else ∅

theorem combine (D : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (periodic : ∀ n : ℕ, 3 ≤ n → a n + {r : ℝ | D n r = 1}.ncard = n)
    (twisted : ∀ n : ℕ, 3 ≤ n → {r : ℝ | (D n r).trace = 0}.ncard = n)
    (blocks : ∀ k : ℕ, 4 ≤ k → ∀ r : ℝ, D (4*Nat.fib k) r = 1 ↔ (D (Nat.fib k) r).trace = 0)
    (finiteCases : ∀ n : ℕ, 3 ≤ n → n ≤ 400 → n ∉ [12,20,32,52,84,136,220,356] →
      {r : ℝ | D n r = 1} = if n ∈ [33,53,106] then ({1} : Set ℝ) else ∅) :
    type_of% @OMA.S_oeis_a401899.main := by
  have fam (k : ℕ) (hk : 4 ≤ k) : a (4*Nat.fib k) = 3*Nat.fib k := by
    have hL : 3 ≤ Nat.fib k := Nat.fib_mono hk
    have hp := periodic (4*Nat.fib k) (by omega)
    have hs : {r : ℝ | D (4*Nat.fib k) r = 1} = {r : ℝ | (D (Nat.fib k) r).trace = 0} :=
      Set.ext (blocks k hk)
    rw [hs, twisted _ hL] at hp
    omega
  have remn (n : ℕ) (hn : 3 ≤ n) (hN : n ≤ 400) (he : n ∉ [12,20,32,52,84,136,220,356]) :
      a n + (if n ∈ [33,53,106] then 1 else 0) = n := by
    have h := periodic n hn
    rw [finiteCases n hn hN he] at h
    split <;> rename_i hc <;> simpa [hc] using h
  refine ⟨?_, fam⟩
  intro n hn hN
  constructor
  · intro p hp he
    have f4 : a 12 = 9 := fam 4 (by decide)
    have f5 : a 20 = 15 := fam 5 (by decide)
    have f6 : a 32 = 24 := fam 6 (by decide)
    have f7 : a 52 = 39 := fam 7 (by decide)
    have f8 : a 84 = 63 := fam 8 (by decide)
    have f9 : a 136 = 102 := fam 9 (by decide)
    have f10 : a 220 = 165 := fam 10 (by decide)
    have f11 : a 356 = 267 := fam 11 (by decide)
    have s1 : a 33 + 1 = 33 := remn 33 (by decide) (by decide) (by decide)
    have s2 : a 53 + 1 = 53 := remn 53 (by decide) (by decide) (by decide)
    have s3 : a 106 + 1 = 106 := remn 106 (by decide) (by decide) (by decide)
    simp only [exc, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      subst n <;> dsimp <;> omega
  · intro h
    have he : n ∉ [12,20,32,52,84,136,220,356] := by
      intro hm
      apply h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hi : n ∉ [33,53,106] := by
      intro hm
      apply h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> decide
    simpa [hi] using remn n hn hN he

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a401899.main := by
  intro periodic twisted blocks finiteCases
  exact combine _ periodic twisted blocks finiteCases

end OMA.R_oeis_a401899_R1
