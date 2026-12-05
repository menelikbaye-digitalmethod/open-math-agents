import Mathlib

/-!
# Two majs for standard Young tableaux?

Source: https://mathoverflow.net/questions/385374
Credit: @zarnab222-dev

The source shows that sum over SYT T of shape lambda of q^comaj_S(T) equals
q^b(lambda) (1-q^n)...(1-q) / prod (1-q^h(u)), while sum over T of q^comaj_N(T) equals the same
quotient without the factor q^b(lambda), and asks for a bijection phi with
comaj_N(phi(T)) = comaj_S(T) - b(lambda). This states the case n <= 8 of the underlying
assertion that comaj_S - b(lambda) and comaj_N are equidistributed on SYT of shape lambda,
i.e. sum_T q^comaj_S(T) = q^b(lambda) sum_T q^comaj_N(T): the list of values comaj_S(T) is a
permutation of the list of values comaj_N(T) + b(lambda) (a bijection as asked exists iff this holds).
Conventions: a partition is a weakly decreasing list of positive parts, rows indexed from 0.
An SYT of shape lambda with n cells is encoded by its row word w, where w[i] is the row of the
entry i+1 (0-indexed list); `syt lam` lists all of them, built by placing the largest entry in
a corner. Entry i is a Schur descent iff w[i] > w[i-1] (entry i+1 lies in a lower row), a natural
descent iff w[i] < w[i-1]; comaj sums n - i over descents i; b(lambda) = sum_i i * lambda_i.
-/

namespace OMA.S_mo_385374

/-- Partitions of `n` with all parts at most `m`, as weakly decreasing lists; `f` is fuel. -/
def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m =>
    if n = 0 then [[]] else
      (List.range (min m n)).flatMap
        (fun k => (partsAux f (n - (k + 1)) (k + 1)).map (fun t => (k + 1) :: t))

/-- All partitions of `n`, as weakly decreasing lists of positive parts. -/
def partitions (n : ℕ) : List (List ℕ) := partsAux n n n

/-- Remove one cell from row `r` of the shape `lam`. -/
def removeCell (lam : List ℕ) (r : ℕ) : List ℕ :=
  lam.mapIdx (fun i x => if i = r then x - 1 else x)

/-- Row words of all standard Young tableaux of shape `lam` (fuel `f`): the largest entry sits
in a corner, i.e. at the end of a row `r` with `lam[r] > lam[r+1]`. -/
def sytAux : ℕ → List ℕ → List (List ℕ)
  | 0, lam => if lam.sum = 0 then [[]] else []
  | f + 1, lam =>
    if lam.sum = 0 then [[]] else
      (List.range lam.length).flatMap (fun r =>
        if lam.getD (r + 1) 0 < lam.getD r 0 then
          (sytAux f (removeCell lam r)).map (fun w => w ++ [r])
        else [])

/-- Row words of all standard Young tableaux of shape `lam`. -/
def syt (lam : List ℕ) : List (List ℕ) := sytAux lam.sum lam

/-- Comajor index for Schur descents: sum of `n - i` over `i` with `i + 1` in a lower row. -/
def comajS (w : List ℕ) : ℕ :=
  ((List.range w.length).filter (fun i => 0 < i ∧ w.getD (i - 1) 0 < w.getD i 0)).map
    (fun i => w.length - i) |>.sum

/-- Comajor index for natural descents: sum of `n - i` over `i` with `i + 1` in a higher row. -/
def comajN (w : List ℕ) : ℕ :=
  ((List.range w.length).filter (fun i => 0 < i ∧ w.getD i 0 < w.getD (i - 1) 0)).map
    (fun i => w.length - i) |>.sum

/-- `b(lambda) = sum_i (i - 1) lambda_i` with rows indexed from 1, i.e. `sum_i i * lambda_i` from 0. -/
def bStat (lam : List ℕ) : ℕ :=
  ((List.range lam.length).map (fun i => i * lam.getD i 0)).sum

theorem main : ∀ n ≤ 8, ∀ lam ∈ partitions n,
    List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  sorry

end OMA.S_mo_385374
