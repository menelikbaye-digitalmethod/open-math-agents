import Mathlib

/-!
# The next step after a ranked position of a simple random walk

Source: https://mathoverflow.net/questions/71011

For an N-step ±1 walk, the positions S_0, ..., S_(N-1) are sorted (ties broken by the earlier
time) and the question asks for the expectation and variance of the step taken right after the
j-th smallest position, and whether low positions tend to be followed by up-steps. `main` states:
the ranks form a permutation; the variance is 1 - mean²; the mean is an exact finite sum of
transfer-table counts (paths split at the ranked time, counted by their occupation of the levels
below and above it); the cumulative mean over the lowest ranks is nonnegative; and the tables
compute what they claim.
-/

open scoped BigOperators

namespace OMA.S_mo_71011

abbrev Path (n : ℕ) := Fin n → Bool

def step (b : Bool) : ℤ := if b then 1 else -1

def location {n : ℕ} (x : ℤ) (w : Path n) (i : ℕ) : ℤ :=
  x + ∑ t : Fin n with t.val < i, step (w t)

def comesBefore {n : ℕ} (w : Path n) (i j : Fin n) : Prop :=
  location 0 w i.val < location 0 w j.val ∨
    (location 0 w i.val = location 0 w j.val ∧ i < j)

noncomputable def rank {n : ℕ} (w : Path n) (j : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i ↦ comesBefore w i j)).card

noncomputable def rankedStep {n : ℕ} (w : Path n) (j : Fin n) : ℤ := by
  classical
  exact ∑ t : Fin n with rank w t = j.val, step (w t)

noncomputable def mean {n : ℕ} (j : Fin n) : ℝ :=
  (∑ w : Path n, (rankedStep w j : ℝ))/(2:ℝ)^n

noncomputable def variance {n : ℕ} (j : Fin n) : ℝ :=
  (∑ w : Path n, ((rankedStep w j : ℝ)-mean j)^2)/(2:ℝ)^n

def occupation {n : ℕ} (score : ℤ → Bool) (x : ℤ) (w : Path n) : ℕ :=
  ∑ t : Fin n, if score (location x w t.val) then 1 else 0

def accepts (goal : Option ℤ) (x : ℤ) : Prop :=
  match goal with
  | none => True
  | some a => x = a

def acceptsBool (goal : Option ℤ) (x : ℤ) : Bool :=
  match goal with
  | none => true
  | some a => x == a

def massTable (score : ℤ → Bool) (goal : Option ℤ) : ℕ → ℤ → ℕ → ℕ
  | 0, x, k => if acceptsBool goal x && (k == 0) then 1 else 0
  | t+1, x, k =>
    let add := if score x then 1 else 0
    if add ≤ k then
      massTable score goal t (x+1) (k-add) + massTable score goal t (x-1) (k-add)
    else 0

noncomputable def countSign (a b j : ℕ) (s : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Path (a+(b+1)) ↦
    rank w ⟨a,by omega⟩=j ∧ w ⟨a,by omega⟩ = s)).card

def height (a : ℕ) (h : Fin (2*a+1)) : ℤ := (h.val:ℤ)-(a:ℤ)

def countFromTable (a b j : ℕ) (s : Bool) : ℕ :=
  ∑ h : Fin (2*a+1), ∑ k ∈ Finset.range (j+1),
    massTable (fun x ↦ decide (x ≤ height a h)) (some (height a h)) a 0 k *
    massTable (fun x ↦ decide (x < height a h)) none b (height a h+step s) (j-k)

open Classical in
theorem main :
    (∀ n (w : Path n), ∃ e : Fin n ≃ Fin n, ∀ t, (e t).val=rank w t) ∧
    (∀ n (j : Fin n), variance j = 1-(mean j)^2 ∧
      mean j = (∑ t : Fin n,
        ((countFromTable t.val (n-t.val-1) j.val true : ℝ) -
          (countFromTable t.val (n-t.val-1) j.val false : ℝ)))/(2:ℝ)^n) ∧
    (∀ n (j : Fin n), 0 ≤ ∑ k : Fin n with k ≤ j, mean k) ∧
    (∀ (score : ℤ → Bool) (goal : Option ℤ) (n : ℕ) (x : ℤ) (k : ℕ),
      massTable score goal n x k =
        (Finset.univ.filter (fun w : Path n ↦ accepts goal (location x w n) ∧
          occupation score x w=k)).card) ∧
    (∀ a b j s, countSign a b j s=countFromTable a b j s) := by
  sorry

end OMA.S_mo_71011
