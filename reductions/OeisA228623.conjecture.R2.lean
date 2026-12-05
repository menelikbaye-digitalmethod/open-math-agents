import FormalConjectures.OEIS.«228623»
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Two smaller Toeplitz determinants for A228623

Credit: @William7743
Source: https://oeis.org/A228623
The parity and mod-three block observations were recorded in the project notes
by @fabiengrilleau. We prove the exact factorization, including multiplicities.
-/

namespace OMA.R_OeisA228623_conjecture_R2

private theorem residue {n : ℕ} (hn : 2 < n) (ho : Odd n) (i j : Fin n)
    (hp : (n+i.val-j.val).Prime) (hq : (n+j.val-i.val).Prime) :
    let d := if n % 3 ≠ 0 ∧ ¬ (2*n-3).Prime then 6 else 2
    i.val % d = j.val % d := by
  have hi := i.isLt
  have hj := j.isLt
  obtain ⟨k,hk⟩ := ho
  have p2 := (Nat.dvd_prime hp (m := 2)).mp
  have q2 := (Nat.dvd_prime hq (m := 2)).mp
  have htwo : i.val % 2 = j.val % 2 := by
    by_contra h
    have h₁ := p2 (by omega)
    have h₂ := q2 (by omega)
    omega
  dsimp only
  split_ifs with h
  · obtain ⟨hn3,he⟩ := h
    have p3 := (Nat.dvd_prime hp (m := 3)).mp
    have q3 := (Nat.dvd_prime hq (m := 3)).mp
    have hs : n+i.val-j.val ≠ 3 := by
      intro h
      exact he (by rwa [show 2*n-3 = n+j.val-i.val by omega])
    have ht : n+j.val-i.val ≠ 3 := by
      intro h
      exact he (by rwa [show 2*n-3 = n+i.val-j.val by omega])
    have hx : ¬ 3 ∣ n+i.val-j.val := fun h => by rcases p3 h with h | h <;> omega
    have hy : ¬ 3 ∣ n+j.val-i.val := fun h => by rcases q3 h with h | h <;> omega
    have nonzero (x : ℕ) (hh : ¬ 3 ∣ x) : (x : ZMod 3) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have rule : ∀ x u v : ZMod 3, x ≠ 0 → x+u-v ≠ 0 → x+v-u ≠ 0 → u=v := by decide
    have hx' := nonzero _ hx
    have hy' := nonzero _ hy
    push_cast [Nat.cast_sub (by omega : j.val ≤ n+i.val),
      Nat.cast_sub (by omega : i.val ≤ n+j.val)] at hx' hy'
    have hthree := rule n i.val j.val (nonzero _ (by omega)) hx' hy'
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp
      ⟨htwo, (ZMod.natCast_eq_natCast_iff _ _ _).mp hthree⟩
  · exact htwo

/-- The entries on a residue class do not depend on its common offset. -/
private theorem same_block {n d : ℕ} (h : d = 2 ∨ d = 6)
    (col : Fin n → Fin d) (hcol : ∀ i, (col i).val = i.val % d)
    (entry : ℕ → ℕ → ℤ) (shift : ∀ x y r, entry (x+r) (y+r) = entry x y)
    (r : Fin d) :
    let m := n/d + if r.val < n%d then 1 else 0
    let M : Matrix (Fin n) (Fin n) ℤ := fun i j => entry i.val j.val
    (M.toSquareBlock col r).det =
      (Matrix.of (fun i j : Fin m => entry (d*i.val) (d*j.val))).det := by
  let m := n/d + if r.val < n%d then 1 else 0
  let fiber : Fin m ≃ {i : Fin n // col i = r} := {
    toFun j := ⟨⟨d*j.val+r.val, by
      have hj := j.isLt; dsimp [m] at hj
      have hr := r.isLt
      rcases h with rfl | rfl <;> split_ifs at hj <;> omega⟩, by
      apply Fin.ext
      rw [hcol]
      change (d*j.val+r.val)%d = r.val
      have hr := r.isLt
      rcases h with rfl | rfl <;> omega⟩
    invFun i := ⟨i.val.val/d, by
      have hi := i.val.isLt
      have he := congrArg Fin.val i.property
      rw [hcol] at he
      dsimp [m]
      rcases h with rfl | rfl <;> split_ifs <;> omega⟩
    left_inv j := by
      apply Fin.ext
      change (d*j.val+r.val)/d = j.val
      have hr := r.isLt
      rcases h with rfl | rfl <;> omega
    right_inv i := by
      apply Subtype.ext
      apply Fin.ext
      change d*(i.val.val/d)+r.val = i.val.val
      have he := congrArg Fin.val i.property
      rw [hcol] at he
      rcases h with rfl | rfl <;> omega
  }
  dsimp only
  rw [← Matrix.det_submatrix_equiv_self fiber]
  congr 1
  ext i j
  exact shift _ _ _

private theorem multiplicities (n d : ℕ) (h : d = 2 ∨ d = 6) (A B : ℤ) :
    (∏ r : Fin d, if r.val < n%d then B else A) = A^(d-n%d)*B^(n%d) := by
  rcases h with rfl | rfl
  · have hm := Nat.mod_lt n (by decide : 0 < 2)
    generalize n%2 = k at *
    interval_cases k <;> simp [Fin.prod_univ_succ]
    ring
  · have hm := Nat.mod_lt n (by decide : 0 < 6)
    generalize n%6 = k at *
    interval_cases k <;> simp [Fin.prod_univ_succ] <;> ring

theorem factorization (n : ℕ) (hn : 2 < n) (ho : Odd n) :
    let d := if n % 3 ≠ 0 ∧ ¬ (2*n-3).Prime then 6 else 2
    let T (m : ℕ) := Matrix.of (fun i j : Fin m =>
      if (n+d*i.val-d*j.val).Prime ∧ (n+d*j.val-d*i.val).Prime then (1 : ℤ) else 0)
    OeisA228623.a n = (T (n/d)).det^(d-n%d) * (T (n/d+1)).det^(n%d) := by
  let d := if n % 3 ≠ 0 ∧ ¬ (2*n-3).Prime then 6 else 2
  have hd : d = 2 ∨ d = 6 := by dsimp [d]; split_ifs <;> simp
  let entry := fun x y : ℕ =>
    if (n+x-y).Prime ∧ (n+y-x).Prime then (1 : ℤ) else 0
  have shift (x y r : ℕ) : entry (x+r) (y+r) = entry x y := by
    simp [entry, show n+(x+r)-(y+r) = n+x-y by omega,
      show n+(y+r)-(x+r) = n+y-x by omega]
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => entry i.val j.val
  let T (m : ℕ) := Matrix.of (fun i j : Fin m => entry (d*i.val) (d*j.val))
  let col : Fin n → Fin d := fun i => ⟨i.val%d, Nat.mod_lt _ (by omega)⟩
  have htri : M.BlockTriangular col := by
    intro i j hlt
    simp only [M,entry,ite_eq_right_iff]
    intro ⟨hp,hq⟩
    have h := residue hn ho i j hp hq
    exact False.elim ((ne_of_lt hlt) (Fin.ext h.symm))
  change M.det = (T (n/d)).det^(d-n%d) * (T (n/d+1)).det^(n%d)
  rw [htri.det_fintype]
  have hb (r : Fin d) : (M.toSquareBlock col r).det =
      (T (n/d + if r.val < n%d then 1 else 0)).det :=
    same_block hd col (fun _ => rfl) entry shift r
  simp_rw [hb]
  convert multiplicities n d hd (T (n/d)).det (T (n/d+1)).det using 1
  apply Finset.prod_congr rfl
  intro r _
  by_cases hr : r.val < n % d
  · exact (congrArg (fun m => (T m).det)
        (show n/d + (if r.val < n%d then 1 else 0) = n/d+1 by rw [if_pos hr])).trans
      (if_pos hr).symm
  · exact (congrArg (fun m => (T m).det)
        (show n/d + (if r.val < n%d then 1 else 0) = n/d by simp [hr])).trans
      (if_neg hr).symm

/-- Nonvanishing for the shorter residue classes. -/
def H1 : Prop := ∀ n : ℕ, 120 < n → Odd n →
    let d := if n % 3 ≠ 0 ∧ ¬ (2*n-3).Prime then 6 else 2
    let m := n/d
    (Matrix.of (fun i j : Fin m =>
      if (n+d*i.val-d*j.val).Prime ∧ (n+d*j.val-d*i.val).Prime then (1 : ℤ) else 0)).det ≠ 0

/-- Nonvanishing for the longer classes, which have one extra index. -/
def H2 : Prop := ∀ n : ℕ, 120 < n → Odd n →
    let d := if n % 3 ≠ 0 ∧ ¬ (2*n-3).Prime then 6 else 2
    let m := n/d+1
    (Matrix.of (fun i j : Fin m =>
      if (n+d*i.val-d*j.val).Prime ∧ (n+d*j.val-d*i.val).Prime then (1 : ℤ) else 0)).det ≠ 0

theorem main : H1 → H2 → type_of% @OeisA228623.conjecture := by
  intro h₁ h₂ n hn ho
  rw [factorization n (by omega) ho]
  exact mul_ne_zero (pow_ne_zero _ (h₁ n hn ho)) (pow_ne_zero _ (h₂ n hn ho))

end OMA.R_OeisA228623_conjecture_R2
