import OMAStatements.S_mo_214515

open OMA.S_mo_214515
open scoped BigOperators

abbrev divisionGroup {D : Type} (d : D → D → D) (hd : diag d)
    (hu : unit d) (hm : medial d) (x₀ : D) : CommGroup D := by
  let e := d x₀ x₀
  have hdiag (x : D) : d x x = e := hd x x₀
  have hunit (x : D) : d x e = x := hu x x₀
  let i := d e
  have hi (x : D) : i (i x) = x := by
    change d e (d e x) = x
    calc
      d e (d e x) = d (d x x) (d e x) := by rw [hdiag]
      _ = d (d x e) (d x x) := hm x x e x
      _ = x := by rw [hdiag, hunit, hunit]
  have hidiv (x y : D) : i (d x y) = d (i x) (i y) := by
    change d e (d x y) = d (d e x) (d e y)
    simpa only [hdiag] using hm e e x y
  let m (x y : D) := d x (i y)
  refine
    { mul := m
      one := e
      inv := i
      div := d
      mul_assoc := ?_
      one_mul := hi
      mul_one := ?_
      inv_mul_cancel := fun x => hdiag (i x)
      div_eq_mul_inv := ?_
      mul_comm := ?_ }
  · intro x y z
    change d (d x (i y)) (d e z) = d x (i (d y (i z)))
    rw [hm x (i y) e z, hunit, hidiv, hi]
  · intro x
    change d x (d e e) = x
    rw [hdiag, hunit]
  · intro x y
    change d x y = d x (i (i y))
    rw [hi]
  · intro x y
    change d x (d e y) = d y (d e x)
    have hswap : d (d e x) y = d (d e y) x := by
      simpa only [hunit] using hm e x y e
    calc
      d x (d e y) = d (d e (d e x)) (d e y) := by
        rw [show d e (d e x) = x from hi x]
      _ = d (d e e) (d (d e x) y) := hm e (d e x) e y
      _ = d (d e e) (d (d e y) x) := congrArg (d (d e e)) hswap
      _ = d (d e (d e y)) (d e x) := (hm e (d e y) e x).symm
      _ = d y (d e x) := by rw [show d e (d e y) = y from hi y]

def weight {n : ℕ} : Expr n → Fin n → ℤ
  | .var j, i => if j = i then 1 else 0
  | .quot s t, i => weight s i - weight t i

theorem eval_group {n : ℕ} {D : Type} [CommGroup D] (v : Fin n → D) (s : Expr n) :
    s.eval (· / ·) v = ∏ i, v i ^ weight s i := by
  induction s with
  | var j =>
    symm
    rw [Finset.prod_eq_single j]
    · simp [weight, Expr.eval]
    · intro b _ hb
      simp [weight, Ne.symm hb]
    · simp
  | quot s t hs ht =>
    simp only [Expr.eval, hs, ht, weight, zpow_sub, ← div_eq_mul_inv, Finset.prod_div_distrib]

theorem eval_rat_coordinate {n : ℕ} (j : Fin n) (s : Expr n) :
    (s.eval positiveDiv (fun i => if i = j then ⟨2, by norm_num⟩ else ⟨1, by norm_num⟩)).val =
      (2 : ℚ) ^ weight s j := by
  induction s with
  | var i =>
    by_cases h : i = j <;> simp [Expr.eval, weight, h]
  | quot s t hs ht =>
    simp only [Expr.eval, positiveDiv, hs, ht, weight]
    exact (zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0) _ _).symm

theorem OMA.solution : type_of% @OMA.S_mo_214515.main := by
  have hq : diag positiveDiv ∧ unit positiveDiv ∧ medial positiveDiv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      apply Subtype.ext
      change a.val / a.val = b.val / b.val
      rw [div_self (ne_of_gt a.property), div_self (ne_of_gt b.property)]
    · intro a b
      apply Subtype.ext
      change a.val / (b.val / b.val) = a.val
      rw [div_self (ne_of_gt b.property), div_one]
    · intro a b c e
      apply Subtype.ext
      change (a.val / b.val) / (c.val / e.val) = (a.val / c.val) / (b.val / e.val)
      field_simp [ne_of_gt a.property, ne_of_gt b.property, ne_of_gt c.property,
        ne_of_gt e.property]
  refine ⟨hq, ?_, ?_, ?_, ?_⟩
  · intro n s t
    constructor
    · intro h D d hd hu hm v
      have hweights (j : Fin n) : weight s j = weight t j := by
        have he := congrArg Subtype.val
          (h (fun i => if i = j then ⟨2, by norm_num⟩ else ⟨1, by norm_num⟩))
        rw [eval_rat_coordinate, eval_rat_coordinate] at he
        exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) he
      let _ : CommGroup D := divisionGroup d hd hu hm (s.eval d v)
      change s.eval (· / ·) v = t.eval (· / ·) v
      rw [eval_group, eval_group]
      exact Finset.prod_congr rfl (fun j _ => by rw [hweights j])
    · intro h
      exact h PositiveRat positiveDiv hq.1 hq.2.1 hq.2.2
  · refine ⟨Bool, fun a _ => a, ?_, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    intro h
    cases h false true
  · refine ⟨Bool, fun _ _ => false, fun _ _ => rfl, ?_, fun _ _ _ _ => rfl⟩
    intro h
    cases h true false
  · refine ⟨Equiv.Perm (Fin 3), (· / ·), ?_, ?_, ?_⟩
    · intro a b
      simp
    · intro a b
      simp
    · intro h
      have hf := h 1 (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) 1
      exact (by decide : ¬ _) (congrArg (fun f : Equiv.Perm (Fin 3) => f 0) hf)
