import OMAStatements.S_mo_234014

open OMA.S_mo_234014

namespace BraidCounterexample

private abbrev a : Fin (3 - 1) × Bool := (0, true)
private abbrev b : Fin (3 - 1) × Bool := (1, true)
private abbrev ai : Fin (3 - 1) × Bool := (0, false)
private abbrev bi : Fin (3 - 1) × Bool := (1, false)

private def u : Word 3 := [a, bi, a]
private def w : Word 3 := [bi, ai]
private def v : Word 3 := [bi, ai, ai, b, b]

private theorem product_eq : evalWord u * evalWord w = evalWord v := by
  let x : Braid 3 := PresentedGroup.of 0
  let y : Braid 3 := PresentedGroup.of 1
  have braid : x * y * x = y * x * y := by
    apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (x := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0)
      (y := FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)
    exact ⟨0, 1, Or.inr ⟨rfl, rfl⟩⟩
  have conjugate : x * y * x⁻¹ = y⁻¹ * x * y := calc
    x * y * x⁻¹ = y⁻¹ * (y * x * y) * x⁻¹ := by group
    _ = y⁻¹ * (x * y * x) * x⁻¹ := by rw [braid]
    _ = y⁻¹ * x * y := by group
  have invConj : x * y⁻¹ * x⁻¹ = y⁻¹ * x⁻¹ * y := by
    simpa [mul_assoc] using congrArg Inv.inv conjugate
  change (x * (y⁻¹ * (x * 1))) * (y⁻¹ * (x⁻¹ * 1)) =
    y⁻¹ * (x⁻¹ * (x⁻¹ * (y * (y * 1))))
  calc
    _ = x * y⁻¹ * (x * y⁻¹ * x⁻¹) := by group
    _ = x * y⁻¹ * (y⁻¹ * x⁻¹ * y) := by rw [invConj]
    _ = (x * y⁻¹ * x⁻¹) * (x * y⁻¹ * x⁻¹) * y := by group
    _ = _ := by rw [invConj]; group

-- The two shears satisfy the braid relation. Their action on a single vector
-- distinguishes the short words needed to certify the three minimal lengths.
private def shear (i : Fin (3 - 1)) : Equiv.Perm (ℤ × ℤ) :=
  if i = 0 then
    { toFun := fun (x, y) => (x + y, y)
      invFun := fun (x, y) => (x - y, y)
      left_inv := by rintro ⟨x,y⟩; simp
      right_inv := by rintro ⟨x,y⟩; simp }
  else
    { toFun := fun (x, y) => (x, y - x)
      invFun := fun (x, y) => (x, y + x)
      left_inv := by rintro ⟨x,y⟩; simp
      right_inv := by rintro ⟨x,y⟩; simp }

private theorem shear_braid :
    shear 0 * shear 1 * shear 0 = shear 1 * shear 0 * shear 1 := by
  ext ⟨x, y⟩ <;> simp [Equiv.Perm.mul_apply, shear] <;> ring

private def action : Braid 3 →* Equiv.Perm (ℤ × ℤ) :=
  PresentedGroup.toGroup (f := shear) (by
    rintro r ⟨i, j, h⟩
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · omega
    · have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
      have hj : j = 1 := Fin.ext (by change j.val = 1; omega)
      subst i
      subst j
      simp [shear_braid])

private def wordAction : Word 3 → Equiv.Perm (ℤ × ℤ)
  | [] => 1
  | (i, pos) :: t => (if pos then shear i else (shear i)⁻¹) * wordAction t

private theorem action_eval (t : Word 3) : action (evalWord t) = wordAction t := by
  induction t with
  | nil => exact map_one _
  | cons x t ih =>
    obtain ⟨i, p⟩ := x
    cases p <;> simp [evalWord, wordAction, action] <;> exact ih

private def signature (t : Word 3) : ℤ × ℤ := wordAction t (1, 11)

private theorem signature_eq {t s : Word 3} (h : evalWord t = evalWord s) :
    signature t = signature s := by
  simp only [signature, ← action_eval, h]

private def words : ℕ → List (Word 3)
  | 0 => [[]]
  | k + 1 => [] :: [a, b, ai, bi].flatMap (fun x => (words k).map (x :: ·))

private theorem mem_words (k : ℕ) (t : Word 3) (h : t.length ≤ k) : t ∈ words k := by
  induction k generalizing t with
  | zero =>
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    simp [ht, words]
  | succ k ih =>
    cases t with
    | nil => simp [words]
    | cons x t =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨x, ?_, List.mem_map.mpr ⟨t, ih t (by simpa using h), rfl⟩⟩
      obtain ⟨i, p⟩ := x
      fin_cases i <;> cases p <;> decide

private theorem mem_matches {s t : Word 3} {k : ℕ}
    (he : evalWord t = evalWord s) (hl : t.length ≤ k) :
    t ∈ (words k).filter (fun z => signature z == signature s) :=
  List.mem_filter.mpr ⟨mem_words k t hl, beq_iff_eq.mpr (signature_eq he)⟩

private theorem upper_of_unique (s : Word 3)
    (h : (words s.length).filter (fun z => signature z == signature s) = [s]) :
    RT (evalWord s) ≤ longestRun s := by
  apply csSup_le'
  rintro k ⟨t, ht, rfl⟩
  have hm := mem_matches ht.1 (ht.2 s rfl)
  rw [h, List.mem_singleton] at hm
  exact hm ▸ le_rfl

private theorem run_le_length (t : Word 3) : longestRun t ≤ t.length := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    have h := (List.takeWhile_sublist (l := t) (· == x)).length_le
    simp only [longestRun, List.length_cons, max_le_iff]
    constructor
    · split <;> omega
    · omega

private theorem product_lower : 2 ≤ RT (evalWord v) := by
  have emptyMatches : (words 4).filter (fun z => signature z == signature v) = [] := by
    decide
  have hv : IsReducedFor v (evalWord v) := by
    refine ⟨rfl, fun t ht => ?_⟩
    by_contra! h
    have hm := mem_matches ht (show t.length ≤ 4 by change t.length < 5 at h; omega)
    simp [emptyMatches] at hm
  apply le_csSup
  · refine ⟨v.length, ?_⟩
    rintro k ⟨t, ht, rfl⟩
    exact (run_le_length t).trans (ht.2 v rfl)
  · exact ⟨v, hv, by decide⟩

end BraidCounterexample

open BraidCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234014.main) := by
  intro h
  have hu := upper_of_unique u (by decide)
  have hw := upper_of_unique w (by decide)
  have hp := h 3 (evalWord u) (evalWord w)
  rw [product_eq] at hp
  have hv := product_lower
  change RT (evalWord u) ≤ 1 at hu
  change RT (evalWord w) ≤ 0 at hw
  omega
