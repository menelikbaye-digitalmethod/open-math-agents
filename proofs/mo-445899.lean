import OMAStatements.S_mo_445899
import Mathlib
open MvPolynomial OMA.S_mo_445899
private theorem squareSumZero {ι : Type*} [Fintype ι] (f : ι → ℚ) : (∑ i, (f i)^2) = 0 ↔ ∀ i, f i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))]
  simp
private theorem litZero (a b : Bool) : (if b then 1 - (if a then (1 : ℚ) else 0) else (if a then 1 else 0)) = 0 ↔ a = b := by
  cases a <;> cases b <;> norm_num
private theorem encoding {n k N : ℕ} (cs : Fin k → Fin 3 → Fin n × Bool) (x : Vars n → ℚ) : eval x (publicPoly cs N) = 0 ↔ (∃ a, Satisfies cs a ∧ x = encode a) ∨ ∃ j < N, x = oldPoint j := by
  classical
  let v := fun i : Fin n => x (some i)
  let l := fun p : Fin n × Bool => if p.2 then 1 - v p.1 else v p.1
  simp only [publicPoly, map_mul, map_add, map_pow, map_sum, map_prod, map_sub, map_one, eval_X, eval_C, apply_ite (eval x), mul_eq_zero]
  change (x none ^ 2 + (∑ i, (v i * (v i - 1))^2) + (∑ j, (∏ r, l (cs j r))^2) = 0 ∨ (∏ j ∈ Finset.range N, (x none - ((j : ℚ) + 1)))^2 + (∑ i, (v i)^2) = 0) ↔ _
  have hA : 0 ≤ ∑ i, (v i * (v i - 1))^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ ∑ j, (∏ r, l (cs j r))^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) hA) hB, add_eq_zero_iff_of_nonneg (sq_nonneg _) hA, add_eq_zero_iff_of_nonneg (sq_nonneg _) hC, squareSumZero, squareSumZero, squareSumZero]
  simp only [pow_eq_zero_iff (by decide : 2 ≠ 0), mul_eq_zero, sub_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro (⟨⟨hz, hv⟩, hl⟩ | ⟨⟨j, hj, hjx⟩, hv⟩)
    · left
      let a : Fin n → Bool := fun i => decide (v i = 1)
      have henc : x = encode a := by
        funext i
        cases i with
        | none => exact hz
        | some i => rcases hv i with hi | hi <;> simp [encode, a, hi, v] at *
      refine ⟨a, ?_, henc⟩
      intro j
      obtain ⟨r, hr⟩ := hl j
      refine ⟨r, (litZero _ _).mp ?_⟩
      simpa only [l, v, henc, encode] using hr
    · right
      refine ⟨j, hj, ?_⟩
      funext i
      cases i with
      | none => exact hjx
      | some i => exact hv i
  · rintro (⟨a, haSat, rfl⟩ | ⟨j, hj, rfl⟩)
    · left
      refine ⟨⟨rfl, ?_⟩, ?_⟩
      · intro i; cases h : a i <;> simp [v, encode, h]
      · intro j
        obtain ⟨r, hr⟩ := haSat j
        exact ⟨r, (litZero _ _).mpr hr⟩
    · right; exact ⟨⟨j, hj, rfl⟩, fun _ => rfl⟩
private theorem shiftedDecomposition {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℚ) (a : σ → ℚ) (hp : eval a p = 0) : ∃ g : σ → MvPolynomial σ ℚ, p = ∑ i, g i * (X i - C (a i)) := by
  let L : σ → MvPolynomial σ ℚ := fun i => X i - C (a i)
  let I := Ideal.span (Set.range L)
  have aux (q : MvPolynomial σ ℚ) : q - C (eval a q) ∈ I := by
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simpa only [map_add, add_sub_add_comm] using I.add_mem hp hq
    | mul_X p j hp =>
      have hl : L j ∈ I := Ideal.subset_span ⟨j, rfl⟩
      have hh := I.add_mem (I.mul_mem_left (X j) hp) (I.mul_mem_left (C (eval a p)) hl)
      convert hh using 1
      simp only [L, map_mul, eval_X]
      ring
  have h : p ∈ Ideal.span (Set.range L) := by simpa [hp] using aux p
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  exact ⟨g, hg.symm⟩
theorem OMA.solution : type_of% @OMA.S_mo_445899.main := by
  intro n k N m cs
  dsimp only
  have h (y : Fin m → ℚ) (x : Vars n → ℚ) : eval (Sum.elim x y) (rename Sum.inl (publicPoly cs N)) = 0 ↔ (∃ a, Satisfies cs a ∧ x = encode a) ∨ ∃ j < N, x = oldPoint j := by
    rw [eval_rename]
    exact encoding cs x
  have distinct (a : Fin n → Bool) (j : ℕ) : encode a ≠ oldPoint j := by
    intro he
    have hz := congrFun he none
    change (0 : ℚ) = (j : ℚ) + 1 at hz
    have hpos : (0 : ℚ) < (j : ℚ) + 1 := by positivity
    linarith
  constructor
  · intro i j hij
    have hh := congrFun hij none
    change (i : ℚ) + 1 = (j : ℚ) + 1 at hh
    exact_mod_cast add_right_cancel hh
  constructor
  · exact h
  constructor
  · intro y
    constructor
    · rintro ⟨x, hx, hn⟩
      rcases (h y x).mp hx with ⟨a, ha, _⟩ | ⟨j, hj, he⟩
      · exact ⟨a, ha⟩
      · exact (hn j hj he).elim
    · rintro ⟨a, ha⟩
      exact ⟨encode a, (h y _).mpr (Or.inl ⟨a, ha, rfl⟩), fun j _ => distinct a j⟩
  · intro a ha
    have hp : eval (encode a) (publicPoly cs N) = 0 := (encoding cs _).mpr (Or.inl ⟨a, ha, rfl⟩)
    obtain ⟨g, hg⟩ := shiftedDecomposition _ _ hp
    refine ⟨fun i => rename Sum.inl (g i), ?_, ?_⟩
    · convert congrArg (rename (R := ℚ) (Sum.inl : Vars n → Vars n ⊕ Fin m)) hg using 1
      simp [map_sum, sub_eq_add_neg]
    · intro y x
      simp only [map_add, eval_X, Sum.elim_inl, eval_C, ← sub_eq_add_neg, sub_eq_zero]
      exact ⟨fun hh => funext hh, fun hh i => congrFun hh i⟩
