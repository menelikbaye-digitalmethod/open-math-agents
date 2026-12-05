import OMAStatements.S_mo_458246
import Mathlib
open OMA.S_mo_458246
private lemma scaleNS {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (E : Mat n) (k : ℤ) (hk : k ≠ 0) : IsNS J (k • E) ↔ IsNS J E := by
  have hmap : (k • E).map (Int.cast : ℤ → ℝ) = (k : ℝ) • E.map (Int.cast : ℤ → ℝ) := by
    ext i j
    change ((k * E i j : ℤ) : ℝ) = (k : ℝ) * (E i j : ℝ)
    exact Int.cast_mul ..
  unfold IsNS
  rw [Matrix.transpose_smul, ← smul_neg, hmap, Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · rintro ⟨h,g⟩
    constructor
    · ext i j; exact mul_left_cancel₀ hk (congrFun (congrFun h i) j)
    · ext i j; exact mul_left_cancel₀ (by exact_mod_cast hk : (k:ℝ) ≠ 0) (congrFun (congrFun g i) j)
  · rintro ⟨h,g⟩; exact ⟨congrArg _ h, congrArg _ g⟩
theorem OMA.solution : type_of% @OMA.S_mo_458246.main := by
  intro n m J _ v hv L hr
  have inc : ∀ E ∈ L, IsNS J E := by
    intro E h
    induction h using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hv i
    | zero => simp [IsNS, Matrix.map_zero]
    | add x y _ _ hx hy =>
      have eqn : (x+y).map (Int.cast : ℤ → ℝ) = x.map Int.cast + y.map Int.cast := by ext; simp [Matrix.map_apply]
      exact ⟨by rw [Matrix.transpose_add, hx.1, hy.1, neg_add], by rw [eqn, Matrix.mul_add, Matrix.add_mul, hx.2, hy.2]⟩
    | smul k x _ hx =>
      by_cases hk : k = 0
      · subst k; simp [IsNS, Matrix.map_zero]
      · exact (scaleNS J x k hk).2 hx
  have crit : (∀ E, IsNS J E ↔ E ∈ L) ↔ ∀ (E : Mat n) (k : ℤ), k ≠ 0 → k • E ∈ L → E ∈ L := by
    constructor
    · intro h E k hk hm; exact (h E).1 ((scaleNS J E k hk).1 (inc _ hm))
    · intro h E; refine ⟨?_, inc E⟩; intro he; obtain ⟨k,hk,hm⟩ := hr E he; exact h E k hk hm
  refine ⟨crit, ?_⟩
  intro B d hd
  rw [crit]
  constructor
  · intro sat i hi
    let E := B.symm (Pi.single i 1)
    have he : B E = Pi.single i 1 := B.apply_symm_apply _
    have hm : d i • E ∈ L := (hd _).2 (by
      intro j; rw [map_smul, he]; by_cases h : i = j
      · subst j; simp
      · simp [Pi.single_eq_of_ne (Ne.symm h)])
    have hh := (hd E).1 (sat E _ hi hm) i
    rw [he, Pi.single_eq_same] at hh
    exact isUnit_of_dvd_one hh
  · intro units E k hk hm
    apply (hd E).2; intro i
    by_cases hi : d i = 0
    · have hh := (hd _).1 hm i
      rw [hi, zero_dvd_iff, map_smul] at hh
      change k * B E i = 0 at hh
      rw [hi, zero_dvd_iff]; exact (mul_eq_zero.mp hh).resolve_left hk
    · exact (units i hi).dvd
