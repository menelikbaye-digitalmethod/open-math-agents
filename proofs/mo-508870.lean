import OMAStatements.S_mo_508870
import Mathlib

open OMA.S_mo_508870

private theorem order_mul {F P : Type} [Field F] (v : Principal F P) (f g : Fˣ) (p : P) :
    (v (f*g)).toAdd p = (v f).toAdd p + (v g).toAdd p := by
  rw [map_mul]
  rfl

open Classical in
private theorem auxiliary {F P : Type} [Field F] (v : Principal F P) (D : P → ℝ)
    (A : Finset P) (h : ∀ p ∈ A, ∃ n : ℕ, ∃ f : Fˣ,
      sections v D n f ∧ 1 ≤ ((v f).toAdd p : ℝ) + n * D p) :
    ∃ n : ℕ, ∃ f : Fˣ, ∀ p, (if p ∈ A then 1 else 0) ≤ ((v f).toAdd p : ℝ) + n * D p := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, fun p => ?_⟩
    simp
  | @insert a A ha ih =>
    obtain ⟨n, f, hf⟩ := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    obtain ⟨m, g, hg, hga⟩ := h a (Finset.mem_insert_self a A)
    refine ⟨n+m, f*g, fun p => ?_⟩
    rw [order_mul, Int.cast_add, Nat.cast_add, add_mul]
    have hp := hf p
    have hgp := hg p
    by_cases he : p = a
    · subst p
      simp [ha] at hp ⊢
      linarith
    · by_cases hm : p ∈ A <;> simp [he, hm] at hp ⊢ <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_508870.main := by
  classical
  intro k F P _ _ _ _ v D A r hr hbase hvert
  obtain ⟨n, f, hf⟩ := auxiliary v D A (fun p hp => by
    obtain ⟨j, _, g, hg, hg'⟩ := hvert p hp
    exact ⟨j*r, g, hg, hg'⟩)
  refine ⟨1 / ((n : ℝ)+1), by positivity, ?_⟩
  intro ε hε he
  let E : P → ℝ := fun p => D p - ε * (if p ∈ A then 1 else 0)
  have hn : ε * ((n : ℝ)+1) ≤ 1 := by
    exact le_of_lt ((lt_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mp he)
  have liftSection (m : ℕ) (g : Fˣ) (hg : sections v D m g) :
      sections v E (m + m*n) (g*f^m) := by
    intro p
    have ho : (v (f ^ m)).toAdd p = (m : ℤ) * (v f).toAdd p := by
      rw [map_pow]
      change (m • (v f).toAdd) p = _
      rw [Finsupp.smul_apply, nsmul_eq_mul]
    have hg' := hg p
    have hf' := hf p
    rw [order_mul, ho, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
    dsimp [E]
    by_cases hp : p ∈ A <;> simp [hp] at hf' ⊢
    · have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr (hn.trans hf'))
      nlinarith only [h, hg']
    · have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hf'
      nlinarith only [h, hg']
  have down (m : ℕ) (g : Fˣ) (hg : sections v E m g) : sections v D m g := by
    intro p
    have hh := hg p
    dsimp [E] at hh
    by_cases hp : p ∈ A <;> simp [hp] at hh
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hε]
    · exact hh
  obtain ⟨b, hb⟩ := hbase
  refine ⟨⟨r+r*n, by omega, b*f^r, liftSection r b hb⟩, ?_⟩
  change iitakaField (k := k) v E = iitakaField (k := k) v D
  apply le_antisymm <;> apply Subfield.closure_mono
  · rintro x (hx | ⟨m, hm, g, j, hg, hj, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨m, hm, g, j, down m g hg, down m j hj, rfl⟩
  · rintro x (hx | ⟨m, hm, g, j, hg, hj, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨m+m*n, by omega, g*f^m, j*f^m,
        liftSection m g hg, liftSection m j hj, by congr 1; simp⟩
