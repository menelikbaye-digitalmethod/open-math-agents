import OMAStatements.S_mo_347627
import Mathlib

namespace OMA.S_mo_347627

private theorem cartan_zero (x : Lattice) (h : ∀ i, cartan x i ≤ 0) :
    ∀ i, cartan x i = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  have h6 := h 6; have h7 := h 7; have h8 := h 8
  change 2*x 0-x 1 ≤ 0 at h0
  change 2*x 1-x 0-x 2 ≤ 0 at h1
  change 2*x 2-x 1-x 3-x 8 ≤ 0 at h2
  change 2*x 3-x 2-x 4 ≤ 0 at h3
  change 2*x 4-x 3-x 5 ≤ 0 at h4
  change 2*x 5-x 4-x 6 ≤ 0 at h5
  change 2*x 6-x 5-x 7 ≤ 0 at h6
  change 2*x 7-x 6 ≤ 0 at h7
  change 2*x 8-x 2 ≤ 0 at h8
  intro i
  fin_cases i <;> dsimp [cartan] <;> omega

private theorem kernel (x : Lattice) (h : ∀ i, cartan x i = 0) : x = mult (x 7) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  have h6 := h 6; have h7 := h 7; have h8 := h 8
  change 2*x 0-x 1 = 0 at h0
  change 2*x 1-x 0-x 2 = 0 at h1
  change 2*x 2-x 1-x 3-x 8 = 0 at h2
  change 2*x 3-x 2-x 4 = 0 at h3
  change 2*x 4-x 3-x 5 = 0 at h4
  change 2*x 5-x 4-x 6 = 0 at h5
  change 2*x 6-x 5-x 7 = 0 at h6
  change 2*x 7-x 6 = 0 at h7
  change 2*x 8-x 2 = 0 at h8
  funext i
  fin_cases i <;> dsimp [mult, gamma] <;> omega

private theorem mult_cartan (k : ℤ) (i : Fin 9) : cartan (mult k) i = 0 := by
  fin_cases i <;> dsimp [cartan, mult, gamma] <;> ring

private theorem neg_mult (k : ℤ) : -(mult k) = mult (-k) := by
  funext i
  change -(k * gamma i) = (-k) * gamma i
  ring

private theorem full_connected (x : Lattice) (hn : ∀ i, x i ≠ 0) : connectedSupport x := by
  let R : Fin 9 → Fin 9 → Prop := fun a b => adj a b ∧ x a ≠ 0 ∧ x b ≠ 0
  have symm : Symmetric R := by
    intro a b h
    rcases h with ⟨h, -, -⟩
    exact ⟨by unfold adj at *; tauto, hn b, hn a⟩
  have step (a b : Fin 9) (h : adj a b) : Relation.ReflTransGen R a b :=
    Relation.ReflTransGen.single ⟨h, hn a, hn b⟩
  have p1 : Relation.ReflTransGen R 0 1 := step 0 1 (by norm_num [adj])
  have p2 : Relation.ReflTransGen R 0 2 := p1.trans (step 1 2 (by norm_num [adj]))
  have p3 : Relation.ReflTransGen R 0 3 := p2.trans (step 2 3 (by norm_num [adj]))
  have p4 : Relation.ReflTransGen R 0 4 := p3.trans (step 3 4 (by norm_num [adj]))
  have p5 : Relation.ReflTransGen R 0 5 := p4.trans (step 4 5 (by norm_num [adj]))
  have p6 : Relation.ReflTransGen R 0 6 := p5.trans (step 5 6 (by norm_num [adj]))
  have p7 : Relation.ReflTransGen R 0 7 := p6.trans (step 6 7 (by norm_num [adj]))
  have p8 : Relation.ReflTransGen R 0 8 := p2.trans (step 2 8 (by norm_num [adj]))
  have p (i : Fin 9) : Relation.ReflTransGen R 0 i := by
    fin_cases i <;> first | exact Relation.ReflTransGen.refl | assumption
  intro i j _ _
  have rev (a b : Fin 9) (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (symm h)).trans ih
  exact (rev 0 i (p i)).trans (p j)

private theorem pos_class (x : Lattice) : PositiveImaginary x ↔ ∃ k : ℤ, 0 < k ∧ x = mult k := by
  constructor
  · intro h
    induction h with
    | @base x h =>
      obtain ⟨hn, hp, _, hc⟩ := h
      have he := kernel x (cartan_zero x hc)
      refine ⟨x 7, lt_of_le_of_ne (hp 7) ?_, he⟩
      intro hz
      apply hn
      rw [he, ← hz]
      funext i
      exact zero_mul _
    | step i _ ih =>
      obtain ⟨k, hk, rfl⟩ := ih
      refine ⟨k, hk, ?_⟩
      funext j
      simp [reflect, mult_cartan]
  · rintro ⟨k, hk, rfl⟩
    have hg (i : Fin 9) : 0 < gamma i := by fin_cases i <;> decide
    have hp (i : Fin 9) : 0 < mult k i := mul_pos hk (hg i)
    refine .base ⟨?_, fun i => (hp i).le, full_connected _ (fun i => (hp i).ne'), ?_⟩
    · intro h
      have h0 := hp 0
      rw [h] at h0
      exact (lt_irrefl (0 : ℤ)) h0
    · intro i
      rw [mult_cartan]

end OMA.S_mo_347627

open OMA.S_mo_347627 in
theorem OMA.solution : type_of% @OMA.S_mo_347627.main := by
  constructor
  · intro x
    unfold Imaginary
    rw [pos_class, pos_class]
    constructor
    · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
      · exact ⟨k, hk.ne', h⟩
      · exact ⟨-k, neg_ne_zero.mpr hk.ne', by rw [← neg_mult, ← h, neg_neg]⟩
    · rintro ⟨k, hk, rfl⟩
      rcases lt_or_gt_of_ne hk with h | h
      · exact Or.inr ⟨-k, by omega, neg_mult k⟩
      · exact Or.inl ⟨k, h, rfl⟩
  · intro k
    change k * 3 = 3 * k
    ring
