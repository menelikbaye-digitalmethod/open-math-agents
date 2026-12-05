import OMAStatements.S_mo_450815
import Mathlib

open OMA.S_mo_450815

/-!
Disproof.  The exercise is false as stated (the asker later reports the same; the counterexample
relayed in the question, with open sets `ℝ × (r, ∞)`, is not `T_1`, so we use a corrected one).

`G = Multiplicative ℝ × Equiv.Perm (Fin 3)` with level `φ g = toAdd g.1`, a homomorphism to `ℝ`.
A set `U` is open when every `g ∈ U` has some `ε > 0` such that every `h` with
`φ g < φ h < φ g + ε` lies in `U` (a Sorgenfrey-type topology on the levels, where a point is
isolated inside its own level).  This is `T_1`, multiplication is jointly continuous
(if `(a', b') ≠ (a, b)` lie in such neighbourhoods then `φ (a' b')` lies strictly above `φ (a b)`
and close to it), and `H = Multiplicative ℝ × {1}` is a dense abelian subgroup, while `G` is not
commutative because `Equiv.Perm (Fin 3)` is not.
-/

namespace HV12d450815

abbrev G := Multiplicative ℝ × Equiv.Perm (Fin 3)

def lv (g : G) : ℝ := Multiplicative.toAdd g.1

theorem lv_mul (a b : G) : lv (a * b) = lv a + lv b := by
  simp [lv]

def Op (U : Set G) : Prop :=
  ∀ g ∈ U, ∃ ε : ℝ, 0 < ε ∧ ∀ h : G, lv g < lv h → lv h < lv g + ε → h ∈ U

def T : TopologicalSpace G where
  IsOpen := Op
  isOpen_univ := fun g _ => ⟨1, one_pos, fun h _ _ => Set.mem_univ h⟩
  isOpen_inter := by
    intro s t hs ht g hg
    obtain ⟨e1, he1, h1⟩ := hs g hg.1
    obtain ⟨e2, he2, h2⟩ := ht g hg.2
    refine ⟨min e1 e2, lt_min he1 he2, fun h a b => ⟨h1 h a ?_, h2 h a ?_⟩⟩
    · linarith [min_le_left e1 e2]
    · linarith [min_le_right e1 e2]
  isOpen_sUnion := by
    intro S hS g hg
    obtain ⟨t, ht, hgt⟩ := Set.mem_sUnion.mp hg
    obtain ⟨e, he, h1⟩ := hS t ht g hgt
    exact ⟨e, he, fun h a b => Set.mem_sUnion.mpr ⟨t, ht, h1 h a b⟩⟩

/-- The basic neighbourhood of `g`. -/
def N (g : G) (d : ℝ) : Set G := {h | h = g ∨ (lv g < lv h ∧ lv h < lv g + d)}

theorem N_open (g : G) (d : ℝ) (hd : 0 < d) : Op (N g d) := by
  intro x hx
  rcases hx with rfl | ⟨h1, h2⟩
  · exact ⟨d, hd, fun h a b => Or.inr ⟨a, b⟩⟩
  · refine ⟨lv g + d - lv x, by linarith, fun h a b => Or.inr ⟨by linarith, by linarith⟩⟩

theorem N_le (g h : G) (d : ℝ) (hd : 0 < d) (hh : h ∈ N g d) : lv g ≤ lv h ∧ lv h < lv g + d ∧
    (h ≠ g → lv g < lv h) := by
  rcases hh with rfl | ⟨h1, h2⟩
  · exact ⟨le_refl _, by linarith, fun h => absurd rfl h⟩
  · exact ⟨h1.le, h2, fun _ => h1⟩

end HV12d450815

open HV12d450815 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450815.main) := by
  intro hmain
  let _ : TopologicalSpace G := T
  have hT1 : T1Space G := by
    refine ⟨fun g => ?_⟩
    rw [← isOpen_compl_iff]
    show Op (({g} : Set G)ᶜ)
    intro x hx
    have hx' : x ≠ g := hx
    by_cases hlt : lv x < lv g
    · refine ⟨lv g - lv x, by linarith, fun h a b => ?_⟩
      intro hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      linarith
    · refine ⟨1, one_pos, fun h a _ => ?_⟩
      intro hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      linarith
  have hCM : ContinuousMul G := by
    refine ⟨continuous_def.mpr fun U hU => ?_⟩
    rw [isOpen_prod_iff]
    intro a b hab
    obtain ⟨e, he, h1⟩ := hU (a * b) hab
    refine ⟨N a (e / 2), N b (e / 2), N_open a _ (by linarith), N_open b _ (by linarith),
      Or.inl rfl, Or.inl rfl, ?_⟩
    rintro ⟨a', b'⟩ ⟨ha, hb⟩
    show a' * b' ∈ U
    obtain ⟨a1, a2, a3⟩ := N_le a a' _ (by linarith) ha
    obtain ⟨b1, b2, b3⟩ := N_le b b' _ (by linarith) hb
    by_cases hA : a' = a
    · by_cases hB : b' = b
      · subst hA; subst hB; exact hab
      · have := b3 hB
        apply h1 <;> rw [lv_mul, lv_mul] <;> linarith
    · have := a3 hA
      apply h1 <;> rw [lv_mul, lv_mul] <;> linarith
  let H : Subgroup G := (MonoidHom.inl (Multiplicative ℝ) (Equiv.Perm (Fin 3))).range
  have hdense : Dense (H : Set G) := by
    rw [dense_iff_inter_open]
    rintro U hU ⟨g, hg⟩
    obtain ⟨e, he, h1⟩ := hU g hg
    refine ⟨(Multiplicative.ofAdd (lv g + e / 2), 1), h1 _ ?_ ?_, ⟨_, rfl⟩⟩
    · show lv g < Multiplicative.toAdd (Multiplicative.ofAdd (lv g + e / 2))
      simp only [toAdd_ofAdd]; linarith
    · show Multiplicative.toAdd (Multiplicative.ofAdd (lv g + e / 2)) < lv g + e
      simp only [toAdd_ofAdd]; linarith
  have hab : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp only [MonoidHom.inl_apply, Prod.mk_mul_mk, mul_one, Prod.mk.injEq, and_true]
    exact mul_comm x y
  have key := hmain G H hdense hab ((1 : Multiplicative ℝ), Equiv.swap 0 1)
    ((1 : Multiplicative ℝ), Equiv.swap 1 2)
  simp only [Prod.mk_mul_mk, mul_one, Prod.mk.injEq, true_and] at key
  revert key
  decide
