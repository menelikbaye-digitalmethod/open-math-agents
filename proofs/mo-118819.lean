import OMAStatements.S_mo_118819

namespace OMA.P_mo_118819

open OMA.S_mo_118819

private lemma directRel_equivalence {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    (X : ι → Type*) (map : ∀ {i j : ι}, i ≤ j → X i → X j)
    (hcomp : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : X i),
      map hjk (map hij x) = map (hij.trans hjk) x) :
    Equivalence (DirectRel X map) where
  refl a := ⟨a.1, le_refl a.1, le_refl a.1, rfl⟩
  symm h := by
    rcases h with ⟨k, hik, hjk, hab⟩
    exact ⟨k, hjk, hik, hab.symm⟩
  trans h₁ h₂ := by
    rcases h₁ with ⟨k₁, hik₁, hjk₁, hab⟩
    rcases h₂ with ⟨k₂, hjk₂, hlk₂, hbc⟩
    rcases directed_of (· ≤ ·) k₁ k₂ with ⟨k, hk₁, hk₂⟩
    refine ⟨k, hik₁.trans hk₁, hlk₂.trans hk₂, ?_⟩
    calc map (hik₁.trans hk₁) _
      _ = map hk₁ (map hik₁ _) := (hcomp hik₁ hk₁ _).symm
      _ = map hk₁ (map hjk₁ _) := congrArg (map hk₁) hab
      _ = map (hjk₁.trans hk₁) _ := hcomp hjk₁ hk₁ _
      _ = map (hjk₂.trans hk₂) _ := rfl
      _ = map hk₂ (map hjk₂ _) := (hcomp hjk₂ hk₂ _).symm
      _ = map hk₂ (map hlk₂ _) := congrArg (map hk₂) hbc
      _ = map (hlk₂.trans hk₂) _ := hcomp hlk₂ hk₂ _

private lemma eqvGen_to_directRel {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    (X : ι → Type*) (map : ∀ {i j : ι}, i ≤ j → X i → X j)
    (hcomp : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : X i),
      map hjk (map hij x) = map (hij.trans hjk) x)
    {a b : Σ i, X i} (heqv : Relation.EqvGen (DirectRel X map) a b) :
    DirectRel X map a b := by
  have hequiv := directRel_equivalence X map hcomp
  induction heqv with
  | rel _ _ h => exact h
  | refl _ => exact hequiv.refl _
  | symm _ _ _ ih => exact hequiv.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact hequiv.trans ih1 ih2

private lemma directLimit_free {G ι : Type*} [Group G] [Preorder ι] [IsDirected ι (· ≤ ·)]
    (X : ι → Type*) [∀ i, MulAction G (X i)]
    (map : ∀ {i j : ι}, i ≤ j → X i → X j)
    (hcomp : ∀ {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : X i),
      map hjk (map hij x) = map (hij.trans hjk) x)
    (hmap : ∀ {i j : ι} (h : i ≤ j) (g : G) (x : X i), map h (g • x) = g • map h x)
    (hfree : ∀ i (g : G) (x : X i), g • x = x → g = 1)
    (g : G) (z : DirectLimit X map)
    (hz : directLimitSmul X map hmap g z = z) : g = 1 := by
  rcases Quot.exists_rep z with ⟨⟨i, x⟩, rfl⟩
  have heqv : Relation.EqvGen (DirectRel X map) ⟨i, g • x⟩ ⟨i, x⟩ := Quot.eq.mp hz
  have hrel : DirectRel X map ⟨i, g • x⟩ ⟨i, x⟩ := eqvGen_to_directRel X map hcomp heqv
  rcases hrel with ⟨k, hik, _hik', heq⟩
  have heq' : g • map hik x = map hik x := by
    rw [← hmap hik g x]
    exact heq
  exact hfree k g (map hik x) heq'

private lemma stiefelEmbed_comp (n : ℕ) {k₁ k₂ k₃ : ℕ} (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ ≤ k₃)
    (A : StiefelFrame n k₁) :
    stiefelEmbed n h₂₃ (stiefelEmbed n h₁₂ A) = stiefelEmbed n (h₁₂.trans h₂₃) A := by
  apply Subtype.ext
  ext i j
  simp only [stiefelEmbed, Matrix.of_apply]
  split_ifs with h2 h1 h1'
  · rfl
  · rfl
  · exact absurd (lt_of_lt_of_le h1' h₁₂) h2
  · rfl

private lemma stiefelEmbed_smul (n : ℕ) {k k' : ℕ} (h : k ≤ k')
    (U : Matrix.unitaryGroup (Fin n) ℂ) (A : StiefelFrame n k) :
    stiefelEmbed n h (U • A) = U • stiefelEmbed n h A := by
  apply Subtype.ext
  ext i j
  change (if hj : (j : ℕ) < k then (U.1 * A.1) i ⟨j, hj⟩ else 0) =
      (U.1 * (stiefelEmbed n h A).1) i j
  simp only [Matrix.mul_apply, stiefelEmbed, Matrix.of_apply]
  split_ifs with hj
  · refine Finset.sum_congr rfl fun r _ => rfl
  · simp

private lemma stiefel_action_free (n k : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : StiefelFrame n k) (hUA : U • A = A) : U = 1 := by
  have hmat : U.1 * A.1 = A.1 := congrArg Subtype.val hUA
  apply Subtype.ext
  calc U.1
    _ = U.1 * (A.1 * A.1.conjTranspose) := by rw [A.2, Matrix.mul_one]
    _ = (U.1 * A.1) * A.1.conjTranspose := by rw [Matrix.mul_assoc]
    _ = A.1 * A.1.conjTranspose := by rw [hmat]
    _ = 1 := A.2

end OMA.P_mo_118819

open OMA.S_mo_118819 OMA.P_mo_118819

theorem OMA.solution : type_of% @OMA.S_mo_118819.main := by
  refine ⟨?_, ?_⟩
  · intro G ι _ _ _ X _ map _hid hcomp hmap hfree g z hz
    exact directLimit_free X map hcomp hmap hfree g z hz
  · intro n U z hz
    exact directLimit_free (StiefelFrame n) (fun h => stiefelEmbed n h)
      (fun h₁₂ h₂₃ A => stiefelEmbed_comp n h₁₂ h₂₃ A)
      (fun h U' A => stiefelEmbed_smul n h U' A)
      (fun k U' A h => stiefel_action_free n k U' A h) U z hz
