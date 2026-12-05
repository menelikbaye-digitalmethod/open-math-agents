import OMAStatements.S_arxiv_2506_00360

namespace OMA.R_arxiv_2506_00360_R1

open OMA.S_arxiv_2506_00360

private lemma one_not_mem_transpositions (n : ℕ) : (1 : SymmetricGroup n) ∉ transpositions n := by
  rintro ⟨i, j, hij, h⟩
  have h1 : (Equiv.swap i j) i = (1 : SymmetricGroup n) i := congrArg (fun p => p i) h
  simp at h1
  exact hij h1.symm

private lemma swap_eq_swap_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b = Equiv.swap c d ↔ ({a, b} : Finset (Fin n)) = {c, d} := by
  constructor
  · intro h
    have ha : (Equiv.swap a b) a = (Equiv.swap c d) a := congrArg (fun p => p a) h
    have hb : (Equiv.swap a b) b = (Equiv.swap c d) b := congrArg (fun p => p b) h
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at ha hb
    by_cases hac : a = c
    · subst hac
      by_cases hbd : b = d
      · subst hbd; rfl
      · rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbd] at hb
        exact absurd hb hab
    · by_cases had : a = d
      · subst had
        rw [Equiv.swap_apply_right] at ha
        by_cases hbc : b = c
        · subst hbc; exact Finset.pair_comm _ _
        · rw [Equiv.swap_apply_of_ne_of_ne hbc hab.symm] at hb
          exact absurd hb hab
      · rw [Equiv.swap_apply_of_ne_of_ne hac had] at ha
        exact absurd ha.symm hab
  · intro h
    have ha : a ∈ ({c, d} : Finset (Fin n)) := by rw [← h]; simp
    have hb : b ∈ ({c, d} : Finset (Fin n)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact Equiv.swap_comm _ _
    · exact absurd rfl hab

open Classical in
private lemma card_transpositions_eq (n : ℕ) :
    ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ transpositions n)).card =
      n * (n - 1) / 2 := by
  have hbij : ((Finset.univ : Finset (Fin n)).powersetCard 2).card =
      ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ transpositions n)).card := by
    refine Finset.card_bij (fun s hs =>
        let x := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        Equiv.swap x.choose x.choose_spec.choose) ?_ ?_ ?_
    · intro s hs
      dsimp only
      have hne := (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2).choose_spec.choose_spec.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, _, hne, rfl⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have spec1 := (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs₁).2).choose_spec.choose_spec
      have spec2 := (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs₂).2).choose_spec.choose_spec
      rw [swap_eq_swap_iff spec1.1 spec2.1] at heq
      exact spec1.2.trans (heq.trans spec2.2.symm)
    · intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp.2 with ⟨i, j, hij, rfl⟩
      refine ⟨{i, j}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩, ?_⟩
      dsimp only
      have spec := (Finset.card_eq_two.mp (Finset.card_pair hij)).choose_spec.choose_spec
      rw [swap_eq_swap_iff spec.1 hij]
      exact spec.2.symm
  rw [← hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

open Classical in
private lemma card_dvd_factorial_of_tiles {n : ℕ} {T : Set (SymmetricGroup n)} (hT : Tiles T) :
    ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ T)).card ∣ Nat.factorial n := by
  rcases hT with ⟨_, Y, _, huniq⟩
  let Tf := (Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ T)
  let Yf := (Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ Y)
  have hbij : Tf.card * Yf.card = Fintype.card (SymmetricGroup n) := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun ty _ => ty.1 * ty.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb hab
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at ha hb
      rcases huniq (a.1 * a.2) with ⟨_, _, huniq'⟩
      exact (huniq' a ⟨ha.1.2, ha.2.2, rfl⟩).trans (huniq' b ⟨hb.1.2, hb.2.2, hab.symm⟩).symm
    · intro g _
      rcases huniq g with ⟨ty, hty, _⟩
      exact ⟨ty, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty.2.1⟩⟩, hty.2.2⟩
  rw [Fintype.card_perm, Fintype.card_fin] at hbij
  exact ⟨Yf.card, hbij.symm⟩

open Classical in
private lemma not_tiles_insert_one_of_not_dvd {n : ℕ}
    (hnd : ¬ (n * (n - 1) / 2 + 1) ∣ Nat.factorial n) :
    ¬ Tiles (insert 1 (transpositions n)) := by
  intro hT
  have hdvd := card_dvd_factorial_of_tiles hT
  have hcard : ((Finset.univ : Finset (SymmetricGroup n)).filter
      (· ∈ insert (1 : SymmetricGroup n) (transpositions n))).card =
      n * (n - 1) / 2 + 1 := by
    have h1 : (Finset.univ : Finset (SymmetricGroup n)).filter
        (· ∈ insert (1 : SymmetricGroup n) (transpositions n)) =
        insert 1 ((Finset.univ : Finset (SymmetricGroup n)).filter (· ∈ transpositions n)) := by
      ext x; simp
    rw [h1, Finset.card_insert_of_notMem (by simp [one_not_mem_transpositions]), card_transpositions_eq]
  have hdvd' : n * (n - 1) / 2 + 1 ∣ Nat.factorial n := by
    rw [← hcard]
    convert hdvd
  exact hnd hdvd'

private lemma even_perm_fin4_eq_swap_mul_swap (p : SymmetricGroup 4) (hp : Equiv.Perm.sign p = 1) :
    ∃ i₁ j₁ : Fin 4, i₁ ≠ j₁ ∧ ∃ i₂ j₂ : Fin 4, i₂ ≠ j₂ ∧
      Equiv.swap i₁ j₁ * Equiv.swap i₂ j₂ = p := by
  have hall : ∀ q : SymmetricGroup 4, Equiv.Perm.sign q = 1 →
      ∃ i₁ j₁ : Fin 4, i₁ ≠ j₁ ∧ ∃ i₂ j₂ : Fin 4, i₂ ≠ j₂ ∧
        Equiv.swap i₁ j₁ * Equiv.swap i₂ j₂ = q := by decide
  exact hall p hp

private lemma not_tiles_transpositions_four : ¬ Tiles (transpositions 4) := by
  intro hT
  rcases hT with ⟨_, Y, _, huniq⟩
  classical
  let Tf := (Finset.univ : Finset (SymmetricGroup 4)).filter (· ∈ transpositions 4)
  let Yeven := (Finset.univ : Finset (SymmetricGroup 4)).filter (fun y => y ∈ Y ∧ Equiv.Perm.sign y = 1)
  let OddS4 := (Finset.univ : Finset (SymmetricGroup 4)).filter (fun g => Equiv.Perm.sign g = -1)
  have hbij : Tf.card * Yeven.card = OddS4.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun ty _ => ty.1 * ty.2) ?_ ?_ ?_
    · intro ty hty
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hty
      rcases hty.1.2 with ⟨i, j, hij, hswap⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.Perm.sign_mul, ← hswap, Equiv.Perm.sign_swap hij, hty.2.2.2]
      norm_num
    · intro a ha b hb hab
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at ha hb
      rcases huniq (a.1 * a.2) with ⟨_, _, huniq'⟩
      exact (huniq' a ⟨ha.1.2, ha.2.2.1, rfl⟩).trans (huniq' b ⟨hb.1.2, hb.2.2.1, hab.symm⟩).symm
    · intro g hg
      rw [Finset.mem_filter] at hg
      rcases huniq g with ⟨ty, hty, _⟩
      rcases hty.1 with ⟨i, j, hij, hswap⟩
      have hsign : Equiv.Perm.sign ty.2 = 1 := by
        have h1 : Equiv.Perm.sign ty.1 * Equiv.Perm.sign ty.2 = -1 := by
          rw [← Equiv.Perm.sign_mul, hty.2.2, hg.2]
        rw [← hswap, Equiv.Perm.sign_swap hij] at h1
        have h2 : Equiv.Perm.sign ty.2 = 1 ∨ Equiv.Perm.sign ty.2 = -1 := Int.units_eq_one_or _
        rcases h2 with h | h <;> simp_all
      refine ⟨ty, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, j, hij, hswap⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hty.2.1, hsign⟩⟩, hty.2.2⟩
  have hTcard : Tf.card = 6 := by
    rw [show Tf = (Finset.univ : Finset (SymmetricGroup 4)).filter (· ∈ transpositions 4) from rfl,
      card_transpositions_eq]
  have hOddCard : OddS4.card = 12 := by
    have hmul : (Finset.univ : Finset (SymmetricGroup 4)).card =
        ((Finset.univ : Finset (SymmetricGroup 4)).filter (fun g => Equiv.Perm.sign g = 1)).card +
        OddS4.card := by
      rw [← Finset.card_filter_add_card_filter_not (p := fun g : SymmetricGroup 4 => Equiv.Perm.sign g = 1)]
      congr 2
    have hbijs : ((Finset.univ : Finset (SymmetricGroup 4)).filter (fun g => Equiv.Perm.sign g = 1)).card =
        OddS4.card := by
      refine Finset.card_bij (fun g _ => Equiv.swap 0 1 * g) ?_ ?_ ?_
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1), hg.2]
        norm_num
      · intro a _ b _ hab; exact mul_left_cancel hab
      · intro g hg
        rw [Finset.mem_filter] at hg
        refine ⟨Equiv.swap 0 1 * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1), hg.2]
          norm_num
        · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have h24 : (Finset.univ : Finset (SymmetricGroup 4)).card = 24 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    omega
  rw [hTcard, hOddCard] at hbij
  have hY2 : Yeven.card = 2 := by omega
  rcases Finset.card_eq_two.mp hY2 with ⟨y₁, y₂, hy12, hYeq⟩
  have hy1 : y₁ ∈ Yeven := by rw [hYeq]; simp
  have hy2 : y₂ ∈ Yeven := by rw [hYeq]; simp
  rw [Finset.mem_filter] at hy1 hy2
  have hsign12 : Equiv.Perm.sign (y₁ * y₂⁻¹) = 1 := by
    rw [Equiv.Perm.sign_mul, map_inv, hy1.2.2, hy2.2.2]; norm_num
  rcases even_perm_fin4_eq_swap_mul_swap (y₁ * y₂⁻¹) hsign12 with ⟨i₁, j₁, hij1, i₂, j₂, hij2, heq⟩
  have heq2 : Equiv.swap i₁ j₁ * y₁ = Equiv.swap i₂ j₂ * y₂ := by
    have h := congrArg (fun x => Equiv.swap i₁ j₁ * x * y₂) heq
    simp only [mul_assoc, inv_mul_cancel, mul_one] at h
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at h
    exact h.symm
  rcases huniq (Equiv.swap i₁ j₁ * y₁) with ⟨_, _, huniq'⟩
  have h1 := huniq' (Equiv.swap i₁ j₁, y₁) ⟨⟨i₁, j₁, hij1, rfl⟩, hy1.2.1, rfl⟩
  have h2 := huniq' (Equiv.swap i₂ j₂, y₂) ⟨⟨i₂, j₂, hij2, rfl⟩, hy2.2.1, heq2.symm⟩
  have heq' : (Equiv.swap i₁ j₁, y₁) = (Equiv.swap i₂ j₂, y₂) := h1.trans h2.symm
  exact hy12 (congrArg Prod.snd heq')

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → (n * (n - 1) / 2 + 1) ∣ Nat.factorial n →
    ¬ Tiles (insert 1 (transpositions n))

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ¬ Tiles (transpositions n)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_00360.main := by
  intro h1 h2 n hn
  rcases eq_or_lt_of_le hn with rfl | hn5
  · exact ⟨not_tiles_insert_one_of_not_dvd (by decide), not_tiles_transpositions_four⟩
  · refine ⟨?_, h2 n hn5⟩
    by_cases hdvd : (n * (n - 1) / 2 + 1) ∣ Nat.factorial n
    · exact h1 n hn5 hdvd
    · exact not_tiles_insert_one_of_not_dvd hdvd

end OMA.R_arxiv_2506_00360_R1
