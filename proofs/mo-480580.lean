import OMAStatements.S_mo_480580

-- Problem: A conjectured generalization of Marcus's inequality
-- Upstream: statements/mo-480580.lean (declaration OMA.S_mo_480580.main)
-- Credit: @ignacio-rocco

namespace MO480580Disproof

open OMA.S_mo_480580
open scoped BigOperators ComplexOrder

/-- Partition `{{0, 1}, {2, 3}, {4, 5}}` on `Fin 6`. -/
def rPart : Setoid (Fin 6) :=
  Setoid.ker (fun i : Fin 6 => i.val / 2)

/-- Partition `{{1, 2}, {3, 4}, {5, 0}}` on `Fin 6`. -/
def sPart : Setoid (Fin 6) :=
  Setoid.ker (fun i : Fin 6 => ((i.val + 5) % 6) / 2)

/-- Integer `6 × 6` factor matrix `B` whose Gram matrix `A = Bᴴ * B` gives the counterexample.
Rows 0–2 produce `[[2, -1, 1], [-1, 2, 1], [1, 1, 2]]` on `{0, 2, 4}`;
rows 3–4 produce `2 · [1, 1, -1]ᵀ [1, 1, -1]` on `{1, 3, 5}`. -/
def B : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1, 0, -1, 0, 0, 0;
     1, 0,  0, 0, 1, 0;
     0, 0,  1, 0, 1, 0;
     0, 1,  0, 1, 0, -1;
     0, 1,  0, 1, 0, -1;
     0, 0,  0, 0, 0, 0]

/-- The Hermitian positive semidefinite counterexample matrix `A = Bᴴ * B`. -/
def A : Matrix (Fin 6) (Fin 6) ℂ := B.conjTranspose * B

lemma A_posSemidef : A.PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self B

/-- The full-swap permutation `(0 1)(2 3)(4 5)` in `blockPerms rPart`. -/
def sigma1 : Equiv.Perm (Fin 6) where
  toFun := ![1, 0, 3, 2, 5, 4]
  invFun := ![1, 0, 3, 2, 5, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The full-swap permutation `(1 2)(3 4)(5 0)` in `blockPerms sPart`. -/
def tau1 : Equiv.Perm (Fin 6) where
  toFun := ![5, 2, 1, 4, 3, 0]
  invFun := ![5, 2, 1, 4, 3, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

lemma one_mem_r : (1 : Equiv.Perm (Fin 6)) ∈ blockPerms rPart := by
  simp [blockPerms]

lemma one_mem_s : (1 : Equiv.Perm (Fin 6)) ∈ blockPerms sPart := by
  simp [blockPerms]

lemma sigma1_mem_r : sigma1 ∈ blockPerms rPart := by
  simp only [blockPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  fin_cases i <;> rfl

lemma tau1_mem_s : tau1 ∈ blockPerms sPart := by
  simp only [blockPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  fin_cases i <;> rfl

lemma sigma1_ne_one : sigma1 ≠ 1 := by
  intro h
  have h0 : sigma1 0 = (1 : Equiv.Perm (Fin 6)) 0 := congrArg (fun f => f 0) h
  revert h0
  decide

lemma tau1_ne_one : tau1 ≠ 1 := by
  intro h
  have h0 : tau1 0 = (1 : Equiv.Perm (Fin 6)) 0 := congrArg (fun f => f 0) h
  revert h0
  decide

lemma inter_eq_singleton : blockPerms rPart ∩ blockPerms sPart = {1} := by
  ext σ
  simp only [Finset.mem_inter, blockPerms, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hr, hs⟩
    ext i
    have hri := hr i
    have hsi := hs i
    change i.val / 2 = (σ i).val / 2 at hri
    change ((i.val + 5) % 6) / 2 = (((σ i).val + 5) % 6) / 2 at hsi
    have hlt := (σ i).isLt
    simp only [Equiv.Perm.one_apply]
    fin_cases i <;> dsimp at hri hsi ⊢ <;> omega
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩

lemma inter_card : (blockPerms rPart ∩ blockPerms sPart).card = 1 := by
  rw [inter_eq_singleton, Finset.card_singleton]

lemma A_apply_zero_of_parity {i j : Fin 6} (h : i.val % 2 ≠ j.val % 2) : A i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl h
    | (simp [A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six])

lemma A_diag (i : Fin 6) : A i i = 2 := by
  fin_cases i <;>
    simp [A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six] <;> norm_num

lemma prod_one_one : (∏ i : Fin 6, A ((1 : Equiv.Perm (Fin 6)) i) ((1 : Equiv.Perm (Fin 6)) i)) = 64 := by
  simp only [Equiv.Perm.one_apply, A_diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

lemma prod_diag_re : (∏ i : Fin 6, (A i i).re) = 64 := by
  simp only [A_diag, Complex.re_ofNat, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

lemma prod_sigma1_tau1 : (∏ i : Fin 6, A (sigma1 i) (tau1 i)) = -8 := by
  rw [Fin.prod_univ_six]
  have h0 : A (sigma1 0) (tau1 0) = -2 := by
    simp [sigma1, tau1, A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six]; norm_num
  have h1 : A (sigma1 1) (tau1 1) = -1 := by
    simp [sigma1, tau1, A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six]
  have h2 : A (sigma1 2) (tau1 2) = 2 := by
    simp [sigma1, tau1, A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six]; norm_num
  have h3 : A (sigma1 3) (tau1 3) = 1 := by
    simp [sigma1, tau1, A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six]
  have h4 : A (sigma1 4) (tau1 4) = -2 := by
    simp [sigma1, tau1, A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six]; norm_num
  have h5 : A (sigma1 5) (tau1 5) = 1 := by
    simp [sigma1, tau1, A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_six]
  rw [h0, h1, h2, h3, h4, h5]
  norm_num

/-- Every `(σ, τ) ∈ blockPerms rPart × blockPerms sPart` with nonzero product is either
`(1, 1)` or `(sigma1, tau1)`. -/
lemma eq_one_or_swap_of_prod_ne_zero {σ τ : Equiv.Perm (Fin 6)}
    (hσ : σ ∈ blockPerms rPart) (hτ : τ ∈ blockPerms sPart)
    (hne : (∏ i : Fin 6, A (σ i) (τ i)) ≠ 0) :
    (σ = 1 ∧ τ = 1) ∨ (σ = sigma1 ∧ τ = tau1) := by
  simp only [blockPerms, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτ
  have hpar : ∀ i : Fin 6, (σ i).val % 2 = (τ i).val % 2 := by
    intro i
    by_contra h
    apply hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (A_apply_zero_of_parity h)
  have hr : ∀ i : Fin 6, i.val / 2 = (σ i).val / 2 := hσ
  have hs : ∀ i : Fin 6, ((i.val + 5) % 6) / 2 = (((τ i).val + 5) % 6) / 2 := hτ
  have hσ_inj : ∀ i j : Fin 6, i ≠ j → (σ i).val ≠ (σ j).val :=
    fun i j hij h => hij (σ.injective (Fin.ext h))
  have hτ_inj : ∀ i j : Fin 6, i ≠ j → (τ i).val ≠ (τ j).val :=
    fun i j hij h => hij (τ.injective (Fin.ext h))
  have hr0' : (σ 0).val = 0 ∨ (σ 0).val = 1 := by
    have h := hr 0; have hl := (σ 0).isLt; dsimp at h; omega
  have hr1' : (σ 1).val = 0 ∨ (σ 1).val = 1 := by
    have h := hr 1; have hl := (σ 1).isLt; dsimp at h; omega
  have hr2' : (σ 2).val = 2 ∨ (σ 2).val = 3 := by
    have h := hr 2; have hl := (σ 2).isLt; dsimp at h; omega
  have hr3' : (σ 3).val = 2 ∨ (σ 3).val = 3 := by
    have h := hr 3; have hl := (σ 3).isLt; dsimp at h; omega
  have hr4' : (σ 4).val = 4 ∨ (σ 4).val = 5 := by
    have h := hr 4; have hl := (σ 4).isLt; dsimp at h; omega
  have hr5' : (σ 5).val = 4 ∨ (σ 5).val = 5 := by
    have h := hr 5; have hl := (σ 5).isLt; dsimp at h; omega
  have hs0' : (τ 0).val = 0 ∨ (τ 0).val = 5 := by
    have h := hs 0; have hl := (τ 0).isLt; dsimp at h; omega
  have hs5' : (τ 5).val = 0 ∨ (τ 5).val = 5 := by
    have h := hs 5; have hl := (τ 5).isLt; dsimp at h; omega
  have hs1' : (τ 1).val = 1 ∨ (τ 1).val = 2 := by
    have h := hs 1; have hl := (τ 1).isLt; dsimp at h; omega
  have hs2' : (τ 2).val = 1 ∨ (τ 2).val = 2 := by
    have h := hs 2; have hl := (τ 2).isLt; dsimp at h; omega
  have hs3' : (τ 3).val = 3 ∨ (τ 3).val = 4 := by
    have h := hs 3; have hl := (τ 3).isLt; dsimp at h; omega
  have hs4' : (τ 4).val = 3 ∨ (τ 4).val = 4 := by
    have h := hs 4; have hl := (τ 4).isLt; dsimp at h; omega
  have hi01 := hσ_inj 0 1 (by decide)
  have hi23 := hσ_inj 2 3 (by decide)
  have hi45 := hσ_inj 4 5 (by decide)
  have hj12 := hτ_inj 1 2 (by decide)
  have hj34 := hτ_inj 3 4 (by decide)
  have hj50 := hτ_inj 5 0 (by decide)
  rcases hr0' with h0 | h0
  · have ht0 : (τ 0).val = 0 := by have := hpar 0; rcases hs0' with h | h <;> omega
    have ht5 : (τ 5).val = 5 := by rcases hs5' with h | h <;> omega
    have hs5v : (σ 5).val = 5 := by have := hpar 5; rcases hr5' with h | h <;> omega
    have hs4v : (σ 4).val = 4 := by rcases hr4' with h | h <;> omega
    have ht4 : (τ 4).val = 4 := by have := hpar 4; rcases hs4' with h | h <;> omega
    have ht3 : (τ 3).val = 3 := by rcases hs3' with h | h <;> omega
    have hs3v : (σ 3).val = 3 := by have := hpar 3; rcases hr3' with h | h <;> omega
    have hs2v : (σ 2).val = 2 := by rcases hr2' with h | h <;> omega
    have ht2 : (τ 2).val = 2 := by have := hpar 2; rcases hs2' with h | h <;> omega
    have ht1 : (τ 1).val = 1 := by rcases hs1' with h | h <;> omega
    have hs1v : (σ 1).val = 1 := by rcases hr1' with h | h <;> omega
    left
    constructor
    · ext i; simp only [Equiv.Perm.one_apply]; fin_cases i <;> assumption
    · ext i; simp only [Equiv.Perm.one_apply]; fin_cases i <;> assumption
  · have ht0 : (τ 0).val = 5 := by have := hpar 0; rcases hs0' with h | h <;> omega
    have ht5 : (τ 5).val = 0 := by rcases hs5' with h | h <;> omega
    have hs5v : (σ 5).val = 4 := by have := hpar 5; rcases hr5' with h | h <;> omega
    have hs4v : (σ 4).val = 5 := by rcases hr4' with h | h <;> omega
    have ht4 : (τ 4).val = 3 := by have := hpar 4; rcases hs4' with h | h <;> omega
    have ht3 : (τ 3).val = 4 := by rcases hs3' with h | h <;> omega
    have hs3v : (σ 3).val = 2 := by have := hpar 3; rcases hr3' with h | h <;> omega
    have hs2v : (σ 2).val = 3 := by rcases hr2' with h | h <;> omega
    have ht2 : (τ 2).val = 1 := by have := hpar 2; rcases hs2' with h | h <;> omega
    have ht1 : (τ 1).val = 2 := by rcases hs1' with h | h <;> omega
    have hs1v : (σ 1).val = 0 := by rcases hr1' with h | h <;> omega
    right
    constructor
    · ext i; fin_cases i <;> dsimp [sigma1] <;> assumption
    · ext i; fin_cases i <;> dsimp [tau1] <;> assumption

lemma rhs_eq :
    (∑ σ ∈ blockPerms rPart, ∑ τ ∈ blockPerms sPart, ∏ i : Fin 6, A (σ i) (τ i)) = 56 := by
  rw [← Finset.sum_product']
  let S : Finset (Equiv.Perm (Fin 6) × Equiv.Perm (Fin 6)) := {(1, 1), (sigma1, tau1)}
  have hsub : S ⊆ blockPerms rPart ×ˢ blockPerms sPart := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_product.mpr ⟨one_mem_r, one_mem_s⟩
    · exact Finset.mem_product.mpr ⟨sigma1_mem_r, tau1_mem_s⟩
  rw [← Finset.sum_subset hsub]
  · have hne_pair : ((1 : Equiv.Perm (Fin 6)), (1 : Equiv.Perm (Fin 6))) ≠ (sigma1, tau1) := by
      intro h
      exact sigma1_ne_one (congrArg Prod.fst h).symm
    simp only [S, Finset.sum_pair hne_pair]
    rw [prod_one_one, prod_sigma1_tau1]
    norm_num
  · intro p hp hnot
    obtain ⟨hσ, hτ⟩ := Finset.mem_product.mp hp
    by_contra hne
    rcases eq_one_or_swap_of_prod_ne_zero hσ hτ hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply hnot
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      left
      exact Prod.ext h1 h2
    · apply hnot
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      right
      exact Prod.ext h1 h2

end MO480580Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480580.main) := by
  intro h
  have hineq := h 6 MO480580Disproof.rPart MO480580Disproof.sPart
    MO480580Disproof.A MO480580Disproof.A_posSemidef
  rw [MO480580Disproof.inter_card, MO480580Disproof.prod_diag_re,
    MO480580Disproof.rhs_eq] at hineq
  norm_num at hineq
