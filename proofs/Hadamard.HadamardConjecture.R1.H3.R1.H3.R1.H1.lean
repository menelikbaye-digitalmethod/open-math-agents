import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1

-- The Paley I base proof is by @sebastianbachmaier (PR #9312).

open Matrix

namespace OMAPaleyA

section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem jac (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F x * quadraticChar F (1 - x) = -quadraticChar F (-1) := by
  have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [(quadraticChar_isQuadratic F).inv] at h
  exact h

theorem shift (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) {a b : F} (hab : a ≠ b) :
    ∑ c : F, quadraticChar F (c - a) * quadraticChar F (c - b) = -1 := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let e : F ≃ F := (Equiv.mulLeft₀ (b - a) hd).trans (Equiv.addLeft a)
  have hsum : ∑ c : F, quadraticChar F (c - a) * quadraticChar F (c - b) =
      ∑ x : F, (- (quadraticChar F x * quadraticChar F (1 - x))) := by
    symm
    apply Fintype.sum_equiv e
    intro x
    have hm : e x = a + (b - a) * x := rfl
    rw [hm]
    have h1 : a + (b - a) * x - a = (b - a) * x := by ring
    have h2 : a + (b - a) * x - b = (-1) * ((b - a) * (1 - x)) := by ring
    rw [h1, h2, map_mul, map_mul, map_mul, hneg]
    have hsq := quadraticChar_sq_one hd
    linear_combination (quadraticChar F x * quadraticChar F (1 - x)) * hsq
  rw [hsum, Finset.sum_neg_distrib, jac hF, hneg]
  ring

theorem diag (a : F) :
    ∑ c : F, quadraticChar F (c - a) * quadraticChar F (c - a) = (Fintype.card F : ℤ) - 1 := by
  have : ∀ c : F, quadraticChar F (c - a) * quadraticChar F (c - a) = 1 - if c = a then 1 else 0 := by
    intro c
    split_ifs with h
    · simp [h]
    · rw [← pow_two, sub_zero]; exact quadraticChar_sq_one (sub_ne_zero.mpr h)
  rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

noncomputable def chi (x : F) : ℝ := ((quadraticChar F x : ℤ) : ℝ)

noncomputable def H : Matrix (Option F) (Option F) ℝ := fun x y =>
  match x, y with
  | none, _ => 1
  | some _, none => -1
  | some a, some b => chi (a - b) + if a = b then 1 else 0

theorem sumchi (hF : ringChar F ≠ 2) (b : F) : ∑ c : F, chi (c - b) = 0 := by
  have h : ∑ c : F, quadraticChar F (c - b) = ∑ c : F, quadraticChar F c :=
    Fintype.sum_equiv (Equiv.subRight b) _ _ (fun _ => rfl)
  rw [quadraticChar_sum_zero hF] at h
  have := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at this
  simpa [chi] using this

theorem shiftR (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) {a b : F} (hab : a ≠ b) :
    ∑ c : F, chi (c - a) * chi (c - b) = -1 := by
  have := congrArg (Int.cast : ℤ → ℝ) (shift hF hneg hab)
  push_cast at this
  simpa [chi] using this

theorem diagR (a : F) : ∑ c : F, chi (c - a) * chi (c - a) = (Fintype.card F : ℝ) - 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) (diag a)
  push_cast at this
  simpa [chi] using this

theorem chi_zero : chi (0 : F) = 0 := by simp [chi]

theorem chi_neg (hneg : quadraticChar F (-1) = -1) (a b : F) : chi (b - a) = - chi (a - b) := by
  have h : b - a = (-1) * (a - b) := by ring
  simp only [chi, h, map_mul, hneg]
  push_cast; ring

theorem col (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) (x y : Option F) :
    ∑ z, H z x * H z y = if x = y then (Fintype.card F : ℝ) + 1 else 0 := by
  rw [Fintype.sum_option]
  rcases x with _ | a <;> rcases y with _ | b
  · simp [H]; ring
  · simp only [H, one_mul, neg_one_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sumchi hF b, reduceCtorEq, if_false]
    ring
  · simp only [H, mul_one, mul_neg_one, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sumchi hF a, reduceCtorEq, if_false]
    ring
  · simp only [H, one_mul, mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one,
      one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Option.some.injEq]
    by_cases hab : a = b
    · subst hab
      simp [diagR, chi_zero]
      ring
    · rw [shiftR hF hneg hab, chi_neg hneg a b]
      simp [hab, Ne.symm hab]

theorem entries (x y : Option F) : H x y ∈ ({1, -1} : Finset ℝ) := by
  rcases x with _ | a <;> rcases y with _ | b
  · simp [H]
  · simp [H]
  · simp [H]
  · by_cases hab : a = b
    · subst hab; simp [H, chi]
    · have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
      rcases quadraticChar_dichotomy hd with h | h <;> simp [H, chi, h, hab]

end

theorem paley {F : Type*} [Field F] [Fintype F] [DecidableEq F] (q : ℕ)
    (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) (hcard : Fintype.card F = q) :
    ∃ M, Hadamard.IsHadamard' (n := q + 1) M := by
  let e : Fin (q + 1) ≃ Option F :=
    (Fintype.equivFinOfCardEq (by simp [hcard] : Fintype.card (Option F) = q + 1)).symm
  refine ⟨H.submatrix e e, fun i j => entries _ _, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [transpose_apply, submatrix_apply]
  rw [show ∑ k, H (e k) (e i) * H (e k) (e j) = ∑ z, H z (e i) * H z (e j) from
    Fintype.sum_equiv e _ _ (fun _ => rfl)]
  rw [col hF hneg, Matrix.natCast_apply]
  simp [e.injective.eq_iff, hcard]

end OMAPaleyA

theorem scarpis_base_paley : OMA.R_Hadamard_HadamardConjecture_R1.H1 := by
  intro q hq h3
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have := Fact.mk hp'
  classical
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk.ne'
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    omega
  have hF : ringChar (GaloisField p k) ≠ 2 := by
    rw [ringChar.eq (GaloisField p k) p]; exact hp2
  have hneg : quadraticChar (GaloisField p k) (-1) = -1 := by
    rw [quadraticChar_neg_one hF, hcard]
    exact ZMod.χ₄_nat_three_mod_four h3
  exact OMAPaleyA.paley (p ^ k) hF hneg hcard

/-!
# The Scarpis–Đoković construction
A normalized Hadamard core over a finite field gives a sign matrix of order
`q * (q + 1)`. See Đoković, https://arxiv.org/abs/1601.00635.
-/

open scoped BigOperators

namespace HadamardResearch.Scarpis

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable (C : F → F → ℝ)

/-- The block construction of Scarpis and Đoković. -/
def block (i j : Option F × F) : ℝ :=
  match i.1, j.1 with
  | none, none => 1
  | none, some a => C i.2 a
  | some r, none => C r j.2
  | some r, some a => C (a * r + i.2) j.2

omit [Fintype F] [DecidableEq F] in
theorem block_sign (hsign : ∀ x y, C x y = 1 ∨ C x y = -1)
    (i j : Option F × F) : block C i j = 1 ∨ block C i j = -1 := by
  rcases i with ⟨i, k⟩; rcases j with ⟨j, l⟩
  cases i <;> cases j <;> simp [block, hsign]

variable (hsum : ∀ x, ∑ y, C x y = -1)
variable (hdot : ∀ x z, (∑ y, C x y * C z y) =
  if x = z then (Fintype.card F : ℝ) else -1)

private theorem sum_affine_dot (r s k l : F) (hrs : r ≠ s) :
    (∑ a : F, if a * r + k = a * s + l then (Fintype.card F : ℝ) else -1) = 1 := by
  let a₀ : F := (l - k) / (r - s)
  have hiff (a : F) : a * r + k = a * s + l ↔ a = a₀ := by
    dsimp [a₀]
    have hn : r - s ≠ 0 := sub_ne_zero.mpr hrs
    constructor
    · intro h
      apply (eq_div_iff hn).2
      linear_combination h
    · intro h
      have h' := (eq_div_iff hn).1 h
      linear_combination h'
  simp_rw [hiff]
  calc
    _ = ∑ a : F, ((if a = a₀ then (Fintype.card F : ℝ) + 1 else 0) - 1) := by
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp_all
    _ = 1 := by simp [Finset.sum_sub_distrib]

include hsum hdot in
/-- Every pair of rows of the constructed matrix has the required inner product. -/
theorem block_dot (i j : Option F × F) :
    (∑ x : Option F × F, block C i x * block C j x) =
      if i = j then (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) + 1) else 0 := by
  rcases i with ⟨i, k⟩; rcases j with ⟨j, l⟩
  cases i with
  | none =>
    cases j with
    | none =>
      simp only [Fintype.sum_prod_type, Fintype.sum_option, block]
      simp only [Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, hdot]
      by_cases h : k = l <;> simp [h]
      ring
    | some s =>
      simp only [Fintype.sum_prod_type, Fintype.sum_option, block, one_mul]
      simp only [← Finset.mul_sum, hsum, mul_neg, mul_one, Finset.sum_neg_distrib]
      simp
  | some r =>
    cases j with
    | none =>
      simp only [Fintype.sum_prod_type, Fintype.sum_option, block, mul_one]
      simp only [← Finset.sum_mul, hsum, neg_mul, one_mul, Finset.sum_neg_distrib]
      simp
    | some s =>
      simp only [Fintype.sum_prod_type, Fintype.sum_option, block, hdot]
      by_cases hrs : r = s
      · subst s
        by_cases hkl : k = l
        · subst l
          simp
          ring
        · have hh (a : F) : a * r + k ≠ a * r + l := by
            intro h; apply hkl; exact add_left_cancel h
          simp [hkl, hh]
      · rw [if_neg hrs, sum_affine_dot r s k l hrs]
        simp [hrs]

end HadamardResearch.Scarpis

namespace HadamardResearch

/-- Normalize a sign matrix on a pointed index type and delete its distinguished
row and column. The remaining rows all sum to −1 and pair to −1 off the diagonal. -/
theorem exists_normalized_core {F : Type*} [Fintype F] [DecidableEq F]
    (A : Option F → Option F → ℝ) (entries : ∀ i j, A i j = 1 ∨ A i j = -1)
    (orth : ∀ i j, ∑ x, A i x * A j x =
      if i = j then (Fintype.card F : ℝ) + 1 else 0) :
    ∃ C : F → F → ℝ, (∀ i j, C i j = 1 ∨ C i j = -1) ∧
      (∀ i, ∑ j, C i j = -1) ∧ (∀ i j, ∑ x, C i x * C j x =
        if i = j then (Fintype.card F : ℝ) else -1) := by
  let r (i : Option F) := A i none * A none none
  let N (i j : Option F) := r i * (A i j * A none j)
  have square (i j) : A i j * A i j = 1 := by
    rcases entries i j with h | h <;> simp [h]
  have rsquare i : r i * r i = 1 := by
    calc
      _ = (A i none * A i none) * (A none none * A none none) := by dsimp [r]; ring
      _ = 1 := by rw [square, square, one_mul]
  have ncol i : N i none = 1 := rsquare i
  have nrow j : N none j = 1 := by simp [N, r, square]
  have dot i j : ∑ x, N i x * N j x = if i = j then (Fintype.card F : ℝ) + 1 else 0 := by
    calc
      _ = ∑ x, (r i * r j) * (A i x * A j x) := by
        apply Finset.sum_congr rfl
        intro x _
        calc
          _ = (r i * r j) * (A i x * A j x) * (A none x * A none x) := by dsimp [N]; ring
          _ = _ := by rw [square, mul_one]
      _ = _ := by
        rw [← Finset.mul_sum, orth]
        by_cases he : i = j
        · subst j; simp [rsquare]
        · simp [he]
  refine ⟨fun i j => N (some i) (some j), ?_, ?_, ?_⟩
  · intro i j
    dsimp [N, r]
    rcases entries (some i) none with h | h <;>
      rcases entries none none with g | g <;>
      rcases entries (some i) (some j) with s | s <;>
      rcases entries none (some j) with t | t <;> simp [h, g, s, t]
  · intro i
    have h := dot (some i) none
    rw [Fintype.sum_option] at h
    simp [ncol, nrow] at h
    linarith
  · intro i j
    have h := dot (some i) (some j)
    rw [Fintype.sum_option] at h
    by_cases he : i = j <;> simp [ncol, he] at h ⊢ <;> linarith
end HadamardResearch

namespace HadamardResearch

/-- A matrix of order q+1 gives one of order q(q+1) whenever q is a prime power. -/
theorem scarpis_prime_power {q : ℕ} (hq : IsPrimePow q)
    (base : ∃ A, Hadamard.IsHadamard' (n := q + 1) A) :
    ∃ B, Hadamard.IsHadamard' (n := q * (q + 1)) B := by
  classical
  obtain ⟨p, t, hp, ht, rfl⟩ := hq
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let F := GaloisField p t
  let _ : Fintype F := Fintype.ofFinite _
  have card : Fintype.card F = p ^ t := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p t ht.ne'
  let e : Option F ≃ Fin (p ^ t + 1) := Fintype.equivFinOfCardEq (by simp [card])
  obtain ⟨A, he, hg⟩ := base
  let a (i j : Option F) := A (e j) (e i)
  have signs i j : a i j = 1 ∨ a i j = -1 := by simpa [a] using he (e j) (e i)
  have orth i j : ∑ x, a i x * a j x =
      if i = j then (Fintype.card F : ℝ) + 1 else 0 := by
    have h := congrArg (fun M : Matrix _ _ ℝ => M (e i) (e j)) hg
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.natCast_apply] at h
    calc
      _ = ∑ z, A z (e i) * A z (e j) := e.sum_comp _
      _ = _ := by simpa [e.injective.eq_iff, card] using h
  obtain ⟨C, cs, cr, cd⟩ := exists_normalized_core a signs orth
  let u : Fin (p ^ t * (p ^ t + 1)) ≃ Option F × F :=
    (Fintype.equivFinOfCardEq (by simp [card, Nat.mul_comm] :
      Fintype.card (Option F × F) = p ^ t * (p ^ t + 1))).symm
  refine ⟨Matrix.of (fun i j => Scarpis.block C (u j) (u i)), ?_, ?_⟩
  · intro i j
    simpa using Scarpis.block_sign C cs (u j) (u i)
  · ext i j
    rw [Matrix.mul_apply, Matrix.natCast_apply]
    change (∑ k, Scarpis.block C (u i) (u k) * Scarpis.block C (u j) (u k)) = _
    rw [u.sum_comp (fun x => Scarpis.block C (u i) x * Scarpis.block C (u j) x)]
    simpa [u.injective.eq_iff, card] using Scarpis.block_dot C cr cd (u i) (u j)

end HadamardResearch

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1.H1 := by
  intro q hq residue
  exact HadamardResearch.scarpis_prime_power hq (scarpis_base_paley q hq residue)
