import OMAStatements.S_mo_427559

/-!
Proof of MathOverflow 427559 (Hochschild cohomology and outer automorphisms).

We prove:
1. `hochschildDiff` squares to zero (`d^{n+1} ∘ d^n = 0`) via face identities
   for `mergeAt` and a fixed-point-free involution on `Fin (n + 1) × Fin n`.
2. Every algebra automorphism `φ : A ≃ₐ[k] A` commutes with `hochschildDiff`.
3. Conjugation by `u : Aˣ` is chain-homotopic to the identity via the
   explicit homotopy `(s_m f)(a) = ∑ j, (-1)^j • (f (insU u j a) * u⁻¹)`,
   yielding `d^m (s_m f) = Ad_u f - f` on every `(m+1)`-cocycle `f`, and
   `Ad_u f = f` on `0`-cocycles.
-/

namespace OMA.P427559

open OMA.S_mo_427559

/-! ### Part 1: `d^{n+1} ∘ d^n = 0` -/

private lemma mergeAt_zero_apply {A : Type*} [Mul A] {n : ℕ} (a : Fin (n + 2) → A) :
    (mergeAt 0 a) 0 = a 0 * a 1 := by
  simp [mergeAt]

private lemma mergeAt_zero_tail {A : Type*} [Mul A] {n : ℕ} (a : Fin (n + 2) → A) :
    Fin.tail (mergeAt 0 a) = Fin.tail (Fin.tail a) := by
  ext j
  simp [Fin.tail, mergeAt]

private lemma mergeAt_succ_zero {A : Type*} [Mul A] {n : ℕ} (j : Fin n)
    (a : Fin (n + 2) → A) :
    (mergeAt j.succ a) 0 = a 0 := by
  simp [mergeAt]

private lemma mergeAt_succ_tail {A : Type*} [Mul A] {n : ℕ} (j : Fin n)
    (a : Fin (n + 2) → A) :
    Fin.tail (mergeAt j.succ a) = mergeAt j (Fin.tail a) := by
  ext k
  simp only [Fin.tail, mergeAt, Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  split_ifs <;> rfl

private lemma mergeAt_last_apply {A : Type*} [Mul A] {n : ℕ} (a : Fin (n + 2) → A) :
    (mergeAt (Fin.last n) a) (Fin.last n) =
      a (Fin.last n).castSucc * a (Fin.last (n + 1)) := by
  simp [mergeAt]

private lemma mergeAt_last_init {A : Type*} [Mul A] {n : ℕ} (a : Fin (n + 2) → A) :
    Fin.init (mergeAt (Fin.last n) a) = Fin.init (Fin.init a) := by
  ext j
  have hj := j.isLt
  simp [Fin.init, mergeAt, hj]

private lemma mergeAt_castSucc_last {A : Type*} [Mul A] {n : ℕ} (j : Fin n)
    (a : Fin (n + 2) → A) :
    (mergeAt j.castSucc a) (Fin.last n) = a (Fin.last (n + 1)) := by
  have hj := j.isLt
  have h1 : ¬ n < (j : ℕ) := by omega
  have h2 : n ≠ (j : ℕ) := by omega
  simp [mergeAt, h1, h2]

private lemma mergeAt_castSucc_init {A : Type*} [Mul A] {n : ℕ} (j : Fin n)
    (a : Fin (n + 2) → A) :
    Fin.init (mergeAt j.castSucc a) = mergeAt j (Fin.init a) := by
  ext k
  simp only [Fin.init, mergeAt, Fin.val_castSucc]
  split_ifs <;> rfl

private lemma mergeAt_mergeAt_lt {A : Type*} [Semigroup A] {n : ℕ}
    (i : Fin (n + 1)) (j : Fin n) (hlt : (j : ℕ) < (i : ℕ)) (a : Fin (n + 2) → A) :
    mergeAt j (mergeAt i a) =
      mergeAt ⟨i.1 - 1, by have := i.isLt; have := j.isLt; omega⟩ (mergeAt j.castSucc a) := by
  ext k
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  dsimp only [mergeAt]
  by_cases h1 : (k : ℕ) < (j : ℕ)
  · have hki : (k : ℕ) < i.1 - 1 := by omega
    have hki2 : (k : ℕ) < (i : ℕ) := by omega
    simp [h1, hki, hki2]
  · by_cases h2 : (k : ℕ) = (j : ℕ)
    · by_cases hij : (j : ℕ) + 1 = (i : ℕ)
      · have hk_eq : (k : ℕ) = i.1 - 1 := by omega
        let im1 : Fin n := ⟨i.1 - 1, by omega⟩
        rw [if_neg h1, if_pos h2,
          if_pos (by simp; omega : (j.castSucc : ℕ) < (i : ℕ)),
          if_neg (by simp; omega : ¬ (j.succ : ℕ) < (i : ℕ)),
          if_pos (by simp; omega : (j.succ : ℕ) = (i : ℕ)),
          if_neg (by omega : ¬ (k : ℕ) < i.1 - 1), if_pos hk_eq,
          if_neg (by simp [im1]; omega : ¬ im1.castSucc.1 < (j.castSucc : ℕ)),
          if_pos (by simp [im1]; omega : im1.castSucc.1 = (j.castSucc : ℕ)),
          if_neg (by simp [im1]; omega : ¬ im1.succ.1 < (j.castSucc : ℕ)),
          if_neg (by simp [im1]; omega : im1.succ.1 ≠ (j.castSucc : ℕ))]
        rw [mul_assoc, show i.castSucc = j.castSucc.succ from Fin.ext (by simp; omega),
          show i.succ = im1.succ.succ from Fin.ext (by simp [im1]; omega)]
      · have hki : (k : ℕ) < i.1 - 1 := by omega
        rw [if_neg h1, if_pos h2,
          if_pos (by simp; omega : (j.castSucc : ℕ) < (i : ℕ)),
          if_pos (by simp; omega : (j.succ : ℕ) < (i : ℕ)),
          if_pos hki,
          if_neg (by simp; omega : ¬ (k.castSucc : ℕ) < (j.castSucc : ℕ)),
          if_pos (by simp; omega : (k.castSucc : ℕ) = (j.castSucc : ℕ))]
        congr 1
    · by_cases h3 : (k : ℕ) < i.1 - 1
      · rw [if_neg h1, if_neg h2, if_pos h3,
          if_pos (by simp; omega : (k.succ : ℕ) < (i : ℕ)),
          if_neg (by simp; omega : ¬ (k.castSucc : ℕ) < (j.castSucc : ℕ)),
          if_neg (by simp; omega : (k.castSucc : ℕ) ≠ (j.castSucc : ℕ))]
        congr 1
      · by_cases h4 : (k : ℕ) = i.1 - 1
        · let im1 : Fin n := ⟨i.1 - 1, by omega⟩
          rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4,
            if_neg (by simp; omega : ¬ (k.succ : ℕ) < (i : ℕ)),
            if_pos (by simp; omega : (k.succ : ℕ) = (i : ℕ)),
            if_neg (by simp [im1]; omega : ¬ im1.castSucc.1 < (j.castSucc : ℕ)),
            if_neg (by simp [im1]; omega : im1.castSucc.1 ≠ (j.castSucc : ℕ)),
            if_neg (by simp [im1]; omega : ¬ im1.succ.1 < (j.castSucc : ℕ)),
            if_neg (by simp [im1]; omega : im1.succ.1 ≠ (j.castSucc : ℕ))]
          congr 1 <;> (congr 1; ext; simp; omega)
        · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4,
            if_neg (by simp; omega : ¬ (k.succ : ℕ) < (i : ℕ)),
            if_neg (by simp; omega : (k.succ : ℕ) ≠ (i : ℕ)),
            if_neg (by simp; omega : ¬ (k.succ : ℕ) < (j.castSucc : ℕ)),
            if_neg (by simp; omega : (k.succ : ℕ) ≠ (j.castSucc : ℕ))]

private lemma hochschild_diff_sq (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) (f : Cochain k A n) :
    hochschildDiff k A (n + 1) (hochschildDiff k A n f) = 0 := by
  ext a
  change a 0 * (hochschildDiff k A n f) (Fin.tail a) +
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • (hochschildDiff k A n f) (mergeAt i a) +
      (-1 : ℤ) ^ (n + 2) • ((hochschildDiff k A n f) (Fin.init a) * a (Fin.last (n + 1))) = 0
  have hL :
      a 0 * (a 1 * f (Fin.tail (Fin.tail a)) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • f (mergeAt j (Fin.tail a)) +
        (-1 : ℤ) ^ (n + 1) • (f (Fin.init (Fin.tail a)) * (Fin.tail a) (Fin.last n))) =
      a 0 * a 1 * f (Fin.tail (Fin.tail a)) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • (a 0 * f (mergeAt j (Fin.tail a))) +
        (-1 : ℤ) ^ (n + 1) • (a 0 * (f (Fin.init (Fin.tail a)) * a (Fin.last (n + 1)))) := by
    simp only [mul_add, Finset.mul_sum, Algebra.mul_smul_comm]
    rw [mul_assoc]
    rfl
  have hM0 :
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • ((mergeAt i a) 0 * f (Fin.tail (mergeAt i a))) =
        -(a 0 * a 1 * f (Fin.tail (Fin.tail a))) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 2) • (a 0 * f (mergeAt j (Fin.tail a))) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, mergeAt_zero_apply,
      mergeAt_zero_tail, Fin.val_succ, mergeAt_succ_zero, mergeAt_succ_tail]
  have hML :
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) •
          ((-1 : ℤ) ^ (n + 1) • (f (Fin.init (mergeAt i a)) * (mergeAt i a) (Fin.last n))) =
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1 + (n + 1)) •
            (f (mergeAt j (Fin.init a)) * a (Fin.last (n + 1))) +
          (-1 : ℤ) ^ (n + 1 + (n + 1)) •
            (f (Fin.init (Fin.init a)) * (a (Fin.last n).castSucc * a (Fin.last (n + 1)))) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, mergeAt_castSucc_init, mergeAt_castSucc_last,
      Fin.val_last, mergeAt_last_init, mergeAt_last_apply, smul_smul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_add]
    · rw [← pow_add]
  have hR :
      (-1 : ℤ) ^ (n + 2) •
        (((Fin.init a) 0 * f (Fin.tail (Fin.init a)) +
          ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • f (mergeAt j (Fin.init a)) +
          (-1 : ℤ) ^ (n + 1) • (f (Fin.init (Fin.init a)) * (Fin.init a) (Fin.last n))) *
          a (Fin.last (n + 1))) =
      (-1 : ℤ) ^ (n + 2) • (a 0 * (f (Fin.init (Fin.tail a)) * a (Fin.last (n + 1)))) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1 + (n + 2)) •
            (f (mergeAt j (Fin.init a)) * a (Fin.last (n + 1))) +
        (-1 : ℤ) ^ (n + 1 + (n + 2)) •
            (f (Fin.init (Fin.init a)) * (a (Fin.last n).castSucc * a (Fin.last (n + 1)))) := by
    simp only [add_mul, Finset.sum_mul, zsmul_add, smul_smul, Finset.smul_sum, smul_mul_assoc]
    have ht_init : Fin.tail (Fin.init a) = Fin.init (Fin.tail a) := by
      ext j
      simp [Fin.tail, Fin.init, Fin.castSucc_succ]
    have h0_init : (Fin.init a) 0 = a 0 := rfl
    have hlast_init : (Fin.init a) (Fin.last n) = a (Fin.last n).castSucc := rfl
    rw [ht_init, h0_init, hlast_init]
    congr 1
    · congr 1
      · simp only [mul_assoc]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_add, show (n + 2) + ((j : ℕ) + 1) = (j : ℕ) + 1 + (n + 2) from by omega]
    · rw [← pow_add, show (n + 2) + (n + 1) = n + 1 + (n + 2) from by omega, mul_assoc]
  have hMM :
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) •
          ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • f (mergeAt j (mergeAt i a)) = 0 := by
    simp_rw [Finset.smul_sum, smul_smul, ← pow_add]
    rw [← Finset.sum_product']
    let swap : Fin (n + 1) × Fin n → Fin (n + 1) × Fin n := fun p =>
      if h : (p.2 : ℕ) < (p.1 : ℕ) then
        (p.2.castSucc, ⟨p.1.1 - 1, by have := p.1.isLt; have := p.2.isLt; omega⟩)
      else
        (p.2.succ, ⟨p.1.1, by have := p.1.isLt; have := p.2.isLt; omega⟩)
    refine Finset.sum_involution (fun p _ => swap p) ?_ ?_ ?_ ?_
    · intro p _
      dsimp only [swap]
      split_ifs with h
      · have hlt : (p.2 : ℕ) < (p.1 : ℕ) := h
        let q2 : Fin n := ⟨p.1.1 - 1, by have := p.1.isLt; have := p.2.isLt; omega⟩
        have heq_m : mergeAt q2 (mergeAt p.2.castSucc a) = mergeAt p.2 (mergeAt p.1 a) :=
          (mergeAt_mergeAt_lt p.1 p.2 hlt a).symm
        rw [heq_m]
        have hexp2 : (p.1 : ℕ) + 1 + ((p.2 : ℕ) + 1) =
            ((p.2.castSucc : ℕ) + 1 + ((q2 : ℕ) + 1)) + 1 := by
          simp [q2]; omega
        rw [hexp2, pow_succ, mul_neg_one, neg_zsmul]
        dsimp only [q2]
        rw [neg_add_cancel]
      · have hle : (p.1 : ℕ) ≤ (p.2 : ℕ) := Nat.le_of_not_lt h
        let q1 : Fin (n + 1) := p.2.succ
        let q2 : Fin n := ⟨p.1.1, by have := p.1.isLt; have := p.2.isLt; omega⟩
        have hlt : (q2 : ℕ) < (q1 : ℕ) := by simp [q1, q2]; omega
        have heq_m : mergeAt p.2 (mergeAt p.1 a) = mergeAt q2 (mergeAt q1 a) :=
          (mergeAt_mergeAt_lt q1 q2 hlt a).symm
        rw [heq_m]
        have hexp : (q1 : ℕ) + 1 + ((q2 : ℕ) + 1) =
            ((p.1 : ℕ) + 1 + ((p.2 : ℕ) + 1)) + 1 := by
          simp [q1, q2]; omega
        rw [hexp, pow_succ, mul_neg_one, neg_zsmul, add_neg_cancel]
    · intro p _ _
      dsimp only [swap]
      split_ifs with h
      · intro heq
        have := congrArg (fun x => (x.1 : ℕ)) heq
        simp at this
        omega
      · intro heq
        have := congrArg (fun x => (x.1 : ℕ)) heq
        simp at this
        omega
    · intro p _; exact Finset.mem_univ _
    · intro p _
      dsimp only [swap]
      split_ifs with h1 h2 h3
      · exfalso; simp at h2; omega
      · ext <;> simp; omega
      · ext <;> simp
      · exfalso; simp at h3; omega
  have hsum_top :
      (a 0 * (hochschildDiff k A n f) (Fin.tail a) +
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • (hochschildDiff k A n f) (mergeAt i a) +
        (-1 : ℤ) ^ (n + 2) • ((hochschildDiff k A n f) (Fin.init a) * a (Fin.last (n + 1)))) =
      (a 0 * (a 1 * f (Fin.tail (Fin.tail a)) +
          ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • f (mergeAt j (Fin.tail a)) +
          (-1 : ℤ) ^ (n + 1) • (f (Fin.init (Fin.tail a)) * (Fin.tail a) (Fin.last n)))) +
        (∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) •
            ((mergeAt i a) 0 * f (Fin.tail (mergeAt i a))) +
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) •
            ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • f (mergeAt j (mergeAt i a)) +
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) •
            ((-1 : ℤ) ^ (n + 1) •
              (f (Fin.init (mergeAt i a)) * (mergeAt i a) (Fin.last n)))) +
        (-1 : ℤ) ^ (n + 2) •
          (((Fin.init a) 0 * f (Fin.tail (Fin.init a)) +
            ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • f (mergeAt j (Fin.init a)) +
            (-1 : ℤ) ^ (n + 1) • (f (Fin.init (Fin.init a)) * (Fin.init a) (Fin.last n))) *
            a (Fin.last (n + 1))) := by
    simp only [hochschildDiff, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk,
      smul_add, Finset.sum_add_distrib]
    rw [show (Fin.tail a) 0 = a 1 from rfl]
  rw [hsum_top, hL, hM0, hMM, hML, hR]
  have hpow : ∀ m : ℕ, (-1 : ℤ) ^ m + (-1 : ℤ) ^ (m + 1) = 0 := fun m => by
    rw [pow_succ]
    ring
  have hc1 :
      ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • (a 0 * f (mergeAt j (Fin.tail a))) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 2) • (a 0 * f (mergeAt j (Fin.tail a))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : (-1 : ℤ) ^ ((j : ℕ) + 1) + (-1 : ℤ) ^ ((j : ℕ) + 2) = 0 := hpow ((j : ℕ) + 1)
    rw [← add_zsmul, h, zero_zsmul]
  have hc2 :
      (-1 : ℤ) ^ (n + 1) • (a 0 * (f (Fin.init (Fin.tail a)) * a (Fin.last (n + 1)))) +
        (-1 : ℤ) ^ (n + 2) • (a 0 * (f (Fin.init (Fin.tail a)) * a (Fin.last (n + 1)))) = 0 := by
    have h : (-1 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ (n + 2) = 0 := hpow (n + 1)
    rw [← add_zsmul, h, zero_zsmul]
  have hc3 :
      ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1 + (n + 1)) •
          (f (mergeAt j (Fin.init a)) * a (Fin.last (n + 1))) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1 + (n + 2)) •
          (f (mergeAt j (Fin.init a)) * a (Fin.last (n + 1))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : (-1 : ℤ) ^ ((j : ℕ) + 1 + (n + 1)) + (-1 : ℤ) ^ ((j : ℕ) + 1 + (n + 2)) = 0 := by
      rw [show (j : ℕ) + 1 + (n + 2) = ((j : ℕ) + 1 + (n + 1)) + 1 from by omega]
      exact hpow _
    rw [← add_zsmul, h, zero_zsmul]
  have hc4 :
      (-1 : ℤ) ^ (n + 1 + (n + 1)) •
          (f (Fin.init (Fin.init a)) * (a (Fin.last n).castSucc * a (Fin.last (n + 1)))) +
        (-1 : ℤ) ^ (n + 1 + (n + 2)) •
          (f (Fin.init (Fin.init a)) * (a (Fin.last n).castSucc * a (Fin.last (n + 1)))) = 0 := by
    have h : (-1 : ℤ) ^ (n + 1 + (n + 1)) + (-1 : ℤ) ^ (n + 1 + (n + 2)) = 0 := by
      rw [show n + 1 + (n + 2) = (n + 1 + (n + 1)) + 1 from by omega]
      exact hpow _
    rw [← add_zsmul, h, zero_zsmul]
  calc
    a 0 * a 1 * f (Fin.tail (Fin.tail a)) +
          ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • (a 0 * f (mergeAt j (Fin.tail a))) +
        (-1 : ℤ) ^ (n + 1) • (a 0 * (f (Fin.init (Fin.tail a)) * a (Fin.last (n + 1)))) +
      (-(a 0 * a 1 * f (Fin.tail (Fin.tail a))) +
          ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 2) • (a 0 * f (mergeAt j (Fin.tail a))) +
        0 +
        (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1 + (n + 1)) •
            (f (mergeAt j (Fin.init a)) * a (Fin.last (n + 1))) +
          (-1 : ℤ) ^ (n + 1 + (n + 1)) •
            (f (Fin.init (Fin.init a)) * (a (Fin.last n).castSucc * a (Fin.last (n + 1)))))) +
      ((-1 : ℤ) ^ (n + 2) • (a 0 * (f (Fin.init (Fin.tail a)) * a (Fin.last (n + 1)))) +
          ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1 + (n + 2)) •
            (f (mergeAt j (Fin.init a)) * a (Fin.last (n + 1))) +
        (-1 : ℤ) ^ (n + 1 + (n + 2)) •
          (f (Fin.init (Fin.init a)) * (a (Fin.last n).castSucc * a (Fin.last (n + 1)))))
      = (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) • (a 0 * f (mergeAt j (Fin.tail a))) +
            ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 2) • (a 0 * f (mergeAt j (Fin.tail a)))) +
          ((-1 : ℤ) ^ (n + 1) • (a 0 * (f (Fin.init (Fin.tail a)) * a (Fin.last (n + 1)))) +
            (-1 : ℤ) ^ (n + 2) • (a 0 * (f (Fin.init (Fin.tail a)) * a (Fin.last (n + 1))))) +
          (∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1 + (n + 1)) •
              (f (mergeAt j (Fin.init a)) * a (Fin.last (n + 1))) +
            ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1 + (n + 2)) •
              (f (mergeAt j (Fin.init a)) * a (Fin.last (n + 1)))) +
          ((-1 : ℤ) ^ (n + 1 + (n + 1)) •
              (f (Fin.init (Fin.init a)) * (a (Fin.last n).castSucc * a (Fin.last (n + 1)))) +
            (-1 : ℤ) ^ (n + 1 + (n + 2)) •
              (f (Fin.init (Fin.init a)) * (a (Fin.last n).castSucc * a (Fin.last (n + 1))))) := by
        abel
    _ = 0 := by rw [hc1, hc2, hc3, hc4]; simp

/-! ### Part 2: Automorphism equivariance -/

private lemma actCochain_diff (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) (φ : A ≃ₐ[k] A) (f : Cochain k A n) :
    actCochain k A φ (hochschildDiff k A n f) =
      hochschildDiff k A n (actCochain k A φ f) := by
  ext a
  simp only [actCochain, hochschildDiff, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk]
  simp only [map_add, map_sum, map_zsmul, map_mul, φ.apply_symm_apply]
  have htail : (fun j : Fin n => φ.symm (Fin.tail a j)) =
      Fin.tail (fun i : Fin (n + 1) => φ.symm (a i)) := rfl
  have hinit : (fun j : Fin n => φ.symm (Fin.init a j)) =
      Fin.init (fun i : Fin (n + 1) => φ.symm (a i)) := rfl
  have hmerge : ∀ i : Fin n,
      (fun j : Fin n => φ.symm (mergeAt i a j)) =
        mergeAt i (fun k : Fin (n + 1) => φ.symm (a k)) := by
    intro i
    ext j
    dsimp only [mergeAt]
    split_ifs <;> simp [map_mul]
  simp_rw [htail, hinit, hmerge]

/-! ### Part 3: Inner automorphisms act trivially on cohomology -/

private def insU {A : Type*} [Ring A] {m : ℕ} (u : Aˣ)
    (j : Fin (m + 1)) (a : Fin m → A) : Fin (m + 1) → A :=
  fun k =>
    if h1 : (k : ℕ) < (j : ℕ) then a ⟨k, by have := j.isLt; omega⟩
    else if h2 : (k : ℕ) = (j : ℕ) then (u : A)
    else (u⁻¹ : Aˣ) * a ⟨k.1 - 1, by have := k.isLt; omega⟩ * (u : A)

private lemma insU_update_add {A : Type*} [Ring A] {m : ℕ} [DecidableEq (Fin m)] (u : Aˣ)
    (j : Fin (m + 1)) (a : Fin m → A) (r : Fin m) (z : A) :
    insU u j (Function.update a r z) =
      Function.update (insU u j a)
        (if (r : ℕ) < (j : ℕ) then r.castSucc else r.succ)
        (if (r : ℕ) < (j : ℕ) then z else (u⁻¹ : Aˣ) * z * (u : A)) := by
  ext k
  have hk := k.isLt
  have hj := j.isLt
  have hr := r.isLt
  simp only [Function.update_apply, insU]
  by_cases hkj : (k : ℕ) < (j : ℕ)
  · rw [dif_pos hkj, dif_pos hkj]
    by_cases hrj : (r : ℕ) < (j : ℕ)
    · rw [if_pos hrj, if_pos hrj]
      have hke : k = r.castSucc ↔ (⟨k.1, by omega⟩ : Fin m) = r := by
        simp [Fin.ext_iff]
      by_cases hkr : (⟨k.1, by omega⟩ : Fin m) = r
      · rw [if_pos hkr, if_pos (hke.mpr hkr)]
      · rw [if_neg hkr, if_neg (mt hke.mp hkr)]
    · rw [if_neg hrj, if_neg hrj]
      have hne1 : (⟨k.1, by omega⟩ : Fin m) ≠ r := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : k ≠ r.succ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [if_neg hne1, if_neg hne2]
  · rw [dif_neg hkj, dif_neg hkj]
    by_cases hkej : (k : ℕ) = (j : ℕ)
    · rw [dif_pos hkej, dif_pos hkej]
      by_cases hrj : (r : ℕ) < (j : ℕ)
      · rw [if_pos hrj]
        have hne : k ≠ r.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [if_neg hne]
      · rw [if_neg hrj]
        have hne : k ≠ r.succ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [if_neg hne]
    · rw [dif_neg hkej, dif_neg hkej]
      by_cases hrj : (r : ℕ) < (j : ℕ)
      · rw [if_pos hrj, if_pos hrj]
        have hne1 : (⟨k.1 - 1, by omega⟩ : Fin m) ≠ r := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : k ≠ r.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [if_neg hne1, if_neg hne2]
      · rw [if_neg hrj, if_neg hrj]
        have hke : k = r.succ ↔ (⟨k.1 - 1, by omega⟩ : Fin m) = r := by
          simp [Fin.ext_iff]; omega
        by_cases hkr : (⟨k.1 - 1, by omega⟩ : Fin m) = r
        · rw [if_pos hkr, if_pos (hke.mpr hkr)]
        · rw [if_neg hkr, if_neg (mt hke.mp hkr)]

private def homotopyOp (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    (m : ℕ) (u : Aˣ) (f : Cochain k A (m + 1)) : Cochain k A m where
  toFun a := ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) • (f (insU u j a) * (u⁻¹ : Aˣ))
  map_update_add' := by
    intro instDec a r x y
    have hterm : ∀ j : Fin (m + 1),
        f (insU u j (Function.update a r (x + y))) =
          f (insU u j (Function.update a r x)) + f (insU u j (Function.update a r y)) := by
      intro j
      rw [@insU_update_add _ _ _ instDec, @insU_update_add _ _ _ instDec,
        @insU_update_add _ _ _ instDec]
      split_ifs
      · exact f.map_update_add _ _ x y
      · rw [mul_add, add_mul, f.map_update_add]
    simp_rw [hterm, add_mul, smul_add, Finset.sum_add_distrib]
  map_update_smul' := by
    intro instDec a r c x
    have hterm : ∀ j : Fin (m + 1),
        f (insU u j (Function.update a r (c • x))) =
          c • f (insU u j (Function.update a r x)) := by
      intro j
      rw [@insU_update_add _ _ _ instDec, @insU_update_add _ _ _ instDec]
      split_ifs
      · exact f.map_update_smul _ _ c x
      · rw [mul_smul_comm, Algebra.smul_mul_assoc, f.map_update_smul]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hterm j, Algebra.smul_mul_assoc, smul_comm c]

private lemma insU_zero_zero {A : Type*} [Ring A] {m : ℕ} (u : Aˣ) (a : Fin m → A) :
    insU u 0 a 0 = (u : A) := by
  simp [insU]

private lemma insU_zero_tail {A : Type*} [Ring A] {m : ℕ} (u : Aˣ) (a : Fin (m + 1) → A) :
    Fin.tail (insU u 0 a) = fun i => (u⁻¹ : Aˣ) * a i * (u : A) := by
  ext i
  simp [Fin.tail, insU]

private lemma insU_succ_zero {A : Type*} [Ring A] {m : ℕ} (u : Aˣ) (j : Fin (m + 1))
    (a : Fin (m + 1) → A) :
    insU u j.succ a 0 = a 0 := by
  simp [insU]

private lemma insU_succ_tail {A : Type*} [Ring A] {m : ℕ} (u : Aˣ) (j : Fin (m + 1))
    (a : Fin (m + 1) → A) :
    Fin.tail (insU u j.succ a) = insU u j (Fin.tail a) := by
  ext k
  simp only [Fin.tail, insU, Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  split_ifs
  · rfl
  · rfl
  · congr 3
    ext
    dsimp [Fin.succ]
    omega

private lemma insU_last_last {A : Type*} [Ring A] {m : ℕ} (u : Aˣ) (a : Fin (m + 1) → A) :
    insU u (Fin.last (m + 1)) a (Fin.last (m + 1)) = (u : A) := by
  simp [insU]

private lemma insU_last_init {A : Type*} [Ring A] {m : ℕ} (u : Aˣ) (a : Fin (m + 1) → A) :
    Fin.init (insU u (Fin.last (m + 1)) a) = a := by
  ext k
  have hk := k.isLt
  simp [Fin.init, insU, hk]

private lemma insU_castSucc_last {A : Type*} [Ring A] {m : ℕ} (u : Aˣ) (j : Fin (m + 1))
    (a : Fin (m + 1) → A) :
    insU u j.castSucc a (Fin.last (m + 1)) = (u⁻¹ : Aˣ) * a (Fin.last m) * (u : A) := by
  have hj := j.isLt
  have h1 : ¬ m + 1 < (j : ℕ) := by omega
  have h2 : m + 1 ≠ (j : ℕ) := by omega
  simp [insU, h1, h2]
  rfl

private lemma insU_castSucc_init {A : Type*} [Ring A] {m : ℕ} (u : Aˣ) (j : Fin (m + 1))
    (a : Fin (m + 1) → A) :
    Fin.init (insU u j.castSucc a) = insU u j (Fin.init a) := by
  ext k
  simp only [Fin.init, insU, Fin.val_castSucc]
  split_ifs <;> rfl

private lemma mergeAt_insU_diag {A : Type*} [Ring A] {m : ℕ} (u : Aˣ)
    (i : Fin (m + 1)) (a : Fin (m + 1) → A) :
    mergeAt i (insU u i.castSucc a) = mergeAt i (insU u i.succ a) := by
  ext k
  have hk := k.isLt
  have hi := i.isLt
  dsimp only [mergeAt, insU]
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases h1 : (k : ℕ) < (i : ℕ)
  · rw [if_pos h1, if_pos h1, dif_pos h1, dif_pos (by omega : (k : ℕ) < (i : ℕ) + 1)]
  · by_cases h2 : (k : ℕ) = (i : ℕ)
    · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, dif_neg (lt_irrefl _), dif_pos True.intro,
        dif_neg (by omega : ¬ (i : ℕ) + 1 < (i : ℕ)),
        dif_neg (by omega : (i : ℕ) + 1 ≠ (i : ℕ)),
        dif_pos (by omega : (i : ℕ) < (i : ℕ) + 1),
        dif_neg (lt_irrefl _), dif_pos True.intro]
      have hidx : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp)
      rw [hidx]
      simp only [mul_assoc, Units.mul_inv_cancel_left]
    · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2,
        dif_neg (by omega : ¬ (k : ℕ) + 1 < (i : ℕ)),
        dif_neg (by omega : (k : ℕ) + 1 ≠ (i : ℕ)),
        dif_neg (by omega : ¬ (k : ℕ) + 1 < (i : ℕ) + 1),
        dif_neg (by omega : (k : ℕ) + 1 ≠ (i : ℕ) + 1)]

private lemma mergeAt_insU_lt {A : Type*} [Ring A] {m : ℕ} (u : Aˣ)
    (i : Fin m) (j : Fin (m + 1)) (hlt : (i : ℕ) < (j : ℕ)) (a : Fin (m + 1) → A) :
    mergeAt i.castSucc (insU u j.succ a) = insU u j (mergeAt i a) := by
  ext k
  have hk := k.isLt
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [mergeAt, insU]
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hkj : (k : ℕ) < (j : ℕ)
  · by_cases hki : (k : ℕ) < (i : ℕ)
    · rw [if_pos hki, dif_pos (by omega : (k : ℕ) < (j : ℕ) + 1), dif_pos hkj, if_pos hki]
      rfl
    · by_cases hke : (k : ℕ) = (i : ℕ)
      · rw [if_neg hki, if_pos hke, dif_pos (by omega : (i : ℕ) < (j : ℕ) + 1),
          dif_pos (by omega : (i : ℕ) + 1 < (j : ℕ) + 1), dif_pos hkj, if_neg hki, if_pos hke]
        rfl
      · rw [if_neg hki, if_neg hke, dif_pos (by omega : (k : ℕ) + 1 < (j : ℕ) + 1),
          dif_pos hkj, if_neg hki, if_neg hke]
        rfl
  · by_cases hkej : (k : ℕ) = (j : ℕ)
    · rw [if_neg (by omega : ¬ (k : ℕ) < (i : ℕ)), if_neg (by omega : (k : ℕ) ≠ (i : ℕ)),
        dif_neg (by omega : ¬ (k : ℕ) + 1 < (j : ℕ) + 1),
        dif_pos (by omega : (k : ℕ) + 1 = (j : ℕ) + 1), dif_neg hkj, dif_pos hkej]
    · rw [if_neg (by omega : ¬ (k : ℕ) < (i : ℕ)), if_neg (by omega : (k : ℕ) ≠ (i : ℕ)),
        dif_neg (by omega : ¬ (k : ℕ) + 1 < (j : ℕ) + 1),
        dif_neg (by omega : (k : ℕ) + 1 ≠ (j : ℕ) + 1), dif_neg hkj, dif_neg hkej,
        if_neg (by omega : ¬ (k : ℕ) - 1 < (i : ℕ)), if_neg (by omega : (k : ℕ) - 1 ≠ (i : ℕ))]
      congr 3
      ext
      dsimp [Fin.succ]
      omega

private lemma mergeAt_insU_ge {A : Type*} [Ring A] {m : ℕ} (u : Aˣ)
    (i : Fin m) (j : Fin (m + 1)) (hle : (j : ℕ) ≤ (i : ℕ)) (a : Fin (m + 1) → A) :
    mergeAt i.succ (insU u j.castSucc a) = insU u j (mergeAt i a) := by
  ext k
  have hk := k.isLt
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [mergeAt, insU]
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hkj : (k : ℕ) < (j : ℕ)
  · rw [if_pos (by omega : (k : ℕ) < (i : ℕ) + 1), dif_pos hkj, dif_pos hkj,
      if_pos (by omega : (k : ℕ) < (i : ℕ))]
    rfl
  · by_cases hkej : (k : ℕ) = (j : ℕ)
    · rw [if_pos (by omega : (k : ℕ) < (i : ℕ) + 1), dif_neg hkj, dif_pos hkej, dif_neg hkj,
        dif_pos hkej]
    · by_cases hki : (k : ℕ) < (i : ℕ) + 1
      · rw [if_pos hki, dif_neg hkj, dif_neg hkej, dif_neg hkj, dif_neg hkej,
          if_pos (by omega : (k : ℕ) - 1 < (i : ℕ))]
        rfl
      · by_cases hkei : (k : ℕ) = (i : ℕ) + 1
        · rw [if_neg hki, if_pos hkei, dif_neg (by omega : ¬ (i : ℕ) + 1 < (j : ℕ)),
            dif_neg (by omega : (i : ℕ) + 1 ≠ (j : ℕ)),
            dif_neg (by omega : ¬ (i : ℕ) + 1 + 1 < (j : ℕ)),
            dif_neg (by omega : (i : ℕ) + 1 + 1 ≠ (j : ℕ)),
            dif_neg hkj, dif_neg hkej, if_neg (by omega : ¬ (k : ℕ) - 1 < (i : ℕ)),
            if_pos (by omega : (k : ℕ) - 1 = (i : ℕ))]
          simp only [mul_assoc, Units.mul_inv_cancel_left]
          have hidx1 : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin (m + 1)) = i.castSucc :=
            Fin.ext (by simp)
          have hidx2 : (⟨(i : ℕ) + 1 + 1 - 1, by omega⟩ : Fin (m + 1)) = i.succ :=
            Fin.ext (by simp)
          rw [hidx1, hidx2]
        · rw [if_neg hki, if_neg hkei, dif_neg (by omega : ¬ (k : ℕ) + 1 < (j : ℕ)),
            dif_neg (by omega : (k : ℕ) + 1 ≠ (j : ℕ)), dif_neg hkj, dif_neg hkej,
            if_neg (by omega : ¬ (k : ℕ) - 1 < (i : ℕ)), if_neg (by omega : (k : ℕ) - 1 ≠ (i : ℕ))]
          congr 3
          ext
          dsimp [Fin.succ]
          omega

private lemma innerAlgEquiv_apply {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (u : Aˣ) (x : A) : innerAlgEquiv k A u x = (u : A) * x * (u⁻¹ : Aˣ) := rfl

private lemma innerAlgEquiv_symm_apply {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (u : Aˣ) (x : A) : (innerAlgEquiv k A u).symm x = (u⁻¹ : Aˣ) * x * (u : A) := rfl

private lemma inner_homotopy_eq (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    (m : ℕ) (u : Aˣ) (f : Cochain k A (m + 1)) :
    hochschildDiff k A m (homotopyOp k A m u f) +
        homotopyOp k A (m + 1) u (hochschildDiff k A (m + 1) f) =
      actCochain k A (innerAlgEquiv k A u) f - f := by
  ext a
  simp only [add_apply, sub_apply, hochschildDiff, homotopyOp, actCochain,
    LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk,
    innerAlgEquiv_apply, innerAlgEquiv_symm_apply]
  have hS_split :
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
          ((insU u j a 0 * f (Fin.tail (insU u j a)) +
            ∑ i : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • f (mergeAt i (insU u j a)) +
            (-1 : ℤ) ^ (m + 2) • (f (Fin.init (insU u j a)) * insU u j a (Fin.last (m + 1)))) *
            (u⁻¹ : Aˣ)) =
        (∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
            (insU u j a 0 * f (Fin.tail (insU u j a)) * (u⁻¹ : Aˣ))) +
          (∑ j : Fin (m + 2), ∑ i : Fin (m + 1),
            (-1 : ℤ) ^ ((j : ℕ) + (i : ℕ) + 1) • (f (mergeAt i (insU u j a)) * (u⁻¹ : Aˣ))) +
          (∑ j : Fin (m + 2), (-1 : ℤ) ^ ((j : ℕ) + (m + 2)) •
            (f (Fin.init (insU u j a)) * insU u j a (Fin.last (m + 1)) * (u⁻¹ : Aˣ))) := by
    simp only [add_mul, Finset.sum_mul, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, smul_smul, ← pow_add, add_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, smul_smul, ← pow_add]
  have hS_left :
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
          (insU u j a 0 * f (Fin.tail (insU u j a)) * (u⁻¹ : Aˣ)) =
        (u : A) * f (fun i => (u⁻¹ : Aˣ) * a i * (u : A)) * (u⁻¹ : Aˣ) -
          a 0 * ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) •
            (f (insU u j (Fin.tail a)) * (u⁻¹ : Aˣ)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, insU_zero_zero, insU_zero_tail,
      Fin.val_succ, insU_succ_zero, insU_succ_tail, Finset.mul_sum, Algebra.mul_smul_comm]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, mul_neg_one, neg_zsmul, mul_assoc]
  have hS_right :
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ ((j : ℕ) + (m + 2)) •
          (f (Fin.init (insU u j a)) * insU u j a (Fin.last (m + 1)) * (u⁻¹ : Aˣ)) =
        -f a - (-1 : ℤ) ^ (m + 1) •
          ((∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) •
            (f (insU u j (Fin.init a)) * (u⁻¹ : Aˣ))) * a (Fin.last m)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, insU_castSucc_init, insU_castSucc_last, Fin.val_last,
      insU_last_init, insU_last_last]
    have hlast_term :
        (-1 : ℤ) ^ (m + 1 + (m + 2)) • (f a * (u : A) * (u⁻¹ : Aˣ)) = -f a := by
      have hexp : m + 1 + (m + 2) = 2 * (m + 1) + 1 := by omega
      rw [hexp, pow_add, pow_mul, neg_one_pow_two, one_pow, one_mul, pow_one, neg_one_zsmul,
        mul_assoc, Units.mul_inv, mul_one]
    have hsum_term :
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ ((j : ℕ) + (m + 2)) •
            (f (insU u j (Fin.init a)) * ((u⁻¹ : Aˣ) * a (Fin.last m) * (u : A)) * (u⁻¹ : Aˣ)) =
          -((-1 : ℤ) ^ (m + 1) • ((∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) •
            (f (insU u j (Fin.init a)) * (u⁻¹ : Aˣ))) * a (Fin.last m))) := by
      simp only [Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul_u : f (insU u j (Fin.init a)) * ((u⁻¹ : Aˣ) * a (Fin.last m) * (u : A)) * (u⁻¹ : Aˣ) =
          f (insU u j (Fin.init a)) * (u⁻¹ : Aˣ) * a (Fin.last m) := by
        simp only [mul_assoc, Units.mul_inv, mul_one]
      rw [hmul_u, show (j : ℕ) + (m + 2) = (m + 1 + (j : ℕ)) + 1 from by omega, pow_succ,
        mul_neg_one, neg_zsmul, pow_add]
    rw [hlast_term, hsum_term, add_comm, ← sub_eq_neg_add]
    abel
  have hS_mid :
      (∑ j : Fin (m + 2), ∑ i : Fin (m + 1),
          (-1 : ℤ) ^ ((j : ℕ) + (i : ℕ) + 1) • (f (mergeAt i (insU u j a)) * (u⁻¹ : Aˣ))) +
        ∑ i : Fin m, (-1 : ℤ) ^ ((i : ℕ) + 1) •
          ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) • (f (insU u j (mergeAt i a)) * (u⁻¹ : Aˣ)) = 0 := by
    rw [← Finset.sum_product', Finset.univ_product_univ]
    let isDiag : Fin (m + 2) × Fin (m + 1) → Prop :=
      fun p => (p.1 : ℕ) = (p.2 : ℕ) ∨ (p.1 : ℕ) = (p.2 : ℕ) + 1
    classical
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := isDiag)]
    have hdiag0 :
        ∑ p ∈ Finset.univ.filter isDiag,
          (-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) • (f (mergeAt p.2 (insU u p.1 a)) * (u⁻¹ : Aˣ)) = 0 := by
      let swapD : Fin (m + 2) × Fin (m + 1) → Fin (m + 2) × Fin (m + 1) :=
        fun p => if (p.1 : ℕ) = (p.2 : ℕ) then (p.2.succ, p.2) else (p.2.castSucc, p.2)
      refine Finset.sum_involution (fun p _ => swapD p) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp.2 with h | h
        · have hp1 : p.1 = p.2.castSucc := Fin.ext h
          simp only [swapD, h, ↓reduceIte]
          rw [hp1, mergeAt_insU_diag u p.2 a]
          simp only [Fin.val_succ]
          have hexp1 : (-1 : ℤ) ^ ((p.2 : ℕ) + (p.2 : ℕ) + 1) = -1 := by
            rw [show (p.2 : ℕ) + (p.2 : ℕ) + 1 = 2 * (p.2 : ℕ) + 1 from by omega,
              pow_add, pow_mul, neg_one_pow_two, one_pow, one_mul, pow_one]
          have hexp2 : (-1 : ℤ) ^ ((p.2 : ℕ) + 1 + (p.2 : ℕ) + 1) = 1 := by
            rw [show (p.2 : ℕ) + 1 + (p.2 : ℕ) + 1 = 2 * ((p.2 : ℕ) + 1) from by omega,
              pow_mul, neg_one_pow_two, one_pow]
          rw [hexp1, hexp2, neg_one_zsmul, one_zsmul, neg_add_cancel]
        · have hp1 : p.1 = p.2.succ := Fin.ext h
          have hne : (p.1 : ℕ) ≠ (p.2 : ℕ) := by omega
          simp only [swapD, hne, ↓reduceIte]
          rw [hp1, ← mergeAt_insU_diag u p.2 a]
          simp only [Fin.val_castSucc, Fin.val_succ]
          have hexp : (p.2 : ℕ) + 1 + (p.2 : ℕ) + 1 = ((p.2 : ℕ) + (p.2 : ℕ) + 1) + 1 := by omega
          rw [hexp, pow_succ, mul_neg_one, neg_zsmul]
          abel
      · intro p _ _
        dsimp only [swapD]
        split_ifs with h
        · intro heq; have := congrArg (fun x => (x.1 : ℕ)) heq; simp at this; omega
        · intro heq; have := congrArg (fun x => (x.1 : ℕ)) heq; simp at this; omega
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [swapD]
        split_ifs <;> simp [isDiag]
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp.2 with h | h
        · simp only [swapD, h, ↓reduceIte, Fin.val_succ]
          rw [if_neg (by omega)]
          exact Prod.ext (Fin.ext h.symm) rfl
        · have hne : (p.1 : ℕ) ≠ (p.2 : ℕ) := by omega
          have h1 : p.1 = p.2.succ := Fin.ext h
          simp only [swapD, hne, ↓reduceIte, Fin.val_castSucc]
          exact Prod.ext h1.symm rfl
    have hnon :
        ∑ p ∈ Finset.univ.filter (fun p => ¬ isDiag p),
          (-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ) + 1) • (f (mergeAt p.2 (insU u p.1 a)) * (u⁻¹ : Aˣ)) =
        - ∑ i : Fin m, (-1 : ℤ) ^ ((i : ℕ) + 1) •
            ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) • (f (insU u j (mergeAt i a)) * (u⁻¹ : Aˣ)) := by
      simp_rw [Finset.smul_sum, smul_smul, ← pow_add]
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib]
      rw [← Finset.sum_product', Finset.univ_product_univ]
      apply Eq.symm
      refine Finset.sum_bij
        (fun (q : Fin m × Fin (m + 1)) _ =>
          if (q.1 : ℕ) < (q.2 : ℕ) then (q.2.succ, q.1.castSucc) else (q.2.castSucc, q.1.succ))
        ?_ ?_ ?_ ?_
      · intro q _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [isDiag]
        split_ifs with h <;> simp <;> omega
      · intro q₁ _ q₂ _ h
        split_ifs at h with h1 h2
        · have hq1 : (q₁.1 : ℕ) = (q₂.1 : ℕ) := by
            have := congrArg (fun x => (x.2 : ℕ)) h; simpa using this
          have hq2 : (q₁.2 : ℕ) = (q₂.2 : ℕ) := by
            have := congrArg (fun x => (x.1 : ℕ)) h; simpa using this
          ext <;> [exact hq1; exact hq2]
        · exfalso
          have hq1 : (q₁.1 : ℕ) = (q₂.1 : ℕ) + 1 := by
            have := congrArg (fun x => (x.2 : ℕ)) h; simpa using this
          have hq2 : (q₁.2 : ℕ) + 1 = (q₂.2 : ℕ) := by
            have := congrArg (fun x => (x.1 : ℕ)) h; simpa using this
          omega
        · exfalso
          have hq1 : (q₁.1 : ℕ) + 1 = (q₂.1 : ℕ) := by
            have := congrArg (fun x => (x.2 : ℕ)) h; simpa using this
          have hq2 : (q₁.2 : ℕ) = (q₂.2 : ℕ) + 1 := by
            have := congrArg (fun x => (x.1 : ℕ)) h; simpa using this
          omega
        · have hq1 : (q₁.1 : ℕ) = (q₂.1 : ℕ) := by
            have := congrArg (fun x => (x.2 : ℕ)) h; simpa using this
          have hq2 : (q₁.2 : ℕ) = (q₂.2 : ℕ) := by
            have := congrArg (fun x => (x.1 : ℕ)) h; simpa using this
          ext <;> [exact hq1; exact hq2]
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hnd : ¬ isDiag p := hp.2
        dsimp only [isDiag] at hnd
        have hp1 := p.1.isLt
        have hp2 := p.2.isLt
        by_cases hlt : (p.2 : ℕ) + 1 < (p.1 : ℕ)
        · refine ⟨(⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩), Finset.mem_univ _, ?_⟩
          have hq : (⟨p.2.1, by omega⟩ : Fin m).1 < (⟨p.1.1 - 1, by omega⟩ : Fin (m + 1)).1 := by
            simp; omega
          rw [if_pos hq]
          ext <;> (simp; try omega)
        · have hle : (p.1 : ℕ) < (p.2 : ℕ) := by omega
          refine ⟨(⟨p.2.1 - 1, by omega⟩, ⟨p.1.1, by omega⟩), Finset.mem_univ _, ?_⟩
          have hq : ¬ (⟨p.2.1 - 1, by omega⟩ : Fin m).1 < (⟨p.1.1, by omega⟩ : Fin (m + 1)).1 := by
            simp; omega
          rw [if_neg hq]
          ext <;> (simp; try omega)
      · intro q _
        split_ifs with h
        · rw [mergeAt_insU_lt u q.1 q.2 h a]
          simp only [Fin.val_succ, Fin.val_castSucc]
          rw [show (q.2 : ℕ) + 1 + (q.1 : ℕ) + 1 = ((q.1 : ℕ) + 1 + (q.2 : ℕ)) + 1 from by omega,
            pow_succ, mul_neg_one, neg_zsmul]
        · have hle : (q.2 : ℕ) ≤ (q.1 : ℕ) := Nat.le_of_not_lt h
          rw [mergeAt_insU_ge u q.1 q.2 hle a]
          simp only [Fin.val_castSucc, Fin.val_succ]
          rw [show (q.2 : ℕ) + ((q.1 : ℕ) + 1) + 1 = ((q.1 : ℕ) + 1 + (q.2 : ℕ)) + 1 from by omega,
            pow_succ, mul_neg_one, neg_zsmul]
    rw [hdiag0, zero_add, hnon, neg_add_cancel]
  rw [hS_split, hS_left, hS_right]
  have hmid_eq :
      ∑ j : Fin (m + 2), ∑ i : Fin (m + 1),
          (-1 : ℤ) ^ ((j : ℕ) + (i : ℕ) + 1) • (f (mergeAt i (insU u j a)) * (u⁻¹ : Aˣ)) =
        - ∑ i : Fin m, (-1 : ℤ) ^ ((i : ℕ) + 1) •
          ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) • (f (insU u j (mergeAt i a)) * (u⁻¹ : Aˣ)) :=
    eq_neg_of_add_eq_zero_left hS_mid
  rw [hmid_eq]
  simp only [mul_assoc]
  abel

private lemma inner_zero (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    (u : Aˣ) (f : Cochain k A 0) (hf : hochschildDiff k A 0 f = 0) :
    actCochain k A (innerAlgEquiv k A u) f = f := by
  ext a
  have ha : a = Fin.elim0 := funext fun i => Fin.elim0 i
  have h0 := congrArg (fun g : Cochain k A 1 => g (fun _ => (u : A))) hf
  simp only [hochschildDiff, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk,
    zero_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0
  have htail : Fin.tail (fun _ : Fin 1 => (u : A)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have hinit : Fin.init (fun _ : Fin 1 => (u : A)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [htail, hinit, zero_add, pow_one, neg_one_zsmul, ← sub_eq_add_neg] at h0
  have hcomm : (u : A) * f Fin.elim0 = f Fin.elim0 * (u : A) := sub_eq_zero.mp h0
  simp only [actCochain, MultilinearMap.coe_mk, innerAlgEquiv_apply, innerAlgEquiv_symm_apply]
  have hsub : (fun i : Fin 0 => (u⁻¹ : Aˣ) * a i * (u : A)) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [hsub, ha, hcomm, mul_assoc, Units.mul_inv, mul_one]

end OMA.P427559

open OMA.P427559 OMA.S_mo_427559 in
theorem OMA.solution : type_of% @OMA.S_mo_427559.main := by
  intro k A _ _ _
  refine ⟨hochschild_diff_sq k A, actCochain_diff k A, ?_⟩
  intro n u f hf
  cases n with
  | zero => exact inner_zero k A u f hf
  | succ m =>
    refine ⟨homotopyOp k A m u f, ?_⟩
    have h := inner_homotopy_eq k A m u f
    have h0 : homotopyOp k A (m + 1) u 0 = 0 := by
      ext a
      simp [homotopyOp]
    rw [hf, h0, add_zero] at h
    exact h
