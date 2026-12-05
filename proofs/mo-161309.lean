import OMAStatements.S_mo_161309

namespace OMA.P_mo_161309

open Finset Matrix OMA.S_mo_161309

section abstract

variable {M : Type} [AddCommGroup M] (ω : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (c : ℕ → M) (n : ℕ)
  (H : ℕ → M →ₗ[ℤ] M)

/-- A vector orthogonal to the first `k` cycles is fixed by the product of the first `k` twists. -/
lemma fixA (hH0 : ∀ x, H 0 x = x) (hHs : ∀ k x, H (k + 1) x = H k (x + ω x (c k) • c k)) :
    ∀ k x, (∀ i, i < k → ω x (c i) = 0) → H k x = x := by
  intro k
  induction k with
  | zero => intro x _; exact hH0 x
  | succ k ih =>
    intro x hx
    rw [hHs, hx k (Nat.lt_succ_self k), zero_smul, add_zero]
    exact ih x fun i hi => hx i (Nat.lt_succ_of_lt hi)

/-- The product of twists moves `c j` to `c (j + 1)`. -/
lemma shiftB
    (hω : ∀ i j, i < n → j < n →
      ω (c i) (c j) = if j = i + 1 then 1 else if i = j + 1 then -1 else 0)
    (hH0 : ∀ x, H 0 x = x) (hHs : ∀ k x, H (k + 1) x = H k (x + ω x (c k) • c k))
    (j : ℕ) (hj : j + 1 < n) : ∀ k, j + 2 ≤ k → k ≤ n → H k (c j) = c (j + 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    have e1 : ω (c j) (c (j + 1)) = 1 := by
      rw [hω j (j + 1) (by omega) (by omega), if_pos rfl]
    have e2 : ω (c j) (c j) = 0 := by
      rw [hω j j (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
    have e3 : ω (c (j + 1)) (c j) = -1 := by
      rw [hω (j + 1) j (by omega) (by omega), if_neg (by omega), if_pos rfl]
    have e5 : ω (c j + c (j + 1)) (c j) = 0 + -1 := by
      rw [map_add, LinearMap.add_apply, e2, e3]
    rw [show j + 2 = (j + 1) + 1 from rfl, hHs, e1, one_smul, hHs, e5]
    have e4 : c j + c (j + 1) + (0 + -1 : ℤ) • c j = c (j + 1) := by
      rw [zero_add, neg_one_smul]; abel
    rw [e4]
    apply fixA ω c H hH0 hHs
    intro i hi
    rw [hω (j + 1) i (by omega) (by omega)]
    rw [if_neg (by omega), if_neg (by omega)]
  | succ k hk ih =>
    intro hkn
    rw [hHs, hω j k (by omega) (by omega), if_neg (by omega), if_neg (by omega), zero_smul,
      add_zero]
    exact ih (by omega)

/-- The alternating sum `c k - c (k+1) + c (k+2) - ...` of the cycles of index `< n`. -/
def u (k : ℕ) : M := ∑ i ∈ range (n - k), (-1 : ℤ) ^ i • c (k + i)

lemma u_succ (k : ℕ) (hk : k < n) : u c n k = c k - u c n (k + 1) := by
  unfold u
  rw [show n - k = (n - (k + 1)) + 1 by omega, sum_range_succ']
  simp only [pow_zero, one_smul, add_zero]
  rw [add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ, mul_neg_one, neg_smul, show k + (i + 1) = k + 1 + i by omega]

lemma ω_u
    (hω : ∀ i j, i < n → j < n →
      ω (c i) (c j) = if j = i + 1 then 1 else if i = j + 1 then -1 else 0)
    (k : ℕ) (hk : k + 1 < n) : ω (u c n (k + 1)) (c k) = -1 := by
  unfold u
  rw [map_sum, LinearMap.sum_apply, sum_eq_single 0]
  · rw [pow_zero, one_smul, add_zero, hω (k + 1) k (by omega) (by omega), if_neg (by omega),
      if_pos rfl]
  · intro i hi hi0
    rw [mem_range] at hi
    rw [map_smul, LinearMap.smul_apply, hω (k + 1 + i) k (by omega) (by omega),
      if_neg (by omega), if_neg (by omega), smul_zero]
  · intro h
    exact absurd (mem_range.2 (by omega)) h

lemma Q
    (hω : ∀ i j, i < n → j < n →
      ω (c i) (c j) = if j = i + 1 then 1 else if i = j + 1 then -1 else 0)
    (hH0 : ∀ x, H 0 x = x) (hHs : ∀ k x, H (k + 1) x = H k (x + ω x (c k) • c k)) :
    ∀ k, k < n → H k (u c n k) = (-1 : ℤ) ^ k • u c n 0 := by
  intro k
  induction k with
  | zero => intro _; rw [hH0, pow_zero, one_smul]
  | succ k ih =>
    intro hk
    have e : u c n (k + 1) + ω (u c n (k + 1)) (c k) • c k = - u c n k := by
      rw [ω_u ω c n hω k hk, u_succ c n k (by omega), neg_one_smul]; abel
    rw [hHs, e, map_neg, ih (by omega), pow_succ, mul_neg_one, neg_smul]

/-- The product of all twists moves the last cycle to the alternating sum. -/
lemma top
    (hω : ∀ i j, i < n → j < n →
      ω (c i) (c j) = if j = i + 1 then 1 else if i = j + 1 then -1 else 0)
    (hH0 : ∀ x, H 0 x = x) (hHs : ∀ k x, H (k + 1) x = H k (x + ω x (c k) • c k))
    (m : ℕ) (hn : n = m + 1) : H n (c m) = (-1 : ℤ) ^ m • u c n 0 := by
  subst hn
  have e0 : ω (c m) (c m) = 0 := by
    rw [hω m m (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
  have e1 : u c (m + 1) m = c m := by
    unfold u
    rw [show m + 1 - m = 1 by omega]
    simp
  rw [hHs, e0, zero_smul, add_zero]
  have := Q ω c (m + 1) H hω hH0 hHs m (by omega)
  rw [e1] at this
  exact this

/-- For an odd number `2g + 1` of cycles, the alternating sum goes to `c 0`. -/
lemma bottom (g : ℕ)
    (hω : ∀ i j, i < 2 * g + 1 → j < 2 * g + 1 →
      ω (c i) (c j) = if j = i + 1 then 1 else if i = j + 1 then -1 else 0)
    (hH0 : ∀ x, H 0 x = x) (hHs : ∀ k x, H (k + 1) x = H k (x + ω x (c k) • c k)) :
    H (2 * g + 1) (u c (2 * g + 1) 0) = c 0 := by
  have ht := top ω c (2 * g + 1) H hω hH0 hHs (2 * g) rfl
  rw [Even.neg_one_pow ⟨g, by omega⟩, one_smul] at ht
  have e1 : u c (2 * g + 1) 0 = ∑ i ∈ range (2 * g), (-1 : ℤ) ^ i • c i + c (2 * g) := by
    unfold u
    rw [Nat.sub_zero, sum_range_succ, Even.neg_one_pow ⟨g, by omega⟩, one_smul]
    simp only [zero_add]
  have e2 : u c (2 * g + 1) 0 = ∑ i ∈ range (2 * g), (-1 : ℤ) ^ (i + 1) • c (i + 1) + c 0 := by
    unfold u
    rw [Nat.sub_zero, sum_range_succ']
    simp only [zero_add, pow_zero, one_smul]
  have e3 : H (2 * g + 1) (u c (2 * g + 1) 0)
      = ∑ i ∈ range (2 * g), (-1 : ℤ) ^ i • c (i + 1) + u c (2 * g + 1) 0 := by
    rw [congrArg (H (2 * g + 1)) e1, map_add, map_sum, ht]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [map_smul, shiftB ω c (2 * g + 1) H hω hH0 hHs i (by omega) (2 * g + 1) (by omega)
      (le_refl _)]
  rw [e3, e2, ← add_assoc, ← sum_add_distrib]
  have e4 : ∑ i ∈ range (2 * g), ((-1 : ℤ) ^ i • c (i + 1) + (-1 : ℤ) ^ (i + 1) • c (i + 1))
      = 0 := by
    apply sum_eq_zero
    intro i _
    rw [pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  rw [e4, zero_add]

lemma iter (g : ℕ)
    (hω : ∀ i j, i < 2 * g + 1 → j < 2 * g + 1 →
      ω (c i) (c j) = if j = i + 1 then 1 else if i = j + 1 then -1 else 0)
    (hH0 : ∀ x, H 0 x = x) (hHs : ∀ k x, H (k + 1) x = H k (x + ω x (c k) • c k)) :
    ∀ i j, j + i < 2 * g + 1 → (H (2 * g + 1) ^ i) (c j) = c (j + i) := by
  intro i
  induction i with
  | zero => intro j _; rfl
  | succ i ih =>
    intro j hj
    rw [pow_succ, Module.End.mul_apply,
      shiftB ω c (2 * g + 1) H hω hH0 hHs j (by omega) (2 * g + 1) (by omega) (le_refl _),
      ih (j + 1) (by omega), show j + 1 + i = j + (i + 1) by omega]

/-- The product of the `2g + 1` twists, raised to the power `2g + 2`, fixes every cycle. -/
lemma cycle_fixed (g : ℕ)
    (hω : ∀ i j, i < 2 * g + 1 → j < 2 * g + 1 →
      ω (c i) (c j) = if j = i + 1 then 1 else if i = j + 1 then -1 else 0)
    (hH0 : ∀ x, H 0 x = x) (hHs : ∀ k x, H (k + 1) x = H k (x + ω x (c k) • c k))
    (j : ℕ) (hj : j < 2 * g + 1) : (H (2 * g + 1) ^ (2 * g + 2)) (c j) = c j := by
  have ht := top ω c (2 * g + 1) H hω hH0 hHs (2 * g) rfl
  rw [Even.neg_one_pow ⟨g, by omega⟩, one_smul] at ht
  have hb := bottom ω c H g hω hH0 hHs
  have h1 := iter ω c H g hω hH0 hHs (2 * g - j) j (by omega)
  have h2 := iter ω c H g hω hH0 hHs j 0 (by omega)
  rw [show j + (2 * g - j) = 2 * g by omega] at h1
  rw [zero_add] at h2
  rw [show 2 * g + 2 = j + (1 + (1 + (2 * g - j))) by omega, pow_add, pow_add, pow_add, pow_one,
    Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, h1, ht, hb, h2]

end abstract

/-- The intersection form as a bilinear map. -/
def om (g : ℕ) : (Fin (2 * g) → ℤ) →ₗ[ℤ] (Fin (2 * g) → ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x ⬝ᵥ (S_mo_161309.J g *ᵥ y))
    (fun x y z => add_dotProduct x y _)
    (fun a x y => smul_dotProduct a x _)
    (fun x y z => by rw [mulVec_add, dotProduct_add])
    (fun a x y => by rw [mulVec_smul, dotProduct_smul])

lemma om_apply (g : ℕ) (x y : Fin (2 * g) → ℤ) : om g x y = x ⬝ᵥ (S_mo_161309.J g *ᵥ y) := rfl

/-- Partial products of the twists. -/
def Pk (g k : ℕ) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ :=
  ((List.range k).map fun k => twist g (cyc g k)).prod

lemma Pk_succ (g k : ℕ) : Pk g (k + 1) = Pk g k * twist g (cyc g k) := by
  unfold Pk
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

lemma twist_mulVec (g : ℕ) (c x : Fin (2 * g) → ℤ) :
    twist g c *ᵥ x = x + om g x c • c := by
  unfold twist
  rw [add_mulVec, one_mulVec, vecMulVec_mulVec, om_apply, dotProduct_comm, op_smul_eq_smul]

lemma JV (g : ℕ) (x : Fin (2 * g) → ℤ) (i : Fin (2 * g)) :
    (S_mo_161309.J g *ᵥ x) i = (if h : (i : ℕ) + 1 < 2 * g then x ⟨i + 1, h⟩ else 0)
      - (if h : 0 < (i : ℕ) then x ⟨i - 1, by omega⟩ else 0) := by
  have e : (S_mo_161309.J g *ᵥ x) i = ∑ j : Fin (2 * g), ((if (j : ℕ) = (i : ℕ) + 1 then x j else 0)
      - (if (i : ℕ) = (j : ℕ) + 1 then x j else 0)) := by
    unfold S_mo_161309.J mulVec dotProduct
    apply sum_congr rfl
    intro j _
    simp only [of_apply]
    split_ifs <;> omega
  rw [e, sum_sub_distrib]
  congr 1
  · by_cases h : (i : ℕ) + 1 < 2 * g
    · rw [dif_pos h, sum_eq_single (⟨i + 1, h⟩ : Fin (2 * g))]
      · simp
      · intro j _ hj
        rw [if_neg]
        intro hh
        exact hj (Fin.ext hh)
      · intro hh
        exact absurd (mem_univ _) hh
    · rw [dif_neg h]
      apply sum_eq_zero
      intro j _
      rw [if_neg]
      have := j.2
      omega
  · by_cases h : 0 < (i : ℕ)
    · rw [dif_pos h, sum_eq_single (⟨i - 1, by omega⟩ : Fin (2 * g))]
      · rw [if_pos]
        simp only []
        omega
      · intro j _ hj
        rw [if_neg]
        intro hh
        exact hj (Fin.ext (by simp only []; omega))
      · intro hh
        exact absurd (mem_univ _) hh
    · rw [dif_neg h]
      apply sum_eq_zero
      intro j _
      rw [if_neg]
      omega

lemma cyc_single (g k : ℕ) (hk : k < 2 * g) : cyc g k = Pi.single (⟨k, hk⟩ : Fin (2 * g)) 1 := by
  funext i
  unfold cyc
  rw [if_pos hk]
  by_cases h : (i : ℕ) = k
  · rw [if_pos h, show i = ⟨k, hk⟩ from Fin.ext h, Pi.single_eq_same]
  · rw [if_neg h, Pi.single_eq_of_ne]
    intro hh
    exact h (congrArg Fin.val hh)

lemma om_basis (g i j : ℕ) (hi : i < 2 * g) (hj : j < 2 * g + 1) :
    om g (cyc g i) (cyc g j) = if j = i + 1 then 1 else if i = j + 1 then -1 else 0 := by
  rw [om_apply, cyc_single g i hi, single_one_dotProduct, JV]
  unfold cyc
  simp only []
  split_ifs <;> omega

lemma om_anti (g : ℕ) (x y : Fin (2 * g) → ℤ) : om g x y = - om g y x := by
  have h : x ᵥ* S_mo_161309.J g = -(S_mo_161309.J g *ᵥ x) := by
    funext i
    simp only [vecMul, mulVec, dotProduct, Pi.neg_apply, S_mo_161309.J, of_apply]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    split_ifs <;> omega
  rw [om_apply, om_apply, dotProduct_mulVec, h, neg_dotProduct, dotProduct_comm]

lemma om_cyc (g : ℕ) : ∀ i j, i < 2 * g + 1 → j < 2 * g + 1 →
    om g (cyc g i) (cyc g j) = if j = i + 1 then 1 else if i = j + 1 then -1 else 0 := by
  intro i j hi hj
  by_cases h1 : i < 2 * g
  · exact om_basis g i j h1 hj
  · by_cases h2 : j < 2 * g
    · rw [om_anti, om_basis g j i h2 hi]
      split_ifs <;> omega
    · have hij : i = j := by omega
      subst hij
      have := om_anti g (cyc g i) (cyc g i)
      rw [if_neg (by omega), if_neg (by omega)]
      omega

lemma pow_mulVecLin (g : ℕ) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) :
    ∀ e x, (A.mulVecLin ^ e) x = (A ^ e) *ᵥ x := by
  intro e
  induction e with
  | zero => intro x; rw [pow_zero, pow_zero, one_mulVec]; rfl
  | succ e ih =>
    intro x
    rw [pow_succ, pow_succ, Module.End.mul_apply, ih, mulVecLin_apply, mulVec_mulVec]

end OMA.P_mo_161309

open OMA.P_mo_161309 OMA.S_mo_161309 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_161309.main := by
  intro g
  have hH0 : ∀ x : Fin (2 * g) → ℤ, (fun k => (Pk g k).mulVecLin) 0 x = x := by
    intro x
    change (Pk g 0) *ᵥ x = x
    unfold Pk
    simp
  have hHs : ∀ k (x : Fin (2 * g) → ℤ), (fun k => (Pk g k).mulVecLin) (k + 1) x
      = (fun k => (Pk g k).mulVecLin) k (x + om g x (cyc g k) • cyc g k) := by
    intro k x
    change (Pk g (k + 1)) *ᵥ x = (Pk g k) *ᵥ (x + om g x (cyc g k) • cyc g k)
    rw [Pk_succ, ← twist_mulVec, mulVec_mulVec]
  change Pk g (2 * g + 1) ^ (2 * g + 2) = 1
  ext i j
  have h := cycle_fixed (om g) (cyc g) (fun k => (Pk g k).mulVecLin) g (om_cyc g) hH0 hHs j
    (by have := j.2; omega)
  change ((Pk g (2 * g + 1)).mulVecLin ^ (2 * g + 2)) (cyc g j) = cyc g j at h
  rw [pow_mulVecLin, cyc_single g j j.2, mulVec_single_one] at h
  have := congrFun h i
  rw [Matrix.one_apply]
  rw [Pi.single_apply] at this
  simpa using this
