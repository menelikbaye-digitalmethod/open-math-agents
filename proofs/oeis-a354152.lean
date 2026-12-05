import OMAStatements.S_oeis_a354152

/-!
A formal proof of the even-index formula in OEIS A354152.
See Antonio Augusto Andre, Unranking S-avoiding permutations with two
forbidden offsets, arXiv:2610.23958, Theorem 6.3, for a paper proof.

The Ryser inclusion-exclusion lemma is adapted from the A183244 proof by
jiyongparkphysics (commit fc31510cf8cb8910a73579322ed3c31f790890a7,
research/A183244/A183244/PrefixClosed.lean). Reindexing the board turns
the two forbidden offsets into 0 and 2. In the weighted Ryser sum, stepping
by 2 on an even cycle splits the spin assignments into two cycles. The
two-by-two trace identity gives the single correction monomial.
-/

namespace OMA.Rook
open Finset

/-- Number of permutations supported on a Boolean board. -/
def countBoard (n : ℕ) (r : Fin n → Fin n → Bool) : ℕ :=
  ((univ : Finset (Equiv.Perm (Fin n))).filter fun p => ∀ i, r i (p i) = true).card

private abbrev BoardChoice {N : ℕ} (r : Fin N → Fin N → Bool) :=
  (i : Fin N) → {j : Fin N // r i j = true}

private def missed {N : ℕ} (r : Fin N → Fin N → Bool) (j : Fin N) :
    Finset (BoardChoice r) := univ.filter fun f => ∀ i, (f i).val ≠ j

private theorem all_used {N : ℕ} (r : Fin N → Fin N → Bool) (f : BoardChoice r) :
    f ∈ (univ : Finset (Fin N)).inf (fun j => (missed r j)ᶜ) ↔ Function.Surjective (fun i => (f i).val) := by
  classical
  rw [Finset.mem_inf]
  simp [missed,Function.Surjective]

private noncomputable def hitPerm {N : ℕ} (r : Fin N → Fin N → Bool) :
    ↥((univ : Finset (Fin N)).inf fun j => (missed r j)ᶜ) ≃
      ↥((univ : Finset (Equiv.Perm (Fin N))).filter fun p => ∀ i, r i (p i) = true) where
  toFun f := ⟨Equiv.ofBijective (fun i => (f.val i).val)
    (((all_used r f.val).mp f.property).bijective_of_finite),
    mem_filter.mpr ⟨mem_univ _, fun i => (f.val i).property⟩⟩
  invFun p := ⟨fun i => ⟨p.val i,(mem_filter.mp p.property).2 i⟩,
    (all_used r _).mpr p.val.surjective⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

private theorem avoids {N : ℕ} (r : Fin N → Fin N → Bool) (S : Finset (Fin N)) (f : BoardChoice r) :
    f ∈ S.inf (missed r) ↔ ∀ i, (f i).val ∉ S := by
  classical
  simp only [mem_inf, missed,mem_filter,mem_univ,true_and]
  constructor
  · intro h i hi
    exact h _ hi i rfl
  · intro h j hj i hij
    exact h i (hij ▸ hj)

private def independentRows {N : ℕ} (r : Fin N → Fin N → Bool) (S : Finset (Fin N)) :
    ↥(S.inf (missed r)) ≃ ((i : Fin N) → ↥(univ.filter fun j => j ∉ S ∧ r i j = true)) where
  toFun f i := ⟨(f.val i).val, mem_filter.mpr ⟨mem_univ _, (avoids r S _).mp f.property i,(f.val i).property⟩⟩
  invFun f := ⟨fun i => ⟨(f i).val,(mem_filter.mp (f i).property).2.2⟩,
    (avoids r S _).mpr (fun i => (mem_filter.mp (f i).property).2.1)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ryser's inclusion-exclusion formula for an arbitrary Boolean board. -/
theorem board_ryser (N : ℕ) (r : Fin N → Fin N → Bool) :
    (countBoard N r : ℤ) =
      ∑ S : Finset (Fin N), (-1 : ℤ)^S.card *
        ∏ i, ((univ.filter fun j => j ∉ S ∧ r i j = true).card : ℤ) := by
  classical
  have h1 : ((univ : Finset (Fin N)).inf fun j => (missed r j)ᶜ).card = countBoard N r := by
    simpa only [countBoard, Fintype.card_coe] using Fintype.card_congr (hitPerm r)
  rw [← h1, inclusion_exclusion_card_inf_compl, powerset_univ]
  apply sum_congr rfl
  intro S _
  congr 1
  have h2 := Fintype.card_congr (independentRows r S)
  simp only [Fintype.card_coe,Fintype.card_pi] at h2
  rw [h2,Nat.cast_prod]

open Polynomial

/-- The board obtained by forbidding the diagonal and the cells `(i,d i)`. -/
def avoidsCount {n : ℕ} (d : Fin n → Fin n) : ℕ :=
  ((univ : Finset (Equiv.Perm (Fin n))).filter fun p => ∀ i, p i ≠ i ∧ p i ≠ d i).card

noncomputable def spinWeight {n : ℕ} (q : ℤ) (d : Fin n → Fin n) (b : Fin n → Fin 2)
    (i : Fin n) : Polynomial ℤ :=
  C (q - ((b i).val : ℤ) - ((b (d i)).val : ℤ)) * X ^ (b i).val

noncomputable def spinZ {n : ℕ} (q : ℤ) (d : Fin n → Fin n) : Polynomial ℤ :=
  ∑ b : Fin n → Fin 2, ∏ i, spinWeight q d b i

private def bit {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Fin 2 :=
  if i ∈ S then 0 else 1

private def colors (n : ℕ) : Finset (Fin n) ≃ (Fin n → Fin 2) where
  toFun := bit
  invFun b := univ.filter fun i => b i = 0
  left_inv S := by ext i; by_cases h : i ∈ S <;> simp [bit, h]
  right_inv b := by
    funext i
    by_cases h : b i = 0
    · simp [bit, h]
    · have h1 : b i = 1 := by omega
      simp [bit, h1]

private theorem bits_degree {n : ℕ} (S : Finset (Fin n)) :
    ∑ i, (bit S i).val = Sᶜ.card := by
  calc
    _ = ∑ i : Fin n, if i ∈ Sᶜ then 1 else 0 := by
      apply sum_congr rfl; intro i _; by_cases h : i ∈ S <;> simp [bit, h]
    _ = _ := by
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp

private def productAt {n : ℕ} (q : ℤ) (d : Fin n → Fin n) (S : Finset (Fin n)) :=
  ∏ i, (q - ((bit S i).val : ℤ) - ((bit S (d i)).val : ℤ))

private theorem spin_coeff {n : ℕ} (q : ℕ) (d : Fin n → Fin n) :
    (spinZ q d).coeff q =
      ∑ S : Finset (Fin n), if q = Sᶜ.card then productAt q d S else 0 := by
  classical
  unfold spinZ
  rw [← (colors n).sum_comp (fun b => ∏ i, spinWeight (q : ℤ) d b i)]
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro S _
  change (∏ i, spinWeight (q : ℤ) d (bit S) i).coeff q = _
  simp only [spinWeight, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, bits_degree,
    coeff_C_mul_X_pow, productAt]

private theorem erasedCount {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) (hij : j ≠ i) :
    ((univ.filter fun x : Fin n => x ∉ S ∧ (x ≠ i ∧ x ≠ j)).card : ℤ) =
      (Sᶜ.card : ℤ) - (bit S i).val - (bit S j).val := by
  classical
  have heq : (univ.filter fun x : Fin n => x ∉ S ∧ (x ≠ i ∧ x ≠ j)) =
      (Sᶜ.erase i).erase j := by ext x; simp [and_comm, and_left_comm, and_assoc]
  have erase (T : Finset (Fin n)) (x : Fin n) :
      ((T.erase x).card : ℤ) = (T.card : ℤ) - (if x ∈ T then 1 else 0) := by
    by_cases hx : x ∈ T
    · rw [if_pos hx, cast_card_erase_of_mem hx]
    · rw [if_neg hx, erase_eq_of_notMem hx, sub_zero]
  rw [heq, erase, erase]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi,hj,hij,bit]

theorem avoidsCount_eq {n : ℕ} (d : Fin n → Fin n) (hd : ∀ i, d i ≠ i) :
    (avoidsCount d : ℤ) = ∑ q ∈ range (n+1), (-1 : ℤ)^(n-q) * (spinZ q d).coeff q := by
  classical
  let r : Fin n → Fin n → Bool := fun i j => decide (j ≠ i ∧ j ≠ d i)
  have h : avoidsCount d = countBoard n r := by simp [avoidsCount,countBoard,r]
  rw [h, board_ryser]
  simp_rw [spin_coeff, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  have hc : Sᶜ.card ≤ n := by simpa using card_le_univ (Sᶜ)
  have hs : n-Sᶜ.card = S.card := by
    have := card_add_card_compl S
    simp only [Fintype.card_fin] at this
    omega
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_range, Nat.lt_succ_iff,
    if_pos hc, hs]
  congr 1
  unfold productAt
  apply prod_congr rfl
  intro i _
  simpa [r] using erasedCount S i (d i) (hd i)

end OMA.Rook

namespace OMA.Menage

open Finset Equiv

/-- Sum of edge weights over all colorings of a finite functional graph. -/
noncomputable def partition {V B R : Type*} [Fintype V] [Fintype B] [CommSemiring R]
    (W : B → B → R) (d : V → V) : R := by
  classical
  exact ∑ c : V → B, ∏ i : V, W (c i) (c (d i))

private theorem partition_reindex {V U B R : Type*}
    [Fintype V] [Fintype U] [Fintype B] [CommSemiring R]
    (W : B → B → R) (e : V ≃ U) (dV : V → V) (dU : U → U)
    (h : ∀ i, dU (e i) = e (dV i)) : partition W dU = partition W dV := by
  classical
  let colors : (V → B) ≃ (U → B) := e.arrowCongr (Equiv.refl B)
  unfold partition
  rw [← colors.sum_comp]
  apply Finset.sum_congr rfl
  intro c _
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [h]
  simp [colors, Equiv.arrowCongr]

private theorem partition_split {V U B R : Type*}
    [Fintype V] [Fintype U] [Fintype B] [CommSemiring R]
    (W : B → B → R) (dV : V → V) (dU : U → U) :
    partition W (Sum.map dV dU) = partition W dV * partition W dU := by
  classical
  let _ : DecidableEq (V ⊕ U) := Classical.decEq _
  let colors := (Equiv.sumArrowEquivProdArrow V U B).symm
  unfold partition
  rw [← colors.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type]
  change (∑ a : V → B, ∑ b : U → B, (∏ i : V, W (a i) (a (dV i))) *
    (∏ j : U, W (b j) (b (dU j)))) = _
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private def parityIndex (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2*k) where
  toFun
    | .inl i => ⟨2*i.val, by omega⟩
    | .inr i => ⟨2*i.val+1, by omega⟩
  invFun i :=
    if i.val%2 = 0 then .inl ⟨i.val/2,by omega⟩ else .inr ⟨i.val/2,by omega⟩
  left_inv := by
    rintro (i|i) <;> simp [Fin.ext_iff]
    omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    by_cases e : i.val%2=0 <;> simp [e] <;> omega

private theorem rotate_value {n : ℕ} (i : Fin n) : (finRotate n i).val =
    if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

private theorem parity_rotate (k : ℕ) (i : Fin k ⊕ Fin k) :
    finRotate (2*k) (finRotate (2*k) (parityIndex k i)) =
      parityIndex k (Sum.map (finRotate k) (finRotate k) i) := by
  rcases i with i|i <;> apply Fin.ext <;>
    simp only [rotate_value, parityIndex, Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr] <;>
    split_ifs <;> omega

/-- Steps of length two around an even cycle give independent colorings on
    its parity classes, each identified with a cycle of half its size. -/
theorem partition_two_step {B R : Type*} [Fintype B] [CommSemiring R]
    (W : B → B → R) (k : ℕ) :
    partition W (fun i : Fin (2*k) => finRotate (2*k) (finRotate (2*k) i)) =
      (partition W (finRotate k))^2 := by
  rw [partition_reindex W (parityIndex k) (Sum.map (finRotate k) (finRotate k)) _
    (parity_rotate k), partition_split, pow_two]

end OMA.Menage

namespace OMA.Menage

open Polynomial

section Walks

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

omit [DecidableEq α] in
private theorem sum_over_words {n : ℕ} (f : (Fin (n+1) → α) → R) :
    (∑ v, f v) = ∑ a : α, ∑ v : Fin n → α, f (Fin.cons a v) := by
  calc
    (∑ v, f v) = ∑ p : α × (Fin n → α), f (Fin.cons p.1 p.2) :=
      ((Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- The weight of a walk from a to b through its ordered interior vertices. -/
private def walkWeight (M : Matrix α α R) {n : ℕ} (a b : α) (v : Fin n → α) : R :=
  ∏ i : Fin (n+1), M (@Fin.cons n (fun _ => α) a v i) (@Fin.snoc n (fun _ => α) v b i)

omit [Fintype α] [DecidableEq α] in
private theorem walkWeight_cons (M : Matrix α α R) {n : ℕ} (a b c : α) (v : Fin n → α) :
    walkWeight M a b (Fin.cons c v) = M a c * walkWeight M c b v := by
  unfold walkWeight
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem matrix_pow_walks (M : Matrix α α R) (n : ℕ) (a b : α) :
    (M^(n+1)) a b = ∑ v : Fin n → α, walkWeight M a b v := by
  induction n generalizing a b with
  | zero =>
    simp [walkWeight]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, sum_over_words]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => (walkWeight_cons M a b c v).symm

/-- Taking the trace identifies the endpoints and sums over all cyclic words. -/
theorem trace_pow_cycle {n : ℕ} (hn : 0 < n) (M : Matrix α α R) :
    (M^n).trace = ∑ v : Fin n → α, ∏ i, M (v i) (v (finRotate n i)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sum_over_words]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro a _
  change (M^(n+1)) a a = _
  rw [matrix_pow_walks]
  apply Finset.sum_congr rfl
  intro v _
  unfold walkWeight
  rw [Fin.snoc_eq_cons_rotate]

end Walks

/-- The trace–determinant identity for the square of a 2 by 2 matrix. -/
theorem trace_sq_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.trace ^ 2 = (M^2).trace + 2 * M.det := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem trace_pow_double {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (k : ℕ) :
    (M^k).trace ^ 2 = (M^(2*k)).trace + 2 * M.det^k := by
  rw [trace_sq_two, Matrix.det_pow, ← pow_mul, Nat.mul_comm k 2]

/-- Mark a selected vertex by X and weight an edge by q minus its endpoint bits. -/
noncomputable def transferMatrix (q : ℤ) : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  fun a b => C (q - (a.val : ℤ) - (b.val : ℤ)) * X ^ a.val

theorem det_transferMatrix (q : ℤ) : (transferMatrix q).det = -X := by
  simp [Matrix.det_fin_two, transferMatrix, map_sub]
  ring

theorem trace_transfer_double (q : ℤ) (k : ℕ) :
    ((transferMatrix q)^k).trace ^ 2 =
      ((transferMatrix q)^(2*k)).trace + 2 * (-X : Polynomial ℤ)^k := by
  rw [trace_pow_double, det_transferMatrix]

end OMA.Menage

namespace OMA.Menage
open OMA.S_oeis_a354152

private def preRotation (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun p := (finRotate n).trans p
  invFun p := (finRotate n).symm.trans p
  left_inv p := by
    apply Equiv.ext; intro i
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  right_inv p := by
    apply Equiv.ext; intro i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Reindexing the rows moves the forbidden offsets from {-1,1} to {0,2}. -/
theorem shift_board (n : ℕ) :
    a n = countAvoid n id (fun i => finRotate n (finRotate n i)) := by
  classical
  unfold a countAvoid
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  apply Fintype.card_congr
  apply (preRotation n).subtypeEquiv
  intro p
  change (∀ i, p i ≠ finRotate n i ∧ p i ≠ (finRotate n).symm i) ↔
    ∀ i, p (finRotate n i) ≠ i ∧ p (finRotate n i) ≠ finRotate n (finRotate n i)
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply, and_comm] using h (finRotate n i)
  · intro h i
    simpa only [Equiv.apply_symm_apply, and_comm] using h ((finRotate n).symm i)

theorem rotate_as_nat {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases h : i.val < n
    · obtain ⟨j,hj⟩ := i
      change j < n at h
      rw [finRotate_of_lt h, if_pos (show j+1 < n+1 by omega)]
    · have hi : i = Fin.last n := Fin.ext (by simp; omega)
      subst i
      simp

theorem rotate_no_fixed {n : ℕ} (h : 1 < n) (i : Fin n) : finRotate n i ≠ i := by
  intro he
  have v := congrArg Fin.val he
  rw [rotate_as_nat] at v
  split at v <;> omega

theorem double_rotate_no_fixed {n : ℕ} (h : 2 < n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro he
  have v := congrArg Fin.val he
  rw [rotate_as_nat, rotate_as_nat] at v
  split at v <;> split at * <;> omega

end OMA.Menage

namespace OMA.Menage
open Polynomial Finset

private theorem coeff_correction (k q : ℕ) :
    (2 * (-X : Polynomial ℤ)^k).coeff q = if q = k then 2 * (-1:ℤ)^k else 0 := by
  have h : 2 * (-X : Polynomial ℤ)^k = C (2 * (-1:ℤ)^k) * X^k := by
    simp only [map_mul, map_ofNat, map_pow, map_neg, map_one]
    rw [mul_assoc, ← mul_pow, neg_one_mul]
  rw [h, coeff_C_mul_X_pow]

/-- In Ryser's alternating sum the correction polynomial contributes exactly two. -/
theorem weighted_correction (k : ℕ) (P Q : ℕ → Polynomial ℤ)
    (h : ∀ q, P q = Q q + 2 * (-X)^k) :
    (∑ q ∈ range (2*k+1), (-1:ℤ)^(2*k-q) * (P q).coeff q) =
      (∑ q ∈ range (2*k+1), (-1:ℤ)^(2*k-q) * (Q q).coeff q) + 2 := by
  simp_rw [h, coeff_add, mul_add]
  rw [sum_add_distrib]
  congr 1
  rw [sum_eq_single k]
  · rw [coeff_correction, if_pos rfl, show 2*k-k=k by omega]
    have hh : (-1:ℤ)^k * (-1:ℤ)^k = 1 := by rw [← mul_pow]; simp
    calc
      _ = 2 * ((-1:ℤ)^k * (-1)^k) := by ring
      _ = 2 := by rw [hh, mul_one]
  · intro q _ hq
    rw [coeff_correction, if_neg hq, mul_zero]
  · intro hk
    exact False.elim (hk (mem_range.mpr (by omega)))

end OMA.Menage

namespace OMA.Menage

theorem spin_partition {n : ℕ} (q : ℤ) (d : Fin n → Fin n) :
    OMA.Rook.spinZ q d = partition (fun a b => transferMatrix q a b) d := by
  unfold OMA.Rook.spinZ partition
  apply Finset.sum_congr
  · ext; simp
  · intro b _; rfl

theorem spin_cycle {n : ℕ} (hn : 0 < n) (q : ℤ) :
    OMA.Rook.spinZ q (finRotate n) = ((transferMatrix q)^n).trace := by
  rw [spin_partition, trace_pow_cycle hn]
  unfold partition
  apply Finset.sum_congr
  · ext; simp
  · intro b _; rfl

/-- A step of two splits an even cycle in two. The trace identity then supplies the monomial. -/
theorem spin_correction (k : ℕ) (hk : 0 < k) (q : ℤ) :
    OMA.Rook.spinZ q (fun i : Fin (2*k) => finRotate _ (finRotate _ i)) =
      OMA.Rook.spinZ q (finRotate (2*k)) + 2 * (-Polynomial.X)^k := by
  rw [spin_partition, partition_two_step (fun a b => transferMatrix q a b) k]
  rw [← spin_partition q (finRotate k), spin_cycle hk, spin_cycle (by omega : 0 < 2*k)]
  exact trace_transfer_double q k

end OMA.Menage

theorem OMA.solution : type_of% @OMA.S_oeis_a354152.main := by
  intro k hk
  have h := OMA.Menage.weighted_correction k
    (fun q => OMA.Rook.spinZ q (fun i : Fin (2*k) => finRotate _ (finRotate _ i)))
    (fun q => OMA.Rook.spinZ q (finRotate (2*k)))
    (fun q => OMA.Menage.spin_correction k (by omega) q)
  rw [OMA.Menage.shift_board]
  unfold OMA.S_oeis_a354152.menagePerm
  change OMA.Rook.avoidsCount _ = OMA.Rook.avoidsCount _ + 2
  have eqi : (OMA.Rook.avoidsCount (fun i : Fin (2*k) => finRotate _ (finRotate _ i)) : ℤ) =
      OMA.Rook.avoidsCount (finRotate (2*k)) + 2 := by
    rw [OMA.Rook.avoidsCount_eq _ (OMA.Menage.double_rotate_no_fixed (by omega)),
      OMA.Rook.avoidsCount_eq _ (OMA.Menage.rotate_no_fixed (by omega))]
    exact h
  exact_mod_cast eqi
