import OMAStatements.S_mo_515472

namespace PascalGenerators

private def pascal (n p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j : Fin n => (i.val.choose j.val : ZMod p)

private def generated (n p : ℕ) : Submonoid (Matrix (Fin n) (Fin n) (ZMod p)) :=
  Submonoid.closure ({pascal n p, (pascal n p).transpose} : Set _)

private theorem includes_pascal (n p : ℕ) : pascal n p ∈ generated n p :=
  Submonoid.subset_closure (by simp)

private theorem includes_transpose (n p : ℕ) : (pascal n p).transpose ∈ generated n p :=
  Submonoid.subset_closure (by simp)

private theorem determinant_pascal (n p : ℕ) : (pascal n p).det = 1 := by
  have tri : (pascal n p).IsLowerTriangular := by
    intro i j hij
    simp [pascal, Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)]
  rw [Matrix.det_of_isLowerTriangular _ tri]
  simp [pascal]

private theorem determinant_of_generated {n p : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod p)}
    (ha : A ∈ generated n p) : A.det = 1 := by
  refine Submonoid.closure_induction (motive := fun B _ => B.det = 1) ?_ (by simp) ?_ ha
  · intro B hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact determinant_pascal n p
    · rw [Matrix.det_transpose, determinant_pascal]
  · intro B C _ _ hb hc
    rw [Matrix.det_mul, hb, hc, one_mul]

private def upper {R : Type*} [Ring R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, x; 0, 1]

private def lower {R : Type*} [Ring R] (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; x, 1]

private theorem pascal_two (p : ℕ) : pascal 2 p = lower (1 : ZMod p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pascal, lower, Nat.choose]

private theorem transpose_two (p : ℕ) : (pascal 2 p).transpose = upper (1 : ZMod p) := by
  rw [pascal_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, upper, Matrix.transpose_apply]

private theorem upper_add {R : Type*} [Ring R] (a b : R) :
    upper a * upper b = upper (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem lower_add {R : Type*} [Ring R] (a b : R) :
    lower a * lower b = lower (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two]

private theorem upper_power {R : Type*} [Ring R] (k : ℕ) : upper (1 : R) ^ k = upper (k : R) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper]
  | succ k ih => rw [pow_succ, ih, upper_add, Nat.cast_succ]

private theorem lower_power {R : Type*} [Ring R] (k : ℕ) : lower (1 : R) ^ k = lower (k : R) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower]
  | succ k ih => rw [pow_succ, ih, lower_add, Nat.cast_succ]

private theorem upper_mem (p : ℕ) [NeZero p] (x : ZMod p) : upper x ∈ generated 2 p := by
  have g : upper (1 : ZMod p) ∈ generated 2 p := transpose_two p ▸ includes_transpose 2 p
  have h := (generated 2 p).pow_mem g x.val
  simpa only [upper_power, ZMod.natCast_zmod_val] using h

private theorem lower_mem (p : ℕ) [NeZero p] (x : ZMod p) : lower x ∈ generated 2 p := by
  have g : lower (1 : ZMod p) ∈ generated 2 p := pascal_two p ▸ includes_pascal 2 p
  have h := (generated 2 p).pow_mem g x.val
  simpa only [lower_power, ZMod.natCast_zmod_val] using h

private def diagonalTwo {K : Type*} [Field K] (a : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a, 0; 0, a⁻¹]

private theorem diagonal_word {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    diagonalTwo a =
      (upper a * lower (-a⁻¹) * upper a) * (upper (-1) * lower 1 * upper (-1)) := by
  have h : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have h' : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalTwo, upper, lower, Matrix.mul_apply, Fin.sum_univ_two, h, h']

private theorem diag_mem {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    diagonalTwo a ∈ generated 2 p := by
  rw [diagonal_word ha]
  exact (generated 2 p).mul_mem
    ((generated 2 p).mul_mem ((generated 2 p).mul_mem (upper_mem p _) (lower_mem p _)) (upper_mem p _))
    ((generated 2 p).mul_mem ((generated 2 p).mul_mem (upper_mem p _) (lower_mem p _)) (upper_mem p _))

private theorem matrix_of_entries {R : Type*} (A : Matrix (Fin 2) (Fin 2) R) :
    A = !![A 0 0, A 0 1; A 1 0, A 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem factor_two {K : Type*} [Field K] {a b c d : K}
    (ha : a ≠ 0) (h : a*d - b*c = 1) :
    lower (c/a) * diagonalTwo a * upper (b/a) = !![a, b; c, d] := by
  have ac : c / a * a = c := div_mul_cancel₀ _ ha
  have ab : a * (b / a) = b := mul_comm (a := a) (b := b / a) ▸ div_mul_cancel₀ _ ha
  have last : c * (b / a) + a⁻¹ = d := by
    apply (mul_right_cancel₀ ha)
    calc
      (c * (b/a) + a⁻¹) * a = b*c + 1 := by
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ ha, inv_mul_cancel₀ ha, mul_comm c b]
      _ = d*a := by linear_combination -h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, lower, diagonalTwo, Matrix.mul_apply, Fin.sum_univ_two, ac, ab, last]

private theorem two_nonzero_pivot {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : A.det = 1) (ha : A 0 0 ≠ 0) : A ∈ generated 2 p := by
  rw [Matrix.det_fin_two] at h
  have word := factor_two ha h
  rw [← matrix_of_entries] at word
  rw [← word]
  exact (generated 2 p).mul_mem ((generated 2 p).mul_mem (lower_mem p _) (diag_mem ha)) (upper_mem p _)

private theorem two_pivot {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : A.det = 1) : A ∈ generated 2 p := by
  by_cases ha : A 0 0 = 0
  · have hc : A 1 0 ≠ 0 := by
      intro hc0
      simp [Matrix.det_fin_two, ha, hc0] at h
    let B := upper (1 : ZMod p) * A
    have hb : B.det = 1 := by
      rw [Matrix.det_mul, h]
      simp [upper, Matrix.det_fin_two]
    have hpivot : B 0 0 ≠ 0 := by
      change (upper (1 : ZMod p) * A) 0 0 ≠ 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simpa [upper, ha] using hc
    have hB := two_nonzero_pivot hb hpivot
    have back : upper (-1 : ZMod p) * B = A := by
      change upper (-1 : ZMod p) * (upper (1 : ZMod p) * A) = A
      rw [← mul_assoc, upper_add, neg_add_cancel]
      have hzero := upper_power (R := ZMod p) 0
      simp only [pow_zero, Nat.cast_zero] at hzero
      rw [← hzero, one_mul]
    exact back ▸ (generated 2 p).mul_mem (upper_mem p (-1)) hB
  · exact two_nonzero_pivot h ha


private def delta (n p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) := pascal n p - 1

private theorem delta_above (n p : ℕ) {i j : Fin n} (ij : i ≤ j) : delta n p i j = 0 := by
  rcases eq_or_lt_of_le ij with eq | lt
  · subst j
    simp [delta, pascal]
  · simp [delta, pascal, lt.ne,
      Nat.choose_eq_zero_of_lt (show i.val < j.val from lt)]

private theorem delta_below {n p : ℕ} (np : n < p) (i : Fin n) (h : i.val+1 < n) :
    delta n p ⟨i.val+1, h⟩ i ≠ 0 := by
  have ne : (⟨i.val+1, h⟩ : Fin n) ≠ i := by
    intro e
    have error := congrArg Fin.val e
    change i.val+1 = i.val at error
    omega
  have hp : ¬p ∣ i.val+1 := Nat.not_dvd_of_pos_of_lt (by omega) (h.trans np)
  have cast : ((i.val+1 : ℕ) : ZMod p) ≠ 0 :=
    fun zero => hp ((ZMod.natCast_eq_zero_iff (i.val+1) p).mp zero)
  simpa [delta, pascal, Matrix.one_apply, ne, Nat.choose_succ_self_right] using cast

private def FirstAt {n : ℕ} {K : Type*} [Zero K] (v : Fin n → K) (i : Fin n) : Prop :=
  (∀ j < i, v j = 0) ∧ v i ≠ 0

private def LastAt {n : ℕ} {K : Type*} [Zero K] (v : Fin n → K) (i : Fin n) : Prop :=
  (∀ j > i, v j = 0) ∧ v i ≠ 0

private theorem forward {n p : ℕ} [Fact p.Prime] (np : n < p)
    {i : Fin n} (hi : i.val+1 < n) {v : Fin n → ZMod p} (hv : FirstAt v i) :
    FirstAt ((delta n p).mulVec v) ⟨i.val+1, hi⟩ := by
  constructor
  · intro j hj
    change ∑ k : Fin n, delta n p j k * v k = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases low : k < i
    · rw [hv.1 k low, mul_zero]
    · rw [delta_above n p (show j ≤ k by
          change j.val ≤ k.val
          change j.val < i.val+1 at hj
          rw [not_lt] at low
          change i.val ≤ k.val at low
          omega), zero_mul]
  · change (∑ k : Fin n, delta n p ⟨i.val+1, hi⟩ k * v k) ≠ 0
    rw [Finset.sum_eq_single i]
    · exact mul_ne_zero (delta_below np i hi) hv.2
    · intro k _ hk
      by_cases low : k < i
      · rw [hv.1 k low, mul_zero]
      · rw [delta_above n p (show (⟨i.val+1, hi⟩ : Fin n) ≤ k from by
            change i.val+1 ≤ k.val
            have gt : i < k := lt_of_le_of_ne (le_of_not_gt low) (Ne.symm hk)
            exact gt), zero_mul]
    · simp

private theorem backward {n p : ℕ} [Fact p.Prime] (np : n < p)
    {i : Fin n} (hi : 0 < i.val) {v : Fin n → ZMod p} (hv : LastAt v i) :
    LastAt ((delta n p).transpose.mulVec v) ⟨i.val-1, by omega⟩ := by
  let prev : Fin n := ⟨i.val-1, by omega⟩
  change LastAt ((delta n p).transpose.mulVec v) prev
  constructor
  · intro j hj
    change ∑ k : Fin n, delta n p k j * v k = 0
    apply Finset.sum_eq_zero
    intro k _
    by_cases high : i < k
    · rw [hv.1 k high, mul_zero]
    · rw [delta_above n p (show k ≤ j by
          change k.val ≤ j.val
          change i.val-1 < j.val at hj
          rw [not_lt] at high
          change k.val ≤ i.val at high
          omega), zero_mul]
  · change (∑ k : Fin n, delta n p k prev * v k) ≠ 0
    rw [Finset.sum_eq_single i]
    · have valid : prev.val+1 < n := by dsimp [prev]; omega
      have eq : (⟨prev.val+1, valid⟩ : Fin n) = i := by ext; dsimp [prev]; omega
      have ne := delta_below np prev valid
      rw [eq] at ne
      exact mul_ne_zero ne hv.2
    · intro k _ hk
      by_cases high : i < k
      · rw [hv.1 k high, mul_zero]
      · rw [delta_above n p (show k ≤ prev from by
            change k.val ≤ i.val-1
            have lt : k < i := lt_of_le_of_ne (le_of_not_gt high) hk
            change k.val < i.val at lt
            omega), zero_mul]
    · simp

private def IrreducibleAction (n p : ℕ) : Prop :=
  ∀ W : Submodule (ZMod p) (Fin n → ZMod p),
    (∀ v ∈ W, (pascal n p).mulVec v ∈ W) →
    (∀ v ∈ W, (pascal n p).transpose.mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤

theorem pascal_irreducible {n p : ℕ} [Fact p.Prime] (np : n < p) :
    IrreducibleAction n p := by
  classical
  intro W stableP stableT
  by_cases bot : W = ⊥
  · exact Or.inl bot
  right
  obtain ⟨v, vmem, vne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  have existsCoordinate : ∃ k : ℕ, ∃ hk : k < n, v ⟨k, hk⟩ ≠ 0 := by
    by_contra! h
    apply vne
    ext i
    exact h i.val i.isLt
  let k := Nat.find existsCoordinate
  obtain ⟨hk, startNe⟩ := Nat.find_spec existsCoordinate
  let first : Fin n := ⟨k, hk⟩
  have starts : FirstAt v first := by
    refine ⟨?_, startNe⟩
    intro j low
    by_contra nonzero
    exact (not_le_of_gt (show j.val < k from low)) (Nat.find_min' existsCoordinate ⟨j.isLt, nonzero⟩)
  have advance (x : Fin n → ZMod p) (hx : x ∈ W) : (delta n p).mulVec x ∈ W := by
    rw [delta, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact W.sub_mem (stableP x hx) hx
  have retreat (x : Fin n → ZMod p) (hx : x ∈ W) :
      (delta n p).transpose.mulVec x ∈ W := by
    rw [delta, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact W.sub_mem (stableT x hx) hx
  have goToEnd (d : ℕ) : ∀ hd : k+d < n, ∃ x ∈ W, FirstAt x ⟨k+d, hd⟩ := by
    induction d with
    | zero =>
      intro hd
      exact ⟨v, vmem, by simpa [first] using starts⟩
    | succ d ih =>
      intro hd
      obtain ⟨x, hx, xpos⟩ := ih (by omega)
      exact ⟨(delta n p).mulVec x, advance x hx, forward np hd xpos⟩
  have hkAtEnd : k+(n-1-k) < n := by omega
  obtain ⟨tail, tailMem, tailFirst⟩ := goToEnd (n-1-k) hkAtEnd
  have tailAtEnd : LastAt tail ⟨n-1, by omega⟩ := by
    refine ⟨?_, ?_⟩
    · intro j jgt
      change n-1 < j.val at jgt
      omega
    · simpa only [show k+(n-1-k)=n-1 by omega] using tailFirst.2
  have goToStart (d : ℕ) : ∀ hd : d < n, ∃ x ∈ W, LastAt x ⟨n-1-d, by omega⟩ := by
    induction d with
    | zero =>
      intro hd
      exact ⟨tail, tailMem, by simpa using tailAtEnd⟩
    | succ d ih =>
      intro hd
      obtain ⟨x, hx, xpos⟩ := ih (by omega)
      have hh : 0 < (⟨n-1-d, by omega⟩ : Fin n).val := by change 0 < n-1-d; omega
      have back := backward np hh xpos
      exact ⟨(delta n p).transpose.mulVec x, retreat x hx,
        by simpa only [show n-1-d-1 = n-1-(d+1) by omega] using back⟩
  have atIndex (i : Fin n) : ∃ x ∈ W, LastAt x i := by
    obtain ⟨x, hx, pos⟩ := goToStart (n-1-i.val) (by omega)
    have e : (⟨n-1-(n-1-i.val), by omega⟩ : Fin n) = i := by ext; simp; omega
    exact ⟨x, hx, e ▸ pos⟩
  have allSpanned (b : ℕ) (x : Fin n → ZMod p)
      (below : ∀ j : Fin n, b ≤ j.val → x j = 0) : x ∈ W := by
    induction b generalizing x with
    | zero =>
      have xv : x = 0 := funext (fun j => below j (Nat.zero_le _))
      exact xv ▸ W.zero_mem
    | succ b ih =>
      by_cases bn : b < n
      · let idx : Fin n := ⟨b, bn⟩
        obtain ⟨y, ymem, ylast⟩ := atIndex idx
        let a := x idx * (y idx)⁻¹
        have rest : x - a • y ∈ W := ih _ (by
          intro j hj
          by_cases eq : j = idx
          · subst j
            simp [a, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ ylast.2]
          · have gt : idx < j := lt_of_le_of_ne (show idx ≤ j from hj) (Ne.symm eq)
            have h0 := below j (by change b < j.val at gt; omega)
            have h1 := ylast.1 j gt
            simp [Pi.smul_apply, h0, h1])
        simpa using W.add_mem rest (W.smul_mem a ymem)
      · exact ih x (by intro j hj; have := j.isLt; omega)
  exact top_unique (fun x _ => allSpanned n x (by intro j h; have := j.isLt; omega))

end PascalGenerators

namespace OMA.R_mo_515472_R1

open PascalGenerators

/-! Determinant one is automatic for products of the two generators.
In dimension two every determinant-one matrix has an explicit transvection
factorization. In general the nonzero first subdiagonal and its transpose give
irreducibility, by moving a leading coordinate to the end and back.
The remaining generation steps use the two prime ranges in the proof by
Andrei Smolensky in the MathOverflow discussion. -/

def H1 : Prop :=
  ∀ n p : ℕ, 3 ≤ n → n < p → p ≤ n+2 → p.Prime → IrreducibleAction n p →
    ∀ A : Matrix (Fin n) (Fin n) (ZMod p), A.det = 1 → A ∈ generated n p

def H2 : Prop :=
  ∀ n p : ℕ, 3 ≤ n → n+3 ≤ p → p.Prime → IrreducibleAction n p →
    ∀ A : Matrix (Fin n) (Fin n) (ZMod p), A.det = 1 → A ∈ generated n p

theorem main : H1 → H2 → type_of% @OMA.S_mo_515472.main := by
  intro h1 h2 n p hn hp pp A
  let _ : Fact p.Prime := ⟨pp⟩
  change A.det = 1 ↔ A ∈ generated n p
  refine ⟨fun h => ?_, determinant_of_generated⟩
  by_cases n2 : n = 2
  · subst n
    exact two_pivot h
  · have hn3 : 3 ≤ n := by omega
    have irr := pascal_irreducible hp
    by_cases small : p ≤ n+2
    · exact h1 n p hn3 hp small pp irr A h
    · exact h2 n p hn3 (by omega) pp irr A h

end OMA.R_mo_515472_R1
