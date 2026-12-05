import OMAStatements.S_oeis_a228548

/-!
For D = det A, bordering a Hankel matrix by v and the next moment t gives
t D − N, where N = vᵀ adj(A) v. The parity of N is a diagonal cofactor sum.
This resolves the parity mismatch cases without using any cancellation
hypothesis. The two open statements concern only the remaining cofactors
at squareful and squarefree indices. A CRT zero-block argument and the first failure of a fitted recurrence prove
that every prime is avoided by arbitrarily late determinants. In particular the
unsigned squarefree support locates a later odd determinant after each finite gap.
A common triangular certificate
establishes every leading minor up through order 32 over the field of 1009 elements.
-/

namespace OMA.R_oeis_a228548_R1

open scoped ArithmeticFunction.Moebius
open Matrix Finset

/-- At a nonsquarefree index the possible collision is the zero numerator. -/
def H1 : Prop := ∀ n ≥ 32, ∀ b > n + 1,
  let S (k : ℕ) := Matrix.of fun i j : Fin k =>
    if Squarefree (i.val + j.val + 1) then (1 : ZMod 2) else 0
  let A := Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)
  let v (i : Fin n) := μ (n + i.val + 1)
  let N : ℤ := ∑ i, (∑ j, v j * A.adjugate j i) * v i
  let d : ZMod 2 := ∑ i, (v i : ZMod 2) * (A.adjugate i i : ZMod 2)
  (S b).det ≠ 0 → (∀ j, n < j → j < b → (S j).det = 0) →
  A.det ≠ 0 → ¬Squarefree (2*n+1) → d = 0 → N ≠ 0

/-- At a squarefree index it suffices to exclude both unit predictions in the parity-matched case. -/
def H2 : Prop := ∀ n ≥ 32, ∀ b > n + 1,
  let S (k : ℕ) := Matrix.of fun i j : Fin k =>
    if Squarefree (i.val + j.val + 1) then (1 : ZMod 2) else 0
  let A := Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)
  let v (i : Fin n) := μ (n + i.val + 1)
  let N : ℤ := ∑ i, (∑ j, v j * A.adjugate j i) * v i
  let d : ZMod 2 := ∑ i, (v i : ZMod 2) * (A.adjugate i i : ZMod 2)
  (S b).det ≠ 0 → (∀ j, n < j → j < b → (S j).det = 0) →
  A.det ≠ 0 → Squarefree (2*n+1) → d = (A.det : ZMod 2) → N^2 ≠ A.det^2




/-- Arbitrarily late strings of a prescribed number of zero Möbius coefficients. -/
theorem moebius_zero_block (T r : ℕ) : ∃ b ≥ T, ∀ j < r,
    ArithmeticFunction.moebius (b + j + 1) = 0 := by
  classical
  let p (i : ℕ) := Nat.nth Nat.Prime i
  let s (i : ℕ) := p i ^ 2
  let v (i : ℕ) := s i - (i + 1)
  have hp (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i
  have hbig (i : ℕ) : i + 1 ≤ s i := by
    calc i + 1 ≤ i + 2 := by omega
         _ ≤ p i := Nat.add_two_le_nth_prime i
         _ ≤ s i := by simpa [s, pow_two] using Nat.le_mul_self (p i)
  let V := Finset.range (T + r)
  have hs (i : ℕ) (_ : i ∈ V) : s i ≠ 0 := pow_ne_zero _ (hp i).ne_zero
  have pp : Set.Pairwise (V : Set ℕ) (fun i j => (s i).Coprime (s j)) := by
    intro i hi j hj hij
    apply Nat.coprime_pow_primes 2 2 (hp i) (hp j)
    exact fun h => hij ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset v s V hs pp
  refine ⟨x + T, by omega, ?_⟩
  intro j hj
  let i := T + j
  have hi : i ∈ V := Finset.mem_range.mpr (by dsimp [i]; omega)
  have h := (hx i hi).add_right (i + 1)
  have hv : v i + (i+1) = s i := Nat.sub_add_cancel (hbig i)
  rw [hv] at h
  have hd : s i ∣ x + (i+1) := Nat.modEq_zero_iff_dvd.mp
    (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hf
  apply Nat.squarefree_iff_prime_squarefree.mp hf (p i) (hp i)
  simpa only [s, pow_two, i, Nat.add_assoc] using hd

/-- The Möbius coefficients admit no eventual monic linear recurrence over any nontrivial ring. -/
theorem moebius_no_eventual_recurrence {K : Type*} [Ring K] [Nontrivial K]
    (T r : ℕ) (c : Fin r → K) :
    ¬ ∀ n ≥ T, (ArithmeticFunction.moebius (n + r + 1) : K) =
      ∑ j : Fin r, c j * (ArithmeticFunction.moebius (n + j + 1) : K) := by
  intro hr
  obtain ⟨b, hb, hz⟩ := moebius_zero_block T r
  have hall (j : ℕ) : (ArithmeticFunction.moebius (b+j+1) : K) = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j < r
      · simp [hz j hj]
      have hb' : T ≤ b+(j-r) := by omega
      have he : b+j+1 = b+(j-r)+r+1 := by omega
      rw [he, hr _ hb']
      apply Finset.sum_eq_zero
      intro k hk
      have hlt := k.isLt
      have ht := ih (j-r+k) (by omega)
      rw [← Nat.add_assoc] at ht
      rw [ht, mul_zero]
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b+1)
  have ht := hall (p-1-b)
  rw [show b+(p-1-b)+1 = p by omega, ArithmeticFunction.moebius_apply_prime hp] at ht
  simp at ht

lemma moebius_mod_two_eq_indicator (n : ℕ) : (ArithmeticFunction.moebius n : ZMod 2) =
    if Squarefree n then 1 else 0 := by
  by_cases h : Squarefree n
  · simp [h, ArithmeticFunction.moebius_apply_of_squarefree h, show (-1 : ZMod 2) = 1 by decide]
  · simp [h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

theorem squarefree_indicator_no_eventual_recurrence (T r : ℕ) (c : Fin r → ZMod 2) :
    ¬ ∀ n ≥ T, (if Squarefree (n+r+1) then (1 : ZMod 2) else 0) =
      ∑ j : Fin r, c j * (if Squarefree (n+j+1) then (1 : ZMod 2) else 0) := by
  simpa only [moebius_mod_two_eq_indicator] using moebius_no_eventual_recurrence T r c



/-- A first nonzero discrepancy after fitting the first `r` rows gives the next nonsingular
leading Hankel block. -/
theorem hankel_larger_nonsingular {K : Type*} [Field K] (f : ℕ → K) (r : ℕ)
    (hr : (Matrix.of fun i j : Fin r => f (i.val+j.val)).det ≠ 0)
    (hnrec : ∀ c : Fin r → K, ∃ i : ℕ, f (i+r) ≠ ∑ j : Fin r, f (i+j.val) * c j) :
    ∃ m > r, (Matrix.of fun i j : Fin m => f (i.val+j.val)).det ≠ 0 := by
  classical
  let A := Matrix.of fun i j : Fin r => f (i.val+j.val)
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.mpr hr)
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hA (fun i : Fin r => f (i.val+r))
  let D (i : ℕ) := f (i+r) - ∑ j : Fin r, f (i+j.val) * c j
  have hD : ∃ i, D i ≠ 0 := by
    obtain ⟨i,hi⟩ := hnrec c
    exact ⟨i, sub_ne_zero.mpr hi⟩
  let t := Nat.find hD
  have ht : D t ≠ 0 := Nat.find_spec hD
  have hfirst (i : ℕ) (hi : i < t) : D i = 0 := by
    by_contra h
    exact (not_lt_of_ge (Nat.find_min' hD h)) hi
  have hrt : r ≤ t := by
    by_contra! h
    have hc' := congrFun hc (⟨t,h⟩ : Fin r)
    apply ht
    exact sub_eq_zero.mpr hc'.symm
  refine ⟨t+1, by omega, ?_⟩
  let H := Matrix.of fun i j : Fin (t+1) => f (i.val+j.val)
  apply ((Matrix.isUnit_iff_isUnit_det H).mp ?_).ne_zero
  apply Matrix.mulVec_injective_iff_isUnit.mp
  suffices ker : ∀ x : Fin (t+1) → K, H.mulVec x = 0 → x = 0 by
    intro u v huv
    exact sub_eq_zero.mp (ker _ (by rw [Matrix.mulVec_sub, huv, sub_self]))
  intro x hx
  let X (j : ℕ) := if h : j < t+1 then x ⟨j,h⟩ else 0
  have hX (j : Fin (t+1)) : X j.val = x j := by exact dif_pos j.isLt
  have hrow (i : ℕ) (hi : i < t+1) : ∑ j ∈ Finset.range (t+1), f (i+j) * X j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [H, Matrix.mulVec, dotProduct, Matrix.of_apply, hX, Pi.zero_apply] using congrFun hx (⟨i,hi⟩ : Fin (t+1))
  by_contra hne
  let S := (Finset.range (t+1)).filter (fun j => X j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by simpa [funext_iff] using hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, (hX j) ▸ hj⟩⟩
  let k := S.max' hS
  have hkS : k ∈ S := S.max'_mem hS
  obtain ⟨hkt, hkx⟩ : k < t+1 ∧ X k ≠ 0 := by simpa [S] using hkS
  have hzero (j : ℕ) (hj : j < t+1) (hkj : k < j) : X j = 0 := by
    by_contra hz
    exact (not_lt_of_ge (S.le_max' j (by simp [S, hj, hz]))) hkj
  by_cases hkr : k < r
  · have hker : A.mulVec (fun j : Fin r => X j.val) = 0 := by
      ext i
      change (∑ j : Fin r, f (i.val+j.val)*X j.val) = 0
      rw [Fin.sum_univ_eq_sum_range (fun j => f (i.val+j)*X j)]
      calc ∑ j ∈ Finset.range r, f (i.val+j)*X j = ∑ j ∈ Finset.range (t+1), f (i.val+j)*X j := by
              apply Finset.sum_subset (Finset.range_mono (by omega))
              intro j hj hR
              simp only [Finset.mem_range] at hj hR
              rw [hzero j hj (by omega), mul_zero]
           _ = 0 := hrow _ (by omega)
    have hz : (fun j : Fin r => X j.val) = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hA
      (hker.trans (Matrix.mulVec_zero A).symm)
    exact hkx (congrFun hz (⟨k,hkr⟩ : Fin r))
  · let u := t-k
    have huk : u+k=t := by dsimp [u]; omega
    have hud : u+r<t+1 := by omega
    have hsum : ∑ l ∈ Finset.range (t+1), D (u+l)*X l = 0 := by
      have rowSub (l : ℕ) : D (u+l)*X l = f (u+r+l)*X l -
          ∑ j : Fin r, (f (u+j.val+l)*X l)*c j := by
        dsimp only [D]
        rw [sub_mul, Finset.sum_mul, show u+l+r=u+r+l by omega]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [show u+l+j.val=u+j.val+l by omega, mul_right_comm]
      simp_rw [rowSub]
      rw [Finset.sum_sub_distrib, hrow _ hud, Finset.sum_comm]
      have each (j : Fin r) : ∑ l ∈ Finset.range (t+1), (f (u+j.val+l)*X l)*c j = 0 := by
        rw [← Finset.sum_mul, hrow _ (by have := j.isLt; omega), zero_mul]
      simp [each]
    have hone : ∑ l ∈ Finset.range (t+1), D (u+l)*X l = D (u+k)*X k := by
      apply Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hkt)
      intro j hj hjk
      rcases lt_or_gt_of_ne hjk with h | h
      · rw [hfirst (u+j) (by omega), zero_mul]
      · rw [hzero _ (Finset.mem_range.mp hj) h, mul_zero]
    exact (mul_ne_zero ht hkx) (by simpa [hone, huk] using hsum)


/-- A sequence with no monic recurrence has nonsingular leading Hankel blocks of arbitrarily large order. -/
theorem unbounded_nonsingular_hankel {K : Type*} [Field K] (f : ℕ → K)
    (hnrec : ∀ r (c : Fin r → K), ∃ i : ℕ, f (i+r) ≠ ∑ j : Fin r, f (i+j.val) * c j)
    (T : ℕ) : ∃ m ≥ T, (Matrix.of fun i j : Fin m => f (i.val+j.val)).det ≠ 0 := by
  induction T with
  | zero => exact ⟨0, by omega, by simp⟩
  | succ T ih =>
    obtain ⟨r, hr, hd⟩ := ih
    obtain ⟨m,hm,hM⟩ := hankel_larger_nonsingular f r hd (hnrec r)
    exact ⟨m,by omega,hM⟩

/-- In particular, arbitrarily large leading Möbius Hankel determinants are nonzero in any field. -/
theorem unbounded_nonsingular_moebius (K : Type*) [Field K] (T : ℕ) :
    ∃ m ≥ T, (Matrix.of fun i j : Fin m => (ArithmeticFunction.moebius (i.val+j.val+1) : K)).det ≠ 0 := by
  apply unbounded_nonsingular_hankel (fun n => (ArithmeticFunction.moebius (n+1) : K)) _ T
  intro r c
  by_contra! h
  apply moebius_no_eventual_recurrence 0 r c
  intro n hn
  simpa only [mul_comm (c _)] using h n


theorem moebius_hankel_avoids_prime (p : ℕ) (hp : p.Prime) (B : ℕ) :
    ∃ n > B, ¬(p : ℤ) ∣
      (Matrix.of fun i j : Fin n => ArithmeticFunction.moebius (i.val+j.val+1)).det := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hB, h⟩ := unbounded_nonsingular_moebius (ZMod p) (B+1)
  refine ⟨n,hB,?_⟩
  let A := Matrix.of fun i j : Fin n => ArithmeticFunction.moebius (i.val+j.val+1)
  have hm : (A.det : ZMod p) ≠ 0 := by
    change (Int.castRingHom (ZMod p)) A.det ≠ 0
    rw [(Int.castRingHom (ZMod p)).map_det]
    exact h
  exact fun hd => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd A.det p).mpr hd)

theorem unbounded_odd_moebius_hankel (B : ℕ) :
    ∃ n > B, Odd (Matrix.of fun i j : Fin n => ArithmeticFunction.moebius (i.val+j.val+1)).det := by
  obtain ⟨n, hB, hn⟩ := moebius_hankel_avoids_prime 2 Nat.prime_two B
  exact ⟨n, hB, Int.not_even_iff_odd.mp (fun he => hn (even_iff_two_dvd.mp he))⟩


/-- Find the next nonsingular binary block after a singular binary block.
Its matrix needs only the support of the Möbius function. -/
theorem next_squarefree_anchor (k : ℕ) :
    let S (m : ℕ) := Matrix.of fun i j : Fin m =>
      if Squarefree (i.val+j.val+1) then (1 : ZMod 2) else 0
    (S k).det = 0 → ∃ b > k, (S b).det ≠ 0 ∧ ∀ j, k ≤ j → j < b → (S j).det = 0 := by
  classical
  let S (m : ℕ) := Matrix.of fun i j : Fin m =>
    if Squarefree (i.val+j.val+1) then (1 : ZMod 2) else 0
  change (S k).det = 0 → ∃ b > k, (S b).det ≠ 0 ∧ ∀ j, k ≤ j → j < b → (S j).det = 0
  intro hk
  have hex : ∃ m, k ≤ m ∧ (S m).det ≠ 0 := by
    simpa only [S, moebius_mod_two_eq_indicator] using unbounded_nonsingular_moebius (ZMod 2) k
  obtain ⟨hkb, hb⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, lt_of_le_of_ne hkb (fun e => hb (e ▸ hk)), hb, ?_⟩
  intro j hkj hjb
  by_contra hj
  exact (Nat.find_min hex hjb) ⟨hkj, hj⟩

theorem hankel_border_det (f : ℕ → ℚ) (n : ℕ)
    (h : (Matrix.of fun i j : Fin n => f (i.val+j.val+1)).det ≠ 0) :
    let A := Matrix.of fun i j : Fin n => f (i.val+j.val+1)
    (Matrix.of fun i j : Fin (n+1) => f (i.val+j.val+1)).det =
      A.det * (f (2*n+1) -
        ∑ i : Fin n, (∑ j : Fin n, f (n+j.val+1) * A⁻¹ j i) * f (i.val+n+1)) := by
  let A := Matrix.of fun i j : Fin n => f (i.val+j.val+1)
  let B := Matrix.of fun (i : Fin n) (_ : Fin 1) => f (i.val+n+1)
  let C := Matrix.of fun (_ : Fin 1) (j : Fin n) => f (n+j.val+1)
  let D := Matrix.of fun (_ _ : Fin 1) => f (2*n+1)
  let E := Matrix.of fun i j : Fin (n+1) => f (i.val+j.val+1)
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr h)
  have he : E.submatrix e e = Matrix.fromBlocks A B C D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => fin_cases j; simp [E, e, B]
    | inr i =>
      fin_cases i
      cases j with
      | inl j => simp [E, e, C]
      | inr j => fin_cases j; simp [E, e, D, two_mul]
  change E.det = _
  rw [← Matrix.det_submatrix_equiv_self e E, he, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv, Matrix.det_unique (D - C * A⁻¹ * B)]
  rfl

theorem det_int_cast_rat (f : ℕ → ℤ) (n : ℕ) :
    (Matrix.of fun i j : Fin n => ((f (i.val+j.val+1) : ℤ) : ℚ)).det =
    ((Matrix.of fun i j : Fin n => f (i.val+j.val+1)).det : ℤ) := by
  exact ((Int.castRingHom ℚ).map_det _).symm


theorem symmetric_sum_char_two {ι : Type*} [DecidableEq ι]
    (g : ι → ι → ZMod 2) (hg : ∀ i j, g i j = g j i) (s : Finset ι) :
    ∑ i ∈ s, ∑ j ∈ s, g i j = ∑ i ∈ s, g i i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [Finset.sum_add_distrib, ih]
    have hc : (∑ i ∈ s, g i a) = ∑ i ∈ s, g a i :=
      Finset.sum_congr rfl (fun i _ => hg i a)
    rw [hc]
    linear_combination CharTwo.add_self_eq_zero (∑ i ∈ s, g a i)

theorem integer_hankel_border (f : ℕ → ℤ) (n : ℕ)
    (h : (Matrix.of fun i j : Fin n => f (i.val+j.val+1)).det ≠ 0) :
    let A := Matrix.of fun i j : Fin n => f (i.val+j.val+1)
    let v (i : Fin n) := f (n+i.val+1)
    (Matrix.of fun i j : Fin (n+1) => f (i.val+j.val+1)).det =
      f (2*n+1)*A.det - ∑ i, (∑ j, v j * A.adjugate j i)*v i := by
  let A := Matrix.of fun i j : Fin n => f (i.val+j.val+1)
  let v (i : Fin n) := f (n+i.val+1)
  let Aq := Matrix.of fun i j : Fin n => (f (i.val+j.val+1) : ℚ)
  let N : ℤ := ∑ i, (∑ j, v j * A.adjugate j i)*v i
  have hdet : Aq.det = (A.det : ℚ) := det_int_cast_rat f n
  have hq : Aq.det ≠ 0 := by rw [hdet]; exact_mod_cast h
  have hinv (i j : Fin n) : Aq⁻¹ i j = Aq.det⁻¹ * (A.adjugate i j : ℚ) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    change _ * (((Int.castRingHom ℚ).mapMatrix A).adjugate i j) = _
    rw [← (Int.castRingHom ℚ).map_adjugate A]
    rfl
  have hp : (∑ i, (∑ j, (v j : ℚ) * Aq⁻¹ j i) * v i) = Aq.det⁻¹ * (N : ℚ) := by
    dsimp only [N]
    push_cast
    simp_rw [Finset.sum_mul, Finset.mul_sum, hinv]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply (Int.cast_injective (α := ℚ))
  change ((Matrix.of fun i j : Fin (n+1) => f (i.val+j.val+1)).det : ℚ) = ((f (2*n+1)*A.det-N : ℤ) : ℚ)
  rw [← det_int_cast_rat f (n+1), hankel_border_det (fun x => (f x : ℚ)) n hq]
  simp only [Int.cast_sub, Int.cast_mul, Nat.add_comm _ n]
  change Aq.det * ((f (2*n+1) : ℚ) - (∑ i, (∑ j, (v j : ℚ) * Aq⁻¹ j i) * v i)) = _
  rw [hp, ← hdet]
  field_simp

theorem hankel_numerator_mod_two (f : ℕ → ℤ) (n : ℕ) :
    let A := Matrix.of fun i j : Fin n => f (i.val+j.val+1)
    let v (i : Fin n) := f (n+i.val+1)
    ((∑ i, (∑ j, v j * A.adjugate j i)*v i : ℤ) : ZMod 2) =
      ∑ i, (v i : ZMod 2) * (A.adjugate i i : ZMod 2) := by
  let A := Matrix.of fun i j : Fin n => f (i.val+j.val+1)
  let v (i : Fin n) := f (n+i.val+1)
  have hs : A.IsSymm := by ext i j; simp [A, Nat.add_comm i.val j.val]
  have hs' : A.adjugate.IsSymm := by
    change A.adjugate.transpose = A.adjugate
    rw [Matrix.adjugate_transpose, hs]
  let g (i j : Fin n) : ZMod 2 := v j * (A.adjugate j i : ZMod 2) * v i
  have hg (i j : Fin n) : g i j = g j i := by
    simp only [g, hs'.apply j i]
    ring
  have hsq (x : ZMod 2) : x*x=x := by fin_cases x <;> rfl
  have hd (i : Fin n) : g i i = (v i : ZMod 2) * (A.adjugate i i : ZMod 2) := by
    dsimp [g]
    calc
      _ = ((v i : ZMod 2) * v i) * A.adjugate i i := by ring
      _ = _ := by rw [hsq]
  calc
    _ = ∑ i, ∑ j, g i j := by push_cast; simp only [Finset.sum_mul]; rfl
    _ = ∑ i, g i i := symmetric_sum_char_two g hg Finset.univ
    _ = _ := Finset.sum_congr rfl (fun i _ => hd i)

lemma hankel_prefix_of_triangular_moments (f : ℕ → ℤ) (p B : ℕ) (hp : p.Prime)
    (c : ℕ → ℕ → ZMod p) (hdeg : ∀ i j, i < j → c i j = 0)
    (horth : ∀ i < B, ∀ k < i, (∑ j ∈ Finset.range (i+1), c i j * (f (j+k+1) : ZMod p)) = 0)
    (hpiv : ∀ i < B, (∑ j ∈ Finset.range (i+1), c i j * (f (j+i+1) : ZMod p)) ≠ 0) :
    ∀ n ≤ B, (Matrix.of fun i j : Fin n => f (i.val+j.val+1)).det ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro n hn
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => f (i.val+j.val+1)
  let H := A.map fun z => (z : ZMod p)
  let C : Matrix (Fin n) (Fin n) (ZMod p) := Matrix.of fun i j => c i.val j.val
  have hentry (i k : Fin n) : (C * H) i k =
      ∑ j ∈ Finset.range (i.val+1), c i.val j * (f (j+k.val+1) : ZMod p) := by
    change (∑ j : Fin n, c i.val j.val * (f (j.val+k.val+1) : ZMod p)) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => c i.val j * (f (j+k.val+1) : ZMod p)) n]
    symm
    apply Finset.sum_subset (Finset.range_mono i.isLt)
    intro j _ hj
    rw [hdeg i.val j (by simpa using hj), zero_mul]
  have hupper : (C * H).IsUpperTriangular := by
    intro i k hki
    exact (hentry i k).trans (horth i.val (i.isLt.trans_le hn) k.val hki)
  have hdet : (C * H).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [hentry]
    exact hpiv i.val (i.isLt.trans_le hn)
  intro hzero
  apply hdet
  have hm : H.det = 0 := by
    change (A.map fun z => (z : ZMod p)).det = 0
    rw [← Int.cast_det, show A.det = 0 from hzero, Int.cast_zero]
  rw [Matrix.det_mul, hm, mul_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem finite_prefix (n : ℕ) (hn : n ≤ 32) :
    (Matrix.of fun i j : Fin n => μ (i.val+j.val+1)).det ≠ 0 := by
  let polyRows : Array (Array (ZMod 1009)) :=
    #[
      #[1],
      #[1, 1],
      #[505, 504, 1],
      #[0, 1008, 1, 1],
      #[673, 335, 337, 2, 1],
      #[288, 864, 577, 722, 866, 1],
      #[606, 808, 604, 806, 605, 403, 1],
      #[252, 335, 421, 506, 843, 759, 421, 1],
      #[531, 479, 105, 849, 105, 265, 107, 902, 1],
      #[504, 1008, 505, 505, 506, 2, 506, 506, 505, 1],
      #[660, 931, 38, 505, 39, 544, 195, 816, 583, 0, 1],
      #[152, 0, 553, 353, 757, 606, 254, 658, 860, 505, 708, 1],
      #[609, 1006, 191, 639, 623, 489, 323, 310, 806, 236, 199, 469, 1],
      #[542, 98, 389, 125, 34, 926, 622, 428, 733, 771, 794, 627, 303, 1],
      #[291, 463, 521, 414, 811, 118, 863, 432, 146, 396, 441, 760, 605, 880, 1],
      #[749, 314, 873, 350, 445, 549, 84, 116, 905, 714, 317, 19, 539, 807, 762, 1],
      #[858, 230, 608, 595, 221, 425, 154, 854, 156, 373, 85, 171, 328, 961, 19, 23, 1],
      #[707, 392, 854, 158, 849, 60, 676, 229, 412, 179, 236, 65, 918, 633, 329, 241, 1, 1],
      #[842, 911, 551, 906, 721, 22, 532, 702, 884, 604, 316, 987, 873, 380, 97, 753, 58, 860, 1],
      #[890, 293, 832, 460, 795, 993, 755, 902, 912, 374, 93, 391, 426, 651, 146, 733, 195, 669, 674, 1],
      #[12, 779, 108, 745, 903, 375, 348, 703, 165, 121, 121, 162, 956, 917, 773, 812, 627, 714, 375, 778, 1],
      #[321, 897, 872, 127, 328, 588, 437, 833, 836, 385, 651, 486, 721, 143, 205, 925, 259, 633, 22, 800, 526, 1],
      #[175, 716, 114, 596, 435, 62, 188, 576, 550, 949, 868, 977, 952, 594, 45, 852, 660, 689, 88, 660, 1002, 186, 1],
      #[127, 920, 943, 528, 120, 322, 553, 372, 480, 618, 595, 21, 873, 278, 325, 166, 522, 894, 796, 287, 775, 226, 376, 1],
      #[74, 289, 495, 429, 246, 792, 605, 285, 874, 216, 681, 206, 264, 931, 777, 337, 525, 455, 482, 675, 421, 614, 238, 743, 1],
      #[222, 866, 712, 37, 57, 412, 676, 546, 69, 881, 703, 590, 115, 921, 670, 462, 777, 333, 786, 390, 521, 359, 304, 258, 71, 1],
      #[77, 927, 857, 336, 685, 866, 735, 453, 635, 928, 147, 402, 185, 1003, 760, 38, 924, 159, 495, 452, 111, 535, 887, 865, 188, 553, 1],
      #[255, 119, 547, 170, 268, 398, 323, 771, 495, 169, 151, 123, 568, 950, 405, 811, 371, 332, 264, 46, 798, 443, 727, 859, 705, 929, 519, 1],
      #[887, 566, 725, 343, 611, 653, 948, 628, 694, 248, 12, 544, 617, 908, 801, 413, 839, 33, 35, 249, 216, 562, 328, 224, 553, 407, 274, 607, 1],
      #[139, 395, 782, 684, 642, 249, 435, 604, 189, 540, 782, 789, 216, 419, 819, 439, 859, 130, 193, 298, 992, 143, 849, 140, 727, 322, 773, 496, 487, 1],
      #[548, 490, 306, 818, 669, 175, 478, 517, 5, 694, 802, 216, 234, 783, 185, 382, 575, 214, 286, 843, 437, 339, 323, 735, 526, 284, 728, 340, 64, 226, 1],
      #[704, 60, 720, 892, 42, 637, 405, 576, 776, 936, 213, 141, 4, 122, 37, 451, 327, 241, 943, 29, 801, 153, 468, 939, 574, 898, 630, 424, 229, 508, 369, 1]
      ]
  let coeff (i j : ℕ) : ZMod 1009 :=
    if j ≤ i then (polyRows[i]!).getD j 0 else 0
  have cert_orth : ∀ i : Fin 32, ∀ k : Fin i.val,
      (∑ j ∈ Finset.range (i.val+1), coeff i j * (μ (j+k.val+1) : ZMod 1009)) = 0 := by
    decide +kernel
  have cert_piv : ∀ i : Fin 32,
      (∑ j ∈ Finset.range (i.val+1), coeff i j * (μ (j+i.val+1) : ZMod 1009)) ≠ 0 := by
    decide +kernel
  refine hankel_prefix_of_triangular_moments μ 1009 32 (by decide) coeff ?_ ?_ ?_ n hn
  · intro i j h
    simp [coeff, Nat.not_le.mpr h]
  · intro i hi k hk
    exact cert_orth ⟨i, hi⟩ ⟨k, hk⟩
  · intro i hi
    exact cert_piv ⟨i, hi⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228548.main := by
  intro hzero hunit n hn0
  clear hn0
  let block (r : ℕ) := Matrix.of fun i j : Fin r => μ (i.val+j.val+1)
  let v (r : ℕ) (i : Fin r) := μ (r+i.val+1)
  let numerator (r : ℕ) : ℤ := ∑ i, (∑ j, v r j * (block r).adjugate j i) * v r i
  let parity (r : ℕ) : ZMod 2 := ∑ i, (v r i : ZMod 2) * ((block r).adjugate i i : ZMod 2)
  change (block n).det ≠ 0
  induction n with
  | zero => exact finite_prefix 0 (by omega)
  | succ n ih =>
    by_cases hn : n < 32
    · exact finite_prefix _ (by omega)
    have hborder : (block (n+1)).det = μ (2*n+1) * (block n).det - numerator n :=
      integer_hankel_border μ n ih
    have hpar : (numerator n : ZMod 2) = parity n := hankel_numerator_mod_two μ n
    intro hz
    rw [hborder] at hz
    have he : numerator n = μ (2*n+1) * (block n).det := (sub_eq_zero.mp hz).symm
    let S (m : ℕ) := Matrix.of fun i j : Fin m =>
      if Squarefree (i.val+j.val+1) then (1 : ZMod 2) else 0
    have hbin : (S (n+1)).det = 0 := by
      have h := congrArg (Int.castRingHom (ZMod 2)) (show (block (n+1)).det = 0 from hborder.trans hz)
      rw [RingHom.map_det, map_zero] at h
      change (Matrix.of fun i j : Fin (n+1) => (μ (i.val+j.val+1) : ZMod 2)).det = 0 at h
      simpa only [S, moebius_mod_two_eq_indicator] using h
    obtain ⟨b, hb, hgood, hrun⟩ := next_squarefree_anchor (n+1) hbin
    by_cases hsf : Squarefree (2*n+1)
    · have hm := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      have hsign : (μ (2*n+1) : ZMod 2) = 1 := by
        simp [ArithmeticFunction.moebius_apply_of_squarefree hsf]
      have hp : parity n = ((block n).det : ZMod 2) := by
        rw [← hpar, he, Int.cast_mul, hsign, one_mul]
      apply hunit n (by omega) b hb hgood (fun j hj => hrun j hj) ih hsf hp
      change (numerator n)^2 = (block n).det^2
      rw [he, mul_pow, hm, one_mul]
    · have hnum : numerator n = 0 := by
        rw [he, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf, zero_mul]
      exact hzero n (by omega) b hb hgood (fun j hj => hrun j hj) ih hsf
        (show parity n = 0 by rw [← hpar, hnum, Int.cast_zero]) hnum

end OMA.R_oeis_a228548_R1
