import OMAStatements.S_mo_213038
import Mathlib

open MvPolynomial

/-- `x` and `x'` have degree at most `A` and agree in degree `A`. -/
def CS_rel {σ K : Type} [Field K] (x x' : MvPolynomial σ K) (A : ℕ) : Prop :=
  x.totalDegree ≤ A ∧ x'.totalDegree ≤ A ∧ (x - x' = 0 ∨ (x - x').totalDegree < A)

theorem CS_small_mul {σ K : Type} [Field K] {a y : MvPolynomial σ K} {A B : ℕ}
    (h : a = 0 ∨ a.totalDegree < A) (hy : y.totalDegree ≤ B) :
    a * y = 0 ∨ (a * y).totalDegree < A + B := by
  rcases h with h | h
  · left; rw [h, zero_mul]
  · right
    have := totalDegree_mul a y
    omega

theorem CS_small_add {σ K : Type} [Field K] {a c : MvPolynomial σ K} {A : ℕ}
    (h : a = 0 ∨ a.totalDegree < A) (h' : c = 0 ∨ c.totalDegree < A) :
    a + c = 0 ∨ (a + c).totalDegree < A := by
  rcases h with h | h
  · rw [h, zero_add]; exact h'
  · rcases h' with h' | h'
    · rw [h', add_zero]; exact Or.inr h
    · right
      have := totalDegree_add a c
      have := max_lt h h'
      omega

theorem CS_rel_refl {σ K : Type} [Field K] {x : MvPolynomial σ K} {A : ℕ}
    (h : x.totalDegree ≤ A) : CS_rel x x A :=
  ⟨h, h, Or.inl (sub_self x)⟩

theorem CS_rel_mul {σ K : Type} [Field K] {x x' y y' : MvPolynomial σ K} {A B : ℕ}
    (h : CS_rel x x' A) (h' : CS_rel y y' B) : CS_rel (x * y) (x' * y') (A + B) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h'
  refine ⟨(totalDegree_mul x y).trans (add_le_add h1 k1),
    (totalDegree_mul x' y').trans (add_le_add h2 k2), ?_⟩
  have e : x * y - x' * y' = (x - x') * y + (y - y') * x' := by ring
  rw [e]
  refine CS_small_add (CS_small_mul h3 k1) ?_
  have := CS_small_mul k3 h2
  rwa [add_comm] at this

theorem CS_rel_add {σ K : Type} [Field K] {x x' y y' : MvPolynomial σ K} {A : ℕ}
    (h : CS_rel x x' A) (h' : CS_rel y y' A) : CS_rel (x + y) (x' + y') A := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h'
  refine ⟨(totalDegree_add x y).trans (max_le h1 k1),
    (totalDegree_add x' y').trans (max_le h2 k2), ?_⟩
  have e : x + y - (x' + y') = (x - x') + (y - y') := by ring
  rw [e]
  exact CS_small_add h3 k3

theorem CS_rel_pow {σ K : Type} [Field K] {x x' : MvPolynomial σ K} {A : ℕ}
    (h : CS_rel x x' A) (e : ℕ) : CS_rel (x ^ e) (x' ^ e) (e * A) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact CS_rel_refl (by simp)
  | succ e ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact CS_rel_mul ih h

theorem CS_rel_prod {σ K ι : Type} [Field K] (S : Finset ι) (x x' : ι → MvPolynomial σ K)
    (A : ι → ℕ) (h : ∀ k ∈ S, CS_rel (x k) (x' k) (A k)) :
    CS_rel (∏ k ∈ S, x k) (∏ k ∈ S, x' k) (∑ k ∈ S, A k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact CS_rel_refl (by simp)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact CS_rel_mul (h a (Finset.mem_insert_self a S))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem CS_rel_sum {σ K ι : Type} [Field K] (S : Finset ι) (x x' : ι → MvPolynomial σ K)
    (A : ℕ) (h : ∀ k ∈ S, CS_rel (x k) (x' k) A) :
    CS_rel (∑ k ∈ S, x k) (∑ k ∈ S, x' k) A := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact CS_rel_refl (by simp)
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact CS_rel_add (h a (Finset.mem_insert_self a S))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem CS_rel_one_sub {σ K : Type} [Field K] {x x' : MvPolynomial σ K} {A : ℕ}
    (h : CS_rel x x' A) : CS_rel (1 - x) (1 - x') A := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(totalDegree_sub _ _).trans (max_le (by simp) h1),
    (totalDegree_sub _ _).trans (max_le (by simp) h2), ?_⟩
  have e : (1 - x) - (1 - x') = -(x - x') := by ring
  rw [e, totalDegree_neg, neg_eq_zero]
  exact h3

theorem CS_rel_aff {σ K : Type} [Field K] [Fintype σ] (a a' : K) (c : σ → K) :
    CS_rel (C a + ∑ j, C (c j) * X j : MvPolynomial σ K) (C a' + ∑ j, C (c j) * X j) 1 := by
  have hL : (∑ j, C (c j) * X j : MvPolynomial σ K).totalDegree ≤ 1 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro j _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  refine ⟨(totalDegree_add _ _).trans (max_le (by simp) hL),
    (totalDegree_add _ _).trans (max_le (by simp) hL), Or.inr ?_⟩
  have e : (C a + ∑ j, C (c j) * X j : MvPolynomial σ K) - (C a' + ∑ j, C (c j) * X j)
      = C (a - a') := by
    rw [C_sub]; ring
  rw [e, totalDegree_C]
  exact Nat.zero_lt_one

theorem CS_rel_monomial {σ τ K : Type} [Field K] (s s' : τ → MvPolynomial σ K)
    (hs : ∀ k, CS_rel (s k) (s' k) 1) (v : τ →₀ ℕ) (c : K) :
    CS_rel (aeval s (monomial v c)) (aeval s' (monomial v c)) (Finsupp.degree v) := by
  rw [aeval_monomial, aeval_monomial]
  have h0 : CS_rel (algebraMap K (MvPolynomial σ K) c) (algebraMap K (MvPolynomial σ K) c) 0 :=
    CS_rel_refl (by rw [MvPolynomial.algebraMap_eq, totalDegree_C])
  have h1 := CS_rel_prod v.support (fun k => s k ^ v k) (fun k => s' k ^ v k) (fun k => v k)
    (fun k _ => by simpa using CS_rel_pow (hs k) (v k))
  have := CS_rel_mul h0 h1
  rw [zero_add] at this
  exact this

theorem CS_rel_hom {σ τ K : Type} [Field K] (s s' : τ → MvPolynomial σ K)
    (hs : ∀ k, CS_rel (s k) (s' k) 1) (f : MvPolynomial τ K) (d : ℕ) (hf : f.IsHomogeneous d) :
    CS_rel (aeval s f) (aeval s' f) d := by
  have key := CS_rel_sum f.support (fun v => aeval s (monomial v (coeff v f)))
    (fun v => aeval s' (monomial v (coeff v f))) d (fun v hv => by
      have hd : Finsupp.degree v = d := by
        have := hf (mem_support_iff.mp hv)
        rw [Finsupp.degree_eq_weight_one]
        exact this
      have := CS_rel_monomial s s' hs v (coeff v f)
      rwa [hd] at this)
  simp only [← map_sum] at key
  rwa [← f.as_sum] at key

theorem CS_count {σ K : Type} [Field K] [Fintype K] [Fintype σ] [DecidableEq σ] (m : ℕ)
    (a : Fin m → MvPolynomial σ K) :
    ((Nat.card {w : σ → K // ∀ i, eval w (a i) = 0} : ℕ) : K) =
      ∑ w, eval w (∏ i, (1 - a i ^ (Fintype.card K - 1))) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hq : Fintype.card K - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := K)
    omega
  rw [map_prod]
  split_ifs with h
  · symm
    refine Finset.prod_eq_one (fun i _ => ?_)
    rw [map_sub, map_one, map_pow, h i, zero_pow hq, sub_zero]
  · symm
    simp only [not_forall] at h
    obtain ⟨i, hi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [map_sub, map_one, map_pow, FiniteField.pow_card_sub_one_eq_one _ hi, sub_self]

theorem CS_eval_aeval {σ τ K : Type} [Field K] (s : τ → MvPolynomial σ K) (w : σ → K)
    (f : MvPolynomial τ K) : eval w (aeval s f) = eval (fun k => eval w (s k)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, MvPolynomial.algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem CS_main (K : Type) [Field K] [Fintype K] (n m d : ℕ)
    (f : Fin m → MvPolynomial (Fin n) K) (hf : ∀ i, (f i).IsHomogeneous d)
    (b : Fin (m * d) → (Fin n → K)) (u u' : Fin n → K) :
    ((Nat.card {w : Fin (m * d) → K // ∀ i, eval (u + ∑ j, w j • b j) (f i) = 0} : ℕ) : K) =
      ((Nat.card {w : Fin (m * d) → K // ∀ i, eval (u' + ∑ j, w j • b j) (f i) = 0} : ℕ) : K) := by
  have hs : ∀ (t : Fin n → K) (w : Fin (m * d) → K) (i : Fin m),
      eval (t + ∑ j, w j • b j) (f i) =
        eval w (aeval (fun k => (C (t k) + ∑ j, C (b j k) * X j : MvPolynomial (Fin (m * d)) K))
          (f i)) := by
    intro t w i
    rw [CS_eval_aeval]
    have e : (fun k => eval w (C (t k) + ∑ j, C (b j k) * X j : MvPolynomial (Fin (m * d)) K))
        = t + ∑ j, w j • b j := by
      funext k
      simp [Finset.sum_apply, mul_comm]
    rw [e]
  simp only [hs]
  rw [CS_count, CS_count]
  set q := Fintype.card K with hq
  have hrel := CS_rel_prod Finset.univ
    (fun i : Fin m => 1 - (aeval (fun k => (C (u k) + ∑ j, C (b j k) * X j :
      MvPolynomial (Fin (m * d)) K)) (f i)) ^ (q - 1))
    (fun i : Fin m => 1 - (aeval (fun k => (C (u' k) + ∑ j, C (b j k) * X j :
      MvPolynomial (Fin (m * d)) K)) (f i)) ^ (q - 1))
    (fun _ => (q - 1) * d)
    (fun i _ => CS_rel_one_sub (CS_rel_pow (CS_rel_hom _ _
      (fun k => CS_rel_aff (u k) (u' k) (fun j => b j k)) (f i) d (hf i)) (q - 1)))
  obtain ⟨-, -, h3⟩ := hrel
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← map_sub]
  rcases h3 with h3 | h3
  · rw [h3]; simp
  · refine MvPolynomial.sum_eval_eq_zero _ ?_
    refine lt_of_lt_of_eq h3 ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← hq]
    ring

theorem L_coset (K : Type) [Field K] [Fintype K] (n m d : ℕ) (hd : 0 < d)
    (f : Fin m → MvPolynomial (Fin n) K) (hf : ∀ i, (f i).IsHomogeneous d)
    (b : Fin (m * d) → (Fin n → K)) (u : Fin n → K) :
    ((Nat.card {w : Fin (m * d) → K // ∀ i, eval (u + ∑ j, w j • b j) (f i) = 0} : ℕ) : K) =
      ((Nat.card {w : Fin (m * d) → K // ∀ i, eval (∑ j, w j • b j) (f i) = 0} : ℕ) : K) := by
  have := CS_main K n m d f hf b u 0
  simpa only [zero_add] using this

theorem FN_zero (K : Type) [Field K] (n d : ℕ) (hd : 0 < d)
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous d) : eval (0 : Fin n → K) p = 0 := by
  rw [eval_zero, constantCoeff_eq]
  exact hp.coeff_eq_zero (by simpa using hd.ne)

theorem FN_greedy (K : Type) [Field K] [Fintype K] (n : ℕ) (Z : Finset (Fin n → K))
    (h0 : (0 : Fin n → K) ∈ Z) :
    ∀ k : ℕ, Z.card * Fintype.card K ^ k < Fintype.card K ^ n →
      ∃ b : Fin k → (Fin n → K), LinearIndependent K b ∧
        ∀ w : Fin k → K, ∑ j, w j • b j ∈ Z → ∑ j, w j • b j = 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun w _ => by simp⟩
  | succ k ih =>
    intro hk
    have hq : 0 < Fintype.card K := Fintype.card_pos
    have hk' : Z.card * Fintype.card K ^ k < Fintype.card K ^ n := by
      refine lt_of_le_of_lt ?_ hk
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (Nat.le_succ k))
    obtain ⟨b, hb, hbZ⟩ := ih hk'
    let B : Finset (Fin n → K) := (Z ×ˢ (Finset.univ : Finset ((Fin k → K) × K))).image
      (fun p => ∑ j, p.2.1 j • b j + p.2.2 • p.1)
    have hB : B.card < Fintype.card (Fin n → K) := by
      calc B.card ≤ (Z ×ˢ (Finset.univ : Finset ((Fin k → K) × K))).card := Finset.card_image_le
        _ = Z.card * (Fintype.card K ^ k * Fintype.card K) := by
          simp [Finset.card_product, Fintype.card_prod]
        _ < Fintype.card K ^ n := by rwa [← pow_succ]
        _ = Fintype.card (Fin n → K) := by simp
    obtain ⟨v, hv⟩ : ∃ v, v ∉ B := by
      by_contra hcon
      push Not at hcon
      have hBu : B = Finset.univ := Finset.eq_univ_iff_forall.2 hcon
      rw [hBu, Finset.card_univ] at hB
      exact lt_irrefl _ hB
    have hvB : ∀ z, z ∈ Z → ∀ (w : Fin k → K) (c : K), ∑ j, w j • b j + c • z ≠ v := by
      intro z hz w c h
      apply hv
      exact Finset.mem_image.2 ⟨(z, (w, c)), by simp [hz], h⟩
    refine ⟨Fin.cons v b, ?_, ?_⟩
    · rw [linearIndependent_finCons]
      refine ⟨hb, fun hmem => ?_⟩
      obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
      exact hvB 0 h0 w 0 (by simp [hw])
    · intro w hw
      rw [Fin.sum_univ_succ] at hw ⊢
      simp only [Fin.cons_zero, Fin.cons_succ] at hw ⊢
      by_cases ha : w 0 = 0
      · rw [ha, zero_smul, zero_add] at hw ⊢
        exact hbZ _ hw
      · exfalso
        refine hvB _ hw (fun j => -(w 0)⁻¹ * w j.succ) (w 0)⁻¹ ?_
        have hs : ∑ j, (-(w 0)⁻¹ * w j.succ) • b j
            = -((w 0)⁻¹ • ∑ j : Fin k, w j.succ • b j) := by
          rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_smul, neg_smul]
        rw [hs, smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul]
        abel

theorem FN_count (K : Type) [Field K] [Fintype K] (n D : ℕ) (Z : Finset (Fin n → K))
    (b : Fin D → (Fin n → K))
    (hcos : ∀ u : Fin n → K, ∃ w : Fin D → K, u + ∑ j, w j • b j ∈ Z) :
    Fintype.card K ^ n ≤ Z.card * Fintype.card K ^ D := by
  classical
  have hsurj : Function.Surjective
      (fun p : {z // z ∈ Z} × (Fin D → K) => (p.1 : Fin n → K) - ∑ j, p.2 j • b j) := by
    intro u
    obtain ⟨w, hw⟩ := hcos u
    exact ⟨(⟨_, hw⟩, w), by simp⟩
  have h := Fintype.card_le_of_surjective _ hsurj
  simpa [Fintype.card_prod] using h

theorem FN_assembled (K : Type) [Field K] [Fintype K] (n m d : ℕ) (hd : 0 < d)
    (f : Fin m → MvPolynomial (Fin n) K) (hf : ∀ i, (f i).IsHomogeneous d) :
    Fintype.card K ^ (n - m*d) ≤ Nat.card {x : Fin n → K // ∀ i, eval x (f i) = 0} := by
  classical
  let Z : Finset (Fin n → K) := Finset.univ.filter (fun x => ∀ i, eval x (f i) = 0)
  have hZ : ∀ x, x ∈ Z ↔ ∀ i, eval x (f i) = 0 := fun x => by simp [Z]
  have hN : Nat.card {x : Fin n → K // ∀ i, eval x (f i) = 0} = Z.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hN]
  have h0 : (0 : Fin n → K) ∈ Z := (hZ 0).2 fun i => FN_zero K n d hd (f i) (hf i)
  have hq : 0 < Fintype.card K := Fintype.card_pos
  have hmain : Fintype.card K ^ n ≤ Z.card * Fintype.card K ^ (m * d) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hb, hbZ⟩ := FN_greedy K n Z h0 (m * d) hlt
    refine absurd (FN_count K n (m * d) Z b ?_) (not_le.2 hlt)
    intro u
    have h1 : Nat.card {w : Fin (m * d) → K // ∀ i, eval (∑ j, w j • b j) (f i) = 0} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun x y => ?_⟩, ⟨⟨0, fun i => by simpa using (hZ 0).1 h0 i⟩⟩⟩
      have key : ∀ w : Fin (m * d) → K, (∀ i, eval (∑ j, w j • b j) (f i) = 0) → w = 0 := by
        intro w hw
        have hs := hbZ w ((hZ _).2 hw)
        funext j
        exact Fintype.linearIndependent_iff.1 hb w hs j
      exact Subtype.ext ((key x.1 x.2).trans (key y.1 y.2).symm)
    have h2 := L_coset K n m d hd f hf b u
    rw [h1, Nat.cast_one] at h2
    by_contra hne
    push Not at hne
    have hemp : IsEmpty {w : Fin (m * d) → K // ∀ i, eval (u + ∑ j, w j • b j) (f i) = 0} :=
      ⟨fun w => hne w.1 ((hZ _).2 w.2)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero] at h2
    exact zero_ne_one h2
  by_cases hnD : m * d ≤ n
  · have hpow : Fintype.card K ^ (n - m * d) * Fintype.card K ^ (m * d) = Fintype.card K ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hnD]
    rw [← hpow] at hmain
    exact Nat.le_of_mul_le_mul_right hmain (pow_pos hq _)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hnD), pow_zero]
    exact Finset.card_pos.2 ⟨0, h0⟩

/-- FINAL: the target, from L_coset. -/
theorem assembled : ∀ (K : Type) [Field K] [Fintype K] (n m d : ℕ) (hd : 0 < d)
    (f : Fin m → MvPolynomial (Fin n) K) (hf : ∀ i, (f i).IsHomogeneous d),
    Fintype.card K ^ (n - m*d) ≤ Nat.card {x : Fin n → K // ∀ i, eval x (f i) = 0} :=
  FN_assembled

theorem OMA.solution : type_of% @OMA.S_mo_213038.main := assembled
