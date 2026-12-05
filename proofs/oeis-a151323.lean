import OMAStatements.S_oeis_a151323
import Mathlib

/-!
# Proof of oeis-a151323 (Double Kreweras quadrant walks)

We prove both parts of `OMA.S_oeis_a151323.main`:
1. The algebraic generating function `(1 + 2 * X * A) ^ 4 * (1 - 6 * X) = 1 + 2 * X`, using
   the Bousquet-Melou-Mishna half-orbit sum in `(AddMonoidAlgebra ℚ (ℤ × ℤ))⟦X⟧`, extraction
   of the diagonal `[y^0]` via the kernel factorization `K = D_half * (1 - y⁻¹ Y₀) * (1 - y Y₁⁻¹)`,
   canonical factorization of the discriminant `Δ(x)` via the rational power series `Z` satisfying
   `Z (1 - Z)^2 = X (1 - 2 Z + 6 Z^2 - 2 Z^3 + Z^4)`, and evaluation at `x = 1`.
2. Mathar's order-2 P-recurrence, deduced directly by formally differentiating
   `(1 + 2 * X * A) ^ 4 * (1 - 6 * X) = 1 + 2 * X`.
-/

namespace OMA.OeisA151323Proof

open OMA.S_oeis_a151323 PowerSeries Finset
open scoped PowerSeries

noncomputable section

/-! ### Section 1: Combinatorial walk counts and recurrence -/

private def validWalks (n : ℕ) : Finset (Fin n → ℤ × ℤ) :=
  (Fintype.piFinset fun _ : Fin n => OMA.S_oeis_a151323.steps).filter fun s =>
    ∀ k ≤ n, 0 ≤ (∑ i : Fin n with i.val < k, s i).1 ∧
      0 ≤ (∑ i : Fin n with i.val < k, s i).2

private lemma a_eq_card_validWalks (n : ℕ) :
    OMA.S_oeis_a151323.a n = (validWalks n).card := rfl

private def walkEnd (n : ℕ) (s : Fin n → ℤ × ℤ) : ℤ × ℤ :=
  ∑ i : Fin n, s i

private def walkCount (n : ℕ) (x y : ℤ) : ℕ :=
  ((validWalks n).filter fun s => walkEnd n s = (x, y)).card

private lemma steps_bounds {d : ℤ × ℤ} (hd : d ∈ OMA.S_oeis_a151323.steps) :
    -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
  simp only [OMA.S_oeis_a151323.steps, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma walkEnd_bounds {n : ℕ} {s : Fin n → ℤ × ℤ} (hs : s ∈ validWalks n) :
    0 ≤ (walkEnd n s).1 ∧ (walkEnd n s).1 ≤ n ∧
      0 ≤ (walkEnd n s).2 ∧ (walkEnd n s).2 ≤ n := by
  simp only [validWalks, Finset.mem_filter, Fintype.mem_piFinset] at hs
  have hnn := hs.2 n (le_refl n)
  have heq : (∑ i : Fin n with i.val < n, s i) = walkEnd n s := by
    unfold walkEnd
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  rw [heq] at hnn
  have hle1 : (walkEnd n s).1 ≤ ∑ _ : Fin n, (1 : ℤ) := by
    unfold walkEnd
    rw [Prod.fst_sum]
    exact Finset.sum_le_sum fun i _ => (steps_bounds (hs.1 i)).2.1
  have hle2 : (walkEnd n s).2 ≤ ∑ _ : Fin n, (1 : ℤ) := by
    unfold walkEnd
    rw [Prod.snd_sum]
    exact Finset.sum_le_sum fun i _ => (steps_bounds (hs.1 i)).2.2.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    at hle1 hle2
  exact ⟨hnn.1, hle1, hnn.2, hle2⟩

private lemma walkCount_eq_zero_of_lt_zero {n : ℕ} {x y : ℤ} (h : x < 0 ∨ y < 0) :
    walkCount n x y = 0 := by
  unfold walkCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hxy
  have hb := walkEnd_bounds hs
  rw [hxy] at hb
  omega

private lemma walkCount_eq_zero_of_gt {n : ℕ} {x y : ℤ} (h : (n : ℤ) < x ∨ (n : ℤ) < y) :
    walkCount n x y = 0 := by
  unfold walkCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hxy
  have hb := walkEnd_bounds hs
  rw [hxy] at hb
  omega

private lemma a_eq_sum_walkCount (n : ℕ) :
    OMA.S_oeis_a151323.a n = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      walkCount n i j := by
  rw [a_eq_card_validWalks]
  have hpart : validWalks n = ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).biUnion
      fun p => (validWalks n).filter fun s => walkEnd n s = ((p.1 : ℤ), (p.2 : ℤ))) := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hs
      have hb := walkEnd_bounds hs
      refine ⟨((walkEnd n s).1.toNat, (walkEnd n s).2.toNat), ⟨?_, ?_⟩, hs, ?_⟩
      · omega
      · omega
      · ext <;> simp [Int.toNat_of_nonneg hb.1, Int.toNat_of_nonneg hb.2.2.1]
    · rintro ⟨_, _, hs, _⟩
      exact hs
  have hdisj : Set.PairwiseDisjoint
      (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
      fun p => (validWalks n).filter fun s => walkEnd n s = ((p.1 : ℤ), (p.2 : ℤ)) := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_filter] at hs₁ hs₂
    apply hne
    have heq := hs₁.2.symm.trans hs₂.2
    ext <;> simp only [Prod.mk.injEq, Nat.cast_inj] at heq <;> tauto
  rw [hpart, Finset.card_biUnion hdisj, Finset.sum_product]
  rfl

private lemma walkCount_zero (x y : ℤ) :
    walkCount 0 x y = if x = 0 ∧ y = 0 then 1 else 0 := by
  unfold walkCount validWalks walkEnd
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have huniv : ((Fintype.piFinset fun _ : Fin 0 => OMA.S_oeis_a151323.steps).filter
        fun s => ∀ k ≤ 0, 0 ≤ (∑ i : Fin 0 with i.val < k, s i).1 ∧
          0 ≤ (∑ i : Fin 0 with i.val < k, s i).2).filter
        (fun s => (∑ i : Fin 0, s i) = (0, 0)) = Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, iff_true]
      refine ⟨⟨fun i => Fin.elim0 i, fun k _ => ?_⟩, ?_⟩
      · have hemp : (Finset.univ.filter fun i : Fin 0 => i.val < k) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun i _ => Fin.elim0 i
        rw [hemp, Finset.sum_empty]
        simp
      · rw [Finset.univ_eq_empty, Finset.sum_empty]
        rfl
    rw [huniv, Finset.card_univ, Fintype.card_unique]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hs
    have h0 : (∑ i : Fin 0, s i) = (0, 0) := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
    rw [h0] at hs
    exact h ⟨(Prod.ext_iff.mp hs).1.symm, (Prod.ext_iff.mp hs).2.symm⟩

private lemma walkCount_symm (n : ℕ) (x y : ℤ) : walkCount n x y = walkCount n y x := by
  unfold walkCount
  refine Finset.card_bij (fun s _ i => ((s i).2, (s i).1)) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, validWalks, Fintype.mem_piFinset] at hs ⊢
    refine ⟨⟨fun i => ?_, fun k hk => ?_⟩, ?_⟩
    · have hi := hs.1.1 i
      simp only [OMA.S_oeis_a151323.steps, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      rcases hi with h | h | h | h | h | h <;> simp [h]
    · have hk' := hs.1.2 k hk
      have hf1 : (∑ i : Fin n with i.val < k, ((s i).2, (s i).1)).1 =
          (∑ i : Fin n with i.val < k, s i).2 := by
        simp [Prod.fst_sum, Prod.snd_sum]
      have hf2 : (∑ i : Fin n with i.val < k, ((s i).2, (s i).1)).2 =
          (∑ i : Fin n with i.val < k, s i).1 := by
        simp [Prod.fst_sum, Prod.snd_sum]
      rw [hf1, hf2]
      exact ⟨hk'.2, hk'.1⟩
    · have he := hs.2
      have h1 : (∑ i : Fin n, ((s i).2, (s i).1)).1 = (walkEnd n s).2 := by
        unfold walkEnd; simp [Prod.fst_sum, Prod.snd_sum]
      have h2 : (∑ i : Fin n, ((s i).2, (s i).1)).2 = (walkEnd n s).1 := by
        unfold walkEnd; simp [Prod.fst_sum, Prod.snd_sum]
      unfold walkEnd
      ext <;> [rw [h1]; rw [h2]] <;> simp [he]
  · intro s₁ _ s₂ _ h
    ext i
    · exact congrArg (fun f => (f i).2) h
    · exact congrArg (fun f => (f i).1) h
  · intro s hs
    refine ⟨fun i => ((s i).2, (s i).1), ?_, ?_⟩
    · simp only [Finset.mem_filter, validWalks, Fintype.mem_piFinset] at hs ⊢
      refine ⟨⟨fun i => ?_, fun k hk => ?_⟩, ?_⟩
      · have hi := hs.1.1 i
        simp only [OMA.S_oeis_a151323.steps, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        rcases hi with h | h | h | h | h | h <;> simp [h]
      · have hk' := hs.1.2 k hk
        have hf1 : (∑ i : Fin n with i.val < k, ((s i).2, (s i).1)).1 =
            (∑ i : Fin n with i.val < k, s i).2 := by
          simp [Prod.fst_sum, Prod.snd_sum]
        have hf2 : (∑ i : Fin n with i.val < k, ((s i).2, (s i).1)).2 =
            (∑ i : Fin n with i.val < k, s i).1 := by
          simp [Prod.fst_sum, Prod.snd_sum]
        rw [hf1, hf2]
        exact ⟨hk'.2, hk'.1⟩
      · have he := hs.2
        have h1 : (∑ i : Fin n, ((s i).2, (s i).1)).1 = (walkEnd n s).2 := by
          unfold walkEnd; simp [Prod.fst_sum, Prod.snd_sum]
        have h2 : (∑ i : Fin n, ((s i).2, (s i).1)).2 = (walkEnd n s).1 := by
          unfold walkEnd; simp [Prod.fst_sum, Prod.snd_sum]
        unfold walkEnd
        ext <;> [rw [h1]; rw [h2]] <;> simp [he]
    · ext i <;> rfl

private lemma walkCount_succ (n : ℕ) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    walkCount (n + 1) x y =
      ∑ d ∈ OMA.S_oeis_a151323.steps, walkCount n (x - d.1) (y - d.2) := by
  let prev (d : ℤ × ℤ) : Finset (Fin n → ℤ × ℤ) :=
    (validWalks n).filter fun s => walkEnd n s = (x - d.1, y - d.2)
  have hsum : ∑ d ∈ OMA.S_oeis_a151323.steps, walkCount n (x - d.1) (y - d.2) =
      (OMA.S_oeis_a151323.steps.sigma prev).card := by
    rw [Finset.card_sigma]
    rfl
  rw [hsum]
  unfold walkCount
  refine Finset.card_nbij'
    (fun s => ⟨s (Fin.last n), Fin.init s⟩)
    (fun p => Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, validWalks, Fintype.mem_piFinset,
      Finset.mem_sigma, prev] at hs ⊢
    refine ⟨hs.1.1 (Fin.last n), ⟨⟨fun i => hs.1.1 i.castSucc, fun k hk => ?_⟩, ?_⟩⟩
    · have hk' := hs.1.2 k (Nat.le_succ_of_le hk)
      have heq : (∑ i : Fin n with i.val < k, Fin.init s i) =
          ∑ i : Fin (n + 1) with i.val < k, s i := by
        refine Finset.sum_bij (fun i _ => Fin.castSucc i) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi ⊢
          exact hi
        · intro a₁ _ a₂ _ h
          exact Fin.castSucc_injective n h
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨⟨b.val, lt_of_lt_of_le hb hk⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hb
        · intro i _
          rfl
      rw [heq]
      exact hk'
    · have hsum_snoc : walkEnd (n + 1) s = walkEnd n (Fin.init s) + s (Fin.last n) := by
        unfold walkEnd
        rw [Fin.sum_univ_castSucc]
        rfl
      have hs_end := hs.2
      rw [hsum_snoc] at hs_end
      ext <;>
        [have := congrArg Prod.fst hs_end; have := congrArg Prod.snd hs_end] <;>
        simp only [Prod.fst_add, Prod.snd_add] at * <;>
        omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, prev, Finset.mem_filter, validWalks,
      Fintype.mem_piFinset] at hp ⊢
    refine ⟨⟨fun i => ?_, fun k hk => ?_⟩, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]; exact hp.1
      · rw [Fin.snoc_castSucc]; exact hp.2.1.1 j
    · rcases eq_or_lt_of_le hk with rfl | hk_lt
      · have hfull : (∑ i : Fin (n + 1) with i.val < n + 1, Fin.snoc p.2 p.1 i) =
            walkEnd (n + 1) (Fin.snoc p.2 p.1) := by
          unfold walkEnd
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact i.isLt
        have hsnoc : walkEnd (n + 1) (Fin.snoc p.2 p.1) = walkEnd n p.2 + p.1 := by
          unfold walkEnd
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hfull, hsnoc, hp.2.2]
        simp only [Prod.fst_add, Prod.snd_add]
        constructor <;> omega
      · have hk_le : k ≤ n := Nat.lt_succ_iff.mp hk_lt
        have hk' := hp.2.1.2 k hk_le
        have heq : (∑ i : Fin (n + 1) with i.val < k, Fin.snoc p.2 p.1 i) =
            ∑ i : Fin n with i.val < k, p.2 i := by
          symm
          refine Finset.sum_bij (fun i _ => Fin.castSucc i) ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi ⊢
            exact hi
          · intro a₁ _ a₂ _ h
            exact Fin.castSucc_injective n h
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            refine ⟨⟨b.val, lt_of_lt_of_le hb hk_le⟩, ?_, Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hb
          · intro i _
            rw [Fin.snoc_castSucc]
        rw [heq]
        exact hk'
    · unfold walkEnd
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hend : (∑ i : Fin n, p.2 i) = walkEnd n p.2 := rfl
      rw [hend, hp.2.2]
      ext <;> simp
  · intro s _
    exact Fin.snoc_init_self s
  · intro p _
    ext <;> simp [Fin.snoc_last, Fin.init_snoc]

/-! ### Section 2: Laurent polynomials L1, L2 and [y^j] extraction -/

private abbrev L1 := AddMonoidAlgebra ℚ ℤ
private abbrev L2 := AddMonoidAlgebra ℚ (ℤ × ℤ)

private def lx (i : ℤ) : L1 := AddMonoidAlgebra.single i 1
private def lxy (i j : ℤ) : L2 := AddMonoidAlgebra.single (i, j) 1

private lemma lx_mul (i₁ i₂ : ℤ) : lx i₁ * lx i₂ = lx (i₁ + i₂) := by
  unfold lx
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

private lemma lxy_mul (i₁ j₁ i₂ j₂ : ℤ) : lxy i₁ j₁ * lxy i₂ j₂ = lxy (i₁ + i₂) (j₁ + j₂) := by
  unfold lxy
  rw [AddMonoidAlgebra.single_mul_single, mul_one, Prod.mk_add_mk]

private lemma lx_zero : lx 0 = 1 := rfl
private lemma lxy_zero : lxy 0 0 = 1 := rfl

private def embedL : L1 →+* L2 :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (AddMonoidHom.inl ℤ ℤ)

private def embedY : L1 →+* L2 :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (AddMonoidHom.inr ℤ ℤ)

private def invX : L1 →+* L1 :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (AddEquiv.neg ℤ).toAddMonoidHom

private def eval1 : L1 →+* ℚ :=
  (AddMonoidAlgebra.lift ℚ ℚ ℤ (1 : Multiplicative ℤ →* ℚ)).toRingHom

private def eval11 : L2 →+* ℚ :=
  (AddMonoidAlgebra.lift ℚ ℚ (ℤ × ℤ) (1 : Multiplicative (ℤ × ℤ) →* ℚ)).toRingHom

private def phiEquiv : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun p := (-p.1, p.2 - p.1)
  invFun p := (-p.1, p.2 - p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp <;> ring

private def psiEquiv : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun p := (p.2 - p.1, -p.1)
  invFun p := (-p.2, p.1 - p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp <;> ring

private def phi2 : L2 →+* L2 :=
  AddMonoidAlgebra.mapDomainRingHom ℚ phiEquiv.toAddMonoidHom

private def psi2 : L2 →+* L2 :=
  AddMonoidAlgebra.mapDomainRingHom ℚ psiEquiv.toAddMonoidHom

@[simp]
private lemma embedL_lx (i : ℤ) : embedL (lx i) = lxy i 0 := by
  unfold embedL lx lxy
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

@[simp]
private lemma embedL_T (i : ℤ) : embedL (LaurentPolynomial.T i) = lxy i 0 :=
  embedL_lx i

@[simp]
private lemma embedL_C (c : ℚ) : embedL (LaurentPolynomial.C c) = AddMonoidAlgebra.single (0, 0) c := by
  unfold embedL LaurentPolynomial.C
  rw [AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

@[simp]
private lemma embedY_lx (j : ℤ) : embedY (lx j) = lxy 0 j := by
  unfold embedY lx lxy
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

@[simp]
private lemma embedY_T (j : ℤ) : embedY (LaurentPolynomial.T j) = lxy 0 j :=
  embedY_lx j

@[simp]
private lemma embedY_C (c : ℚ) : embedY (LaurentPolynomial.C c) = AddMonoidAlgebra.single (0, 0) c := by
  unfold embedY LaurentPolynomial.C
  rw [AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

@[simp]
private lemma invX_lx (i : ℤ) : invX (lx i) = lx (-i) := by
  unfold invX lx
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

@[simp]
private lemma invX_T (i : ℤ) : invX (LaurentPolynomial.T i) = LaurentPolynomial.T (-i) :=
  invX_lx i

@[simp]
private lemma invX_C (c : ℚ) : invX (LaurentPolynomial.C c) = LaurentPolynomial.C c := by
  unfold invX LaurentPolynomial.C
  rw [AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

@[simp]
private lemma eval1_lx (i : ℤ) : eval1 (lx i) = 1 := by
  unfold eval1 lx
  change (AddMonoidAlgebra.lift ℚ ℚ ℤ 1) (AddMonoidAlgebra.single i (1 : ℚ)) = 1
  rw [AddMonoidAlgebra.lift_single]
  simp

@[simp]
private lemma eval1_T (i : ℤ) : eval1 (LaurentPolynomial.T i) = 1 :=
  eval1_lx i

@[simp]
private lemma eval1_C (c : ℚ) : eval1 (LaurentPolynomial.C c) = c := by
  unfold eval1 LaurentPolynomial.C
  change (AddMonoidAlgebra.lift ℚ ℚ ℤ 1) (AddMonoidAlgebra.single (0 : ℤ) c) = c
  rw [AddMonoidAlgebra.lift_single]
  simp

@[simp]
private lemma eval11_lxy (i j : ℤ) : eval11 (lxy i j) = 1 := by
  unfold eval11 lxy
  change (AddMonoidAlgebra.lift ℚ ℚ (ℤ × ℤ) 1) (AddMonoidAlgebra.single (i, j) (1 : ℚ)) = 1
  rw [AddMonoidAlgebra.lift_single]
  simp

@[simp]
private lemma eval1_single (i : ℤ) (c : ℚ) : eval1 (AddMonoidAlgebra.single i c) = c := by
  unfold eval1
  change (AddMonoidAlgebra.lift ℚ ℚ ℤ 1) (AddMonoidAlgebra.single i c) = c
  rw [AddMonoidAlgebra.lift_single]
  simp

@[simp]
private lemma eval11_single (p : ℤ × ℤ) (c : ℚ) :
    eval11 (AddMonoidAlgebra.single p c) = c := by
  unfold eval11
  change (AddMonoidAlgebra.lift ℚ ℚ (ℤ × ℤ) 1) (AddMonoidAlgebra.single p c) = c
  rw [AddMonoidAlgebra.lift_single]
  simp

@[simp]
private lemma phi2_lxy (i j : ℤ) : phi2 (lxy i j) = lxy (-i) (j - i) := by
  unfold phi2 lxy
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

@[simp]
private lemma psi2_lxy (i j : ℤ) : psi2 (lxy i j) = lxy (j - i) (-i) := by
  unfold psi2 lxy
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma phi2_comp_embedL : phi2.comp embedL = psi2.comp embedL := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, phi2, psi2, embedL, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidHom.inl_apply]
    rfl
  · intro i
    exact (congrArg phi2 (embedL_lx i)).trans (by simp [phi2_lxy, psi2_lxy])

private lemma phi2_comp_embedY : phi2.comp embedY = embedY := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, phi2, embedY, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidHom.inr_apply]
    rfl
  · intro j
    exact (congrArg phi2 (embedY_lx j)).trans (by simp [phi2_lxy])

private lemma psi2_comp_embedY : psi2.comp embedY = embedL := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, psi2, embedY, embedL, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidHom.inr_apply, AddMonoidHom.inl_apply]
    rfl
  · intro j
    exact (congrArg psi2 (embedY_lx j)).trans (by simp [psi2_lxy])

private lemma coeff_phi2 (p : L2) (a b : ℤ) : (phi2 p).coeff (a, b) = p.coeff (-a, b - a) := by
  unfold phi2
  change (p.coeff.mapDomain phiEquiv) (a, b) = p.coeff (phiEquiv.symm (a, b))
  conv_lhs => rw [← phiEquiv.apply_symm_apply (a, b)]
  exact Finsupp.mapDomain_apply phiEquiv.injective _ _

private lemma coeff_psi2 (p : L2) (a b : ℤ) : (psi2 p).coeff (a, b) = p.coeff (-b, a - b) := by
  unfold psi2
  change (p.coeff.mapDomain psiEquiv) (a, b) = p.coeff (psiEquiv.symm (a, b))
  conv_lhs => rw [← psiEquiv.apply_symm_apply (a, b)]
  exact Finsupp.mapDomain_apply psiEquiv.injective _ _

private lemma coeff_invX (q : L1) (a : ℤ) : (invX q).coeff a = q.coeff (-a) := by
  unfold invX
  change (q.coeff.mapDomain (AddEquiv.neg ℤ)) a = q.coeff ((AddEquiv.neg ℤ).symm a)
  conv_lhs => rw [← (AddEquiv.neg ℤ).apply_symm_apply a]
  exact Finsupp.mapDomain_apply (AddEquiv.neg ℤ).injective _ _

private lemma eval11_comp_embedL : eval11.comp embedL = eval1 := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, embedL, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, eval11_single, eval1_single]
  · intro i
    exact (congrArg eval11 (embedL_lx i)).trans (by simp [eval11_lxy])

private def coeffY (j : ℤ) : L2 →ₗ[ℚ] L1 where
  toFun p := p.coeff.sum fun ab c => if ab.2 = j then AddMonoidAlgebra.single ab.1 c else 0
  map_add' p q := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index]
    · intro ab
      split_ifs <;> simp
    · intro ab c₁ c₂
      split_ifs <;> simp
  map_smul' r p := by
    simp only [RingHom.id_apply]
    change (r • p).coeff.sum _ = r • (p.coeff.sum _)
    have hsm : (r • p).coeff = r • p.coeff := rfl
    rw [hsm, Finsupp.sum_smul_index, Finsupp.smul_sum]
    · refine Finsupp.sum_congr fun ab _ => ?_
      split_ifs
      · ext k
        simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
          Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        split_ifs <;> ring
      · simp
    · intro ab
      split_ifs <;> simp

private lemma coeff_coeffY (j : ℤ) (p : L2) (i : ℤ) :
    (coeffY j p).coeff i = p.coeff (i, j) := by
  change (p.coeff.sum fun ab c => if ab.2 = j then AddMonoidAlgebra.single ab.1 c else 0).coeff i =
    p.coeff (i, j)
  rw [AddMonoidAlgebra.coeff_finsuppSum, Finsupp.sum_apply]
  by_cases hp : (i, j) ∈ p.coeff.support
  · rw [Finsupp.sum_eq_single (i, j)]
    · simp only [↓reduceIte, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    · intro ab _ hne
      split_ifs with h2
      · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h1
        · exfalso
          exact hne (Prod.ext h1 h2)
        · rfl
      · simp
    · intro _
      simp
  · change (∑ ab ∈ p.coeff.support,
        (if ab.2 = j then AddMonoidAlgebra.single ab.1 (p.coeff ab) else 0).coeff i) = p.coeff (i, j)
    rw [Finsupp.notMem_support_iff.mp hp, Finset.sum_eq_zero]
    intro ab hab
    split_ifs with h2
    · simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h1
      · exfalso
        apply hp
        have heq : ab = (i, j) := Prod.ext h1 h2
        rwa [← heq]
      · rfl
    · simp

private lemma coeffY_mul_lxy_zero (j k : ℤ) (p : L2) :
    coeffY j (p * lxy 0 k) = coeffY (j - k) p := by
  rw [← AddMonoidAlgebra.coeff_inj]
  ext i
  rw [coeff_coeffY, coeff_coeffY]
  unfold lxy
  rw [show (i, j) = (i, j - k) + (0, k) from
      Prod.ext (by rw [Prod.fst_add]; dsimp only; omega) (by rw [Prod.snd_add]; dsimp only; omega),
    AddMonoidAlgebra.coeff_mul_single_add, mul_one]

private lemma coeffY_embedL_mul (j : ℤ) (a : L1) (p : L2) :
    coeffY j (embedL a * p) = a * coeffY j p := by
  rw [← AddMonoidAlgebra.coeff_inj]
  ext i
  rw [coeff_coeffY, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
  have h1 : (embedL a).coeff = a.coeff.mapDomain (AddMonoidHom.inl ℤ ℤ) := rfl
  rw [h1, Finsupp.sum_mapDomain_index]
  · simp only [AddMonoidHom.inl_apply]
    trans (a.coeff.sum fun m₁ r₁ => p.coeff.sum fun m₂ r₂ =>
        if m₂.2 = j then (if m₁ + m₂.1 = i then r₁ * r₂ else 0) else 0)
    · refine Finsupp.sum_congr fun m₁ _ => Finsupp.sum_congr fun m₂ _ => ?_
      by_cases hm2 : m₂.2 = j
      · simp [hm2, Prod.ext_iff]
      · simp [hm2, Prod.ext_iff]
    · refine Finsupp.sum_congr fun m₁ _ => ?_
      change _ = (coeffY j p).coeff.sum fun m₂ r₂ => if m₁ + m₂ = i then a.coeff m₁ * r₂ else 0
      let g : ℤ → ℚ → ℚ := fun m₂ r₂ => if m₁ + m₂ = i then a.coeff m₁ * r₂ else 0
      have hg : ∀ (m₂ : ℤ × ℤ) (r₂ : ℚ),
          (if m₂.2 = j then if m₁ + m₂.1 = i then a.coeff m₁ * r₂ else 0 else 0) =
            g m₂.1 (if m₂.2 = j then r₂ else 0) := by
        intro m₂ r₂
        dsimp [g]
        split_ifs <;> simp
      simp_rw [hg]
      have hcoef : (coeffY j p).coeff = p.coeff.sum fun ab c =>
          if ab.2 = j then Finsupp.single ab.1 c else 0 := by
        ext k
        rw [coeff_coeffY, Finsupp.sum_apply]
        by_cases hmem : (k, j) ∈ p.coeff.support
        · rw [Finsupp.sum_eq_single (k, j)]
          · simp
          · intro ab _ hne
            split_ifs with h2
            · simp only [Finsupp.single_apply]
              split_ifs with h1
              · exact (hne (Prod.ext h1 h2)).elim
              · rfl
            · rfl
          · intro _
            simp
        · symm
          change (∑ ab ∈ p.coeff.support,
              (if ab.2 = j then Finsupp.single ab.1 (p.coeff ab) else 0) k) = p.coeff (k, j)
          rw [Finsupp.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
          intro ab hab
          split_ifs with h2
          · simp only [Finsupp.single_apply]
            split_ifs with h1
            · exfalso
              have heq : ab = (k, j) := Prod.ext h1 h2
              exact hmem (heq ▸ hab)
            · rfl
          · rfl
      rw [hcoef, Finsupp.sum_sum_index]
      · refine Finsupp.sum_congr fun ab _ => ?_
        split_ifs with h2
        · rw [Finsupp.sum_single_index (by simp)]
        · simp [g]
      · intro k
        simp
      · intro k c₁ c₂
        simp only [mul_add]
        split_ifs <;> ring
  · intro _
    unfold Finsupp.sum
    exact Finset.sum_eq_zero fun _ _ => by simp
  · intro b m₁ m₂
    have hi : ∀ (m : ℤ × ℤ) (r₂ : ℚ),
        (if b + m = (i, j) then (m₁ + m₂) * r₂ else 0) =
          (if b + m = (i, j) then m₁ * r₂ else 0) +
          (if b + m = (i, j) then m₂ * r₂ else 0) := by
      intro m r₂
      split_ifs <;> ring
    unfold Finsupp.sum
    simp_rw [hi]
    exact Finset.sum_add_distrib

private def coeffYT (j : ℤ) : L2⟦X⟧ →ₗ[ℚ] L1⟦X⟧ where
  toFun f := PowerSeries.mk fun n => coeffY j (coeff n f)
  map_add' f g := by ext n; simp
  map_smul' r f := by ext n; simp

@[simp]
private lemma coeff_coeffYT (j : ℤ) (f : L2⟦X⟧) (n : ℕ) :
    coeff n (coeffYT j f) = coeffY j (coeff n f) := by
  show coeff n (PowerSeries.mk fun n => coeffY j (coeff n f)) = coeffY j (coeff n f)
  exact coeff_mk _ _

private lemma coeffYT_mul_C_lxy_zero (j k : ℤ) (f : L2⟦X⟧) :
    coeffYT j (f * PowerSeries.C (lxy 0 k)) = coeffYT (j - k) f := by
  ext n
  simp [coeffY_mul_lxy_zero]

private lemma coeffYT_map_embedL_mul (j : ℤ) (A : L1⟦X⟧) (f : L2⟦X⟧) :
    coeffYT j (PowerSeries.map embedL A * f) = A * coeffYT j f := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_coeffYT, coeff_mul, coeff_map]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeffY_embedL_mul]

/-! ### Section 3: Kernel equation, half-orbit sum, and diagonal extraction -/

private def qPoly (n : ℕ) : L2 :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    AddMonoidAlgebra.single ((i : ℤ), (j : ℤ)) (walkCount n i j : ℚ)

private def q0Poly (n : ℕ) : L1 :=
  ∑ i ∈ Finset.range (n + 1), AddMonoidAlgebra.single (i : ℤ) (walkCount n i 0 : ℚ)

private def qdPoly (n : ℕ) : L1 :=
  ∑ i ∈ Finset.range (n + 1), AddMonoidAlgebra.single (i : ℤ) (walkCount n i i : ℚ)

private lemma coeff_qPoly (n : ℕ) (x y : ℤ) :
    (qPoly n).coeff (x, y) = (walkCount n x y : ℚ) := by
  unfold qPoly
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases h : 0 ≤ x ∧ x ≤ n ∧ 0 ≤ y ∧ y ≤ n
  · have hx : x.toNat ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    have hy : y.toNat ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single x.toNat, Finset.sum_eq_single y.toNat]
    · simp [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]
    · intro j _ hj
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        have h2 := congrArg Prod.snd heq
        simp only at h2
        omega
      · rfl
    · intro hnot
      exact (hnot hy).elim
    · intro i _ hi
      rw [Finset.sum_eq_zero]
      intro j _
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        have h1 := congrArg Prod.fst heq
        simp only at h1
        omega
      · rfl
    · intro hnot
      exact (hnot hx).elim
  · rw [Finset.sum_eq_zero]
    · by_cases hneg : x < 0 ∨ y < 0
      · simp [walkCount_eq_zero_of_lt_zero hneg]
      · have hgt : (n : ℤ) < x ∨ (n : ℤ) < y := by omega
        simp [walkCount_eq_zero_of_gt hgt]
    · intro i hi
      rw [Finset.sum_eq_zero]
      intro j hj
      rw [Finset.mem_range] at hi hj
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        simp only at h1 h2
        omega
      · rfl

private lemma coeff_q0Poly (n : ℕ) (x : ℤ) :
    (q0Poly n).coeff x = (walkCount n x 0 : ℚ) := by
  unfold q0Poly
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases h : 0 ≤ x ∧ x ≤ n
  · have hx : x.toNat ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single x.toNat]
    · simp [Int.toNat_of_nonneg h.1]
    · intro i _ hi
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso; omega
      · rfl
    · intro hnot
      exact (hnot hx).elim
  · rw [Finset.sum_eq_zero]
    · by_cases hneg : x < 0
      · simp [walkCount_eq_zero_of_lt_zero (Or.inl hneg)]
      · have hgt : (n : ℤ) < x := by omega
        simp [walkCount_eq_zero_of_gt (Or.inl hgt)]
    · intro i hi
      rw [Finset.mem_range] at hi
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso; omega
      · rfl

private lemma coeff_qdPoly (n : ℕ) (x : ℤ) :
    (qdPoly n).coeff x = (walkCount n x x : ℚ) := by
  unfold qdPoly
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases h : 0 ≤ x ∧ x ≤ n
  · have hx : x.toNat ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single x.toNat]
    · simp [Int.toNat_of_nonneg h.1]
    · intro i _ hi
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso; omega
      · rfl
    · intro hnot
      exact (hnot hx).elim
  · rw [Finset.sum_eq_zero]
    · by_cases hneg : x < 0
      · simp [walkCount_eq_zero_of_lt_zero (Or.inl hneg)]
      · have hgt : (n : ℤ) < x := by omega
        simp [walkCount_eq_zero_of_gt (Or.inl hgt)]
    · intro i hi
      rw [Finset.mem_range] at hi
      simp only [Finsupp.single_apply]
      split_ifs with heq
      · exfalso; omega
      · rfl

private def Q_ser : L2⟦X⟧ := PowerSeries.mk qPoly
private def Q0_ser : L1⟦X⟧ := PowerSeries.mk q0Poly
private def Q00_ser : ℚ⟦X⟧ := PowerSeries.mk fun n => (walkCount n 0 0 : ℚ)
private def Qd_ser : L1⟦X⟧ := PowerSeries.mk qdPoly

private def stepS : L2 :=
  lxy (-1) (-1) + lxy (-1) 0 + lxy 0 (-1) + lxy 0 1 + lxy 1 0 + lxy 1 1

private def K_ser : L2⟦X⟧ := 1 - PowerSeries.C stepS * X

private lemma stepS_eq_sum :
    stepS = ∑ d ∈ OMA.S_oeis_a151323.steps, lxy d.1 d.2 := by
  unfold stepS OMA.S_oeis_a151323.steps
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma coeff_stepS_mul_qPoly (n : ℕ) (x y : ℤ) :
    (stepS * qPoly n).coeff (x, y) =
      ∑ d ∈ OMA.S_oeis_a151323.steps, (walkCount n (x - d.1) (y - d.2) : ℚ) := by
  rw [stepS_eq_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (lxy d.1 d.2 * qPoly n).coeff (x, y) = _
  unfold lxy
  rw [show (x, y) = (d.1, d.2) + (x - d.1, y - d.2) from
      Prod.ext (by rw [Prod.fst_add]; dsimp only; omega) (by rw [Prod.snd_add]; dsimp only; omega),
    AddMonoidAlgebra.coeff_single_mul_add, one_mul, coeff_qPoly]

private lemma qPoly_zero : qPoly 0 = 1 := by
  rw [← AddMonoidAlgebra.coeff_inj]
  ext ⟨x, y⟩
  rw [coeff_qPoly, walkCount_zero]
  change _ = (AddMonoidAlgebra.single (0, 0) (1 : ℚ)).coeff (x, y)
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    rfl
  · have hxy' : ¬((0 : ℤ), (0 : ℤ)) = (x, y) := fun h => by
      have hp := Prod.ext_iff.mp h
      exact hxy ⟨hp.1.symm, hp.2.symm⟩
    simp [hxy, hxy']

private lemma eval11_qPoly (n : ℕ) : eval11 (qPoly n) = (OMA.S_oeis_a151323.a n : ℚ) := by
  rw [a_eq_sum_walkCount]
  unfold qPoly
  simp only [map_sum, eval11_single, Nat.cast_sum]

private lemma eval1_q0Poly (n : ℕ) :
    eval1 (q0Poly n) = ∑ i ∈ Finset.range (n + 1), (walkCount n i 0 : ℚ) := by
  unfold q0Poly
  simp only [map_sum, eval1_single]

private lemma kernel_eq :
    K_ser * (PowerSeries.C (lxy 1 1) * Q_ser) =
      PowerSeries.C (lxy 1 1) -
        PowerSeries.C (1 + lxy 1 0) * X * PowerSeries.map embedL Q0_ser -
        PowerSeries.C (1 + lxy 0 1) * X * PowerSeries.map embedY Q0_ser +
        X * PowerSeries.map (algebraMap ℚ L2) Q00_ser := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [K_ser, Q_ser, qPoly_zero]
  | succ n =>
    unfold K_ser
    rw [sub_mul, one_mul, map_sub, map_add, map_sub, map_sub,
      show PowerSeries.C stepS * X * (PowerSeries.C (lxy 1 1) * Q_ser) =
        X * (PowerSeries.C stepS * (PowerSeries.C (lxy 1 1) * Q_ser)) by ring,
      show PowerSeries.C (1 + lxy 1 0) * X * PowerSeries.map embedL Q0_ser =
        X * (PowerSeries.C (1 + lxy 1 0) * PowerSeries.map embedL Q0_ser) by ring,
      show PowerSeries.C (1 + lxy 0 1) * X * PowerSeries.map embedY Q0_ser =
        X * (PowerSeries.C (1 + lxy 0 1) * PowerSeries.map embedY Q0_ser) by ring]
    simp only [coeff_succ_X_mul, coeff_C_mul, coeff_map,
      PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, zero_sub]
    rw [← AddMonoidAlgebra.coeff_inj]
    ext ⟨a, b⟩
    have hcoeff_C_mul : ∀ (c : L2) (p : L2), (c * p).coeff (a, b) = _ := fun c p => rfl
    have h11 : ∀ p : L2, (lxy 1 1 * p).coeff (a, b) = p.coeff (a - 1, b - 1) := by
      intro p
      unfold lxy
      rw [show (a, b) = (1, 1) + (a - 1, b - 1) from
          Prod.ext (by rw [Prod.fst_add]; dsimp only; omega)
            (by rw [Prod.snd_add]; dsimp only; omega),
        AddMonoidAlgebra.coeff_single_mul_add, one_mul]
    have h1x : ∀ q : L1, ((1 + lxy 1 0) * embedL q).coeff (a, b) =
        if b = 0 then q.coeff a + q.coeff (a - 1) else 0 := by
      intro q
      rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have hinl : Function.Injective (AddMonoidHom.inl ℤ ℤ) :=
        fun x₁ x₂ h => congrArg Prod.fst h
      have ha1 : (embedL q).coeff (a, b) = if b = 0 then q.coeff a else 0 := by
        unfold embedL
        change (q.coeff.mapDomain (AddMonoidHom.inl ℤ ℤ)) (a, b) = _
        split_ifs with hb
        · subst hb
          change (q.coeff.mapDomain (AddMonoidHom.inl ℤ ℤ)) (AddMonoidHom.inl ℤ ℤ a) = q.coeff a
          rw [Finsupp.mapDomain_apply hinl]
        · rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨x, hx⟩
          have := congrArg Prod.snd hx
          simp at this
          exact hb this.symm
      have ha2 : (lxy 1 0 * embedL q).coeff (a, b) = if b = 0 then q.coeff (a - 1) else 0 := by
        unfold lxy
        rw [show (a, b) = (1, 0) + (a - 1, b) from
            Prod.ext (by rw [Prod.fst_add]; dsimp only; omega)
              (by rw [Prod.snd_add]; dsimp only; omega),
          AddMonoidAlgebra.coeff_single_mul_add, one_mul]
        unfold embedL
        change (q.coeff.mapDomain (AddMonoidHom.inl ℤ ℤ)) (a - 1, b) = _
        split_ifs with hb
        · subst hb
          change (q.coeff.mapDomain (AddMonoidHom.inl ℤ ℤ))
            (AddMonoidHom.inl ℤ ℤ (a - 1)) = q.coeff (a - 1)
          rw [Finsupp.mapDomain_apply hinl]
        · rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨x, hx⟩
          have := congrArg Prod.snd hx
          simp at this
          exact hb this.symm
      rw [ha1, ha2]
      split_ifs <;> simp
    have h1y : ∀ q : L1, ((1 + lxy 0 1) * embedY q).coeff (a, b) =
        if a = 0 then q.coeff b + q.coeff (b - 1) else 0 := by
      intro q
      rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have hinr : Function.Injective (AddMonoidHom.inr ℤ ℤ) :=
        fun y₁ y₂ h => congrArg Prod.snd h
      have hb1 : (embedY q).coeff (a, b) = if a = 0 then q.coeff b else 0 := by
        unfold embedY
        change (q.coeff.mapDomain (AddMonoidHom.inr ℤ ℤ)) (a, b) = _
        split_ifs with ha
        · subst ha
          change (q.coeff.mapDomain (AddMonoidHom.inr ℤ ℤ)) (AddMonoidHom.inr ℤ ℤ b) = q.coeff b
          rw [Finsupp.mapDomain_apply hinr]
        · rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨y, hy⟩
          have := congrArg Prod.fst hy
          simp at this
          exact ha this.symm
      have hb2 : (lxy 0 1 * embedY q).coeff (a, b) = if a = 0 then q.coeff (b - 1) else 0 := by
        unfold lxy
        rw [show (a, b) = (0, 1) + (a, b - 1) from
            Prod.ext (by rw [Prod.fst_add]; dsimp only; omega)
              (by rw [Prod.snd_add]; dsimp only; omega),
          AddMonoidAlgebra.coeff_single_mul_add, one_mul]
        unfold embedY
        change (q.coeff.mapDomain (AddMonoidHom.inr ℤ ℤ)) (a, b - 1) = _
        split_ifs with ha
        · subst ha
          change (q.coeff.mapDomain (AddMonoidHom.inr ℤ ℤ))
            (AddMonoidHom.inr ℤ ℤ (b - 1)) = q.coeff (b - 1)
          rw [Finsupp.mapDomain_apply hinr]
        · rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨y, hy⟩
          have := congrArg Prod.fst hy
          simp at this
          exact ha this.symm
      rw [hb1, hb2]
      split_ifs <;> simp
    have h00 : (algebraMap ℚ L2 (walkCount n 0 0 : ℚ)).coeff (a, b) =
        if a = 0 ∧ b = 0 then (walkCount n 0 0 : ℚ) else 0 := by
      rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        smul_eq_mul]
      by_cases hxy : a = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := hxy
        rw [Prod.zero_eq_mk, if_pos rfl, mul_one, if_pos ⟨rfl, rfl⟩]
      · have hxy' : ¬((0 : ℤ), (0 : ℤ)) = (a, b) := fun h => by
          have hp := Prod.ext_iff.mp h
          exact hxy ⟨hp.1.symm, hp.2.symm⟩
        rw [Prod.zero_eq_mk, if_neg hxy', mul_zero, if_neg hxy]
    have hmul_assoc : coeff n (PowerSeries.C stepS * (PowerSeries.C (lxy 1 1) * Q_ser)) =
        lxy 1 1 * (stepS * qPoly n) := by
      rw [← mul_assoc, ← map_mul PowerSeries.C, coeff_C_mul, Q_ser, coeff_mk]
      ring
    have hlhs : ((lxy 1 1 * coeff (n + 1) Q_ser) -
        stepS * (lxy 1 1 * coeff n Q_ser)).coeff (a, b) =
        (lxy 1 1 * qPoly (n + 1)).coeff (a, b) - (lxy 1 1 * (stepS * qPoly n)).coeff (a, b) := by
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        show stepS * (lxy 1 1 * coeff n Q_ser) = lxy 1 1 * (stepS * qPoly n) by
          rw [Q_ser, coeff_mk]; ring,
        Q_ser, coeff_mk]
    have hrhs_c : (-((1 + lxy 1 0) * embedL (coeff n Q0_ser)) -
        (1 + lxy 0 1) * embedY (coeff n Q0_ser) +
        algebraMap ℚ L2 (coeff n Q00_ser)).coeff (a, b) =
        -(if b = 0 then (walkCount n a 0 : ℚ) + walkCount n (a - 1) 0 else 0) -
        (if a = 0 then (walkCount n b 0 : ℚ) + walkCount n (b - 1) 0 else 0) +
        (if a = 0 ∧ b = 0 then (walkCount n 0 0 : ℚ) else 0) := by
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_neg, Finsupp.add_apply, Finsupp.sub_apply,
        Finsupp.neg_apply]
      rw [h1x, h1y, show coeff n Q0_ser = q0Poly n from coeff_mk _ _,
        show coeff n Q00_ser = (walkCount n 0 0 : ℚ) from coeff_mk _ _,
        coeff_q0Poly, coeff_q0Poly, coeff_q0Poly, coeff_q0Poly, h00]
    -- Match the full goal after simplifying LHS and RHS coeff
    have hmain : (lxy 1 1 * qPoly (n + 1)).coeff (a, b) - (lxy 1 1 * (stepS * qPoly n)).coeff (a, b) =
        -(if b = 0 then (walkCount n a 0 : ℚ) + walkCount n (a - 1) 0 else 0) -
        (if a = 0 then (walkCount n b 0 : ℚ) + walkCount n (b - 1) 0 else 0) +
        (if a = 0 ∧ b = 0 then (walkCount n 0 0 : ℚ) else 0) := by
      rw [h11, h11, coeff_qPoly, coeff_stepS_mul_qPoly]
      rcases lt_trichotomy (a - 1) 0 with ha_neg | ha0 | ha_pos <;>
        rcases lt_trichotomy (b - 1) 0 with hb_neg | hb0 | hb_pos
      · -- a - 1 < 0, b - 1 < 0
        rw [walkCount_eq_zero_of_lt_zero (Or.inl ha_neg)]
        by_cases ha_eq : a = 0 <;> by_cases hb_eq : b = 0
        · subst ha_eq hb_eq
          simp only [zero_sub, ↓reduceIte, and_self]
          have hsum_00 : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (-1 - d.1) (-1 - d.2) : ℚ) = (walkCount n 0 0 : ℚ) := by
            rw [Finset.sum_eq_single (-1, -1)]
            · norm_num
            · intro d hd hne
              by_cases hneg : -1 - d.1 < 0 ∨ -1 - d.2 < 0
              · simp [walkCount_eq_zero_of_lt_zero hneg]
              · simp only [OMA.S_oeis_a151323.steps, Finset.mem_insert, Finset.mem_singleton] at hd
                rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
                · exact (hne rfl).elim
                · exfalso; omega
                · exfalso; omega
                · exfalso; omega
                · exfalso; omega
                · exfalso; omega
            · intro hnot; exact (hnot (by simp [OMA.S_oeis_a151323.steps])).elim
          rw [hsum_00, walkCount_eq_zero_of_lt_zero (Or.inl (by decide : (-1 : ℤ) < 0))]
          norm_num
        · have : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (a - 1 - d.1) (b - 1 - d.2) : ℚ) = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have hbd := steps_bounds hd
            rw [walkCount_eq_zero_of_lt_zero (Or.inr (by omega))]
            simp
          rw [this]
          have hb_lt : b < 0 := by omega
          simp [ha_eq, hb_eq, walkCount_eq_zero_of_lt_zero (Or.inl hb_lt),
            walkCount_eq_zero_of_lt_zero (Or.inl hb_neg)]
        · have : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (a - 1 - d.1) (b - 1 - d.2) : ℚ) = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have hbd := steps_bounds hd
            rw [walkCount_eq_zero_of_lt_zero (Or.inl (by omega))]
            simp
          rw [this]
          have ha_lt : a < 0 := by omega
          simp [ha_eq, hb_eq, walkCount_eq_zero_of_lt_zero (Or.inl ha_lt),
            walkCount_eq_zero_of_lt_zero (Or.inl ha_neg)]
        · have : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (a - 1 - d.1) (b - 1 - d.2) : ℚ) = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have hbd := steps_bounds hd
            rw [walkCount_eq_zero_of_lt_zero (Or.inl (by omega))]
            simp
          rw [this]
          simp [ha_eq, hb_eq]
      · -- a - 1 < 0, b - 1 = 0 (so b = 1)
        have hb1 : b = 1 := by omega
        subst hb1
        rw [walkCount_eq_zero_of_lt_zero (Or.inl ha_neg)]
        by_cases ha_eq : a = 0
        · subst ha_eq
          have hsum_01 : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (0 - 1 - d.1) (1 - 1 - d.2) : ℚ) =
              (walkCount n 1 0 : ℚ) + walkCount n 0 0 := by
            have hsum_01' : ∑ d ∈ OMA.S_oeis_a151323.steps,
                (walkCount n (-1 - d.1) (0 - d.2) : ℚ) =
                (walkCount n 0 1 : ℚ) + walkCount n 0 0 := by
              unfold OMA.S_oeis_a151323.steps
              rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                Finset.sum_insert (by decide), Finset.sum_singleton]
              simp [walkCount_eq_zero_of_lt_zero]
            simpa [walkCount_symm n 1 0] using hsum_01'
          rw [hsum_01]
          simp
        · have : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (a - 1 - d.1) (1 - 1 - d.2) : ℚ) = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have hbd := steps_bounds hd
            rw [walkCount_eq_zero_of_lt_zero (Or.inl (by omega))]
            simp
          rw [this]
          simp [ha_eq]
      · -- a - 1 < 0, b - 1 > 0
        rw [walkCount_eq_zero_of_lt_zero (Or.inl ha_neg)]
        by_cases ha_eq : a = 0
        · subst ha_eq
          have hsum_0b : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (0 - 1 - d.1) (b - 1 - d.2) : ℚ) =
              (walkCount n b 0 : ℚ) + walkCount n (b - 1) 0 := by
            unfold OMA.S_oeis_a151323.steps
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_singleton]
            simp [walkCount_eq_zero_of_lt_zero, walkCount_symm n b 0, walkCount_symm n (b - 1) 0]
          rw [hsum_0b]
          simp [show b ≠ 0 by omega]
        · have : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (a - 1 - d.1) (b - 1 - d.2) : ℚ) = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have hbd := steps_bounds hd
            rw [walkCount_eq_zero_of_lt_zero (Or.inl (by omega))]
            simp
          rw [this]
          simp [ha_eq, show b ≠ 0 by omega]
      · -- a - 1 = 0, b - 1 < 0
        have ha1 : a = 1 := by omega
        subst ha1
        rw [walkCount_eq_zero_of_lt_zero (Or.inr hb_neg)]
        by_cases hb_eq : b = 0
        · subst hb_eq
          have hsum_10 : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (1 - 1 - d.1) (0 - 1 - d.2) : ℚ) =
              (walkCount n 1 0 : ℚ) + walkCount n 0 0 := by
            unfold OMA.S_oeis_a151323.steps
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_singleton]
            simp [walkCount_eq_zero_of_lt_zero]
          rw [hsum_10]
          simp
        · have : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (1 - 1 - d.1) (b - 1 - d.2) : ℚ) = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have hbd := steps_bounds hd
            rw [walkCount_eq_zero_of_lt_zero (Or.inr (by omega))]
            simp
          rw [this]
          simp [hb_eq]
      · -- a - 1 = 0, b - 1 = 0
        have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        subst ha1 hb1
        rw [sub_self, walkCount_succ n (le_refl 0) (le_refl 0)]
        simp
      · -- a - 1 = 0, b - 1 > 0
        have ha1 : a = 1 := by omega
        subst ha1
        rw [sub_self, walkCount_succ n (le_refl 0) (le_of_lt hb_pos)]
        simp [show b ≠ 0 by omega]
      · -- a - 1 > 0, b - 1 < 0
        rw [walkCount_eq_zero_of_lt_zero (Or.inr hb_neg)]
        by_cases hb_eq : b = 0
        · subst hb_eq
          have hsum_a0 : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (a - 1 - d.1) (0 - 1 - d.2) : ℚ) =
              (walkCount n a 0 : ℚ) + walkCount n (a - 1) 0 := by
            unfold OMA.S_oeis_a151323.steps
            rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_singleton]
            simp [walkCount_eq_zero_of_lt_zero]
          rw [hsum_a0]
          simp [show a ≠ 0 by omega]
        · have : ∑ d ∈ OMA.S_oeis_a151323.steps,
              (walkCount n (a - 1 - d.1) (b - 1 - d.2) : ℚ) = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have hbd := steps_bounds hd
            rw [walkCount_eq_zero_of_lt_zero (Or.inr (by omega))]
            simp
          rw [this]
          simp [hb_eq, show a ≠ 0 by omega]
      · -- a - 1 > 0, b - 1 = 0
        have hb1 : b = 1 := by omega
        subst hb1
        rw [sub_self, walkCount_succ n (le_of_lt ha_pos) (le_refl 0)]
        simp [show a ≠ 0 by omega]
      · -- a - 1 > 0, b - 1 > 0
        rw [walkCount_succ n (le_of_lt ha_pos) (le_of_lt hb_pos)]
        simp [show a ≠ 0 by omega, show b ≠ 0 by omega]
    -- Connect hlhs, hrhs_c, and hmain
    have hgoal : (lxy 1 1 * coeff (n + 1) Q_ser - stepS * (lxy 1 1 * coeff n Q_ser)).coeff (a, b) =
        (-((1 + lxy 1 0) * embedL (coeff n Q0_ser)) -
        (1 + lxy 0 1) * embedY (coeff n Q0_ser) +
        algebraMap ℚ L2 (coeff n Q00_ser)).coeff (a, b) := by
      rw [hlhs, hrhs_c, hmain]
    exact hgoal

private lemma phi2_stepS : phi2 stepS = stepS := by
  unfold stepS
  simp only [map_add, phi2_lxy]
  ring

private lemma psi2_stepS : psi2 stepS = stepS := by
  unfold stepS
  simp only [map_add, psi2_lxy]
  ring

private lemma phi2_K_ser : PowerSeries.map phi2 K_ser = K_ser := by
  unfold K_ser
  simp [phi2_stepS]

private lemma psi2_K_ser : PowerSeries.map psi2 K_ser = K_ser := by
  unfold K_ser
  simp [psi2_stepS]

private lemma map_map_eq {A B C : Type*} [Semiring A] [Semiring B] [Semiring C]
    (g : B →+* C) (f : A →+* B) (x : A⟦X⟧) :
    PowerSeries.map g (PowerSeries.map f x) = PowerSeries.map (g.comp f) x := rfl

private lemma half_orbit_eq :
    K_ser * (PowerSeries.C (lxy 1 1) * Q_ser -
        PowerSeries.C (lxy (-1) 0) * PowerSeries.map phi2 Q_ser +
        PowerSeries.C (lxy 0 (-1)) * PowerSeries.map psi2 Q_ser) =
      PowerSeries.C (lxy 1 1 - lxy (-1) 0 + lxy 0 (-1)) -
        2 * PowerSeries.C (1 + lxy 1 0) * X * PowerSeries.map embedL Q0_ser +
        X * PowerSeries.map (algebraMap ℚ L2) Q00_ser := by
  have h1 := kernel_eq
  have h2 := congrArg (PowerSeries.map phi2) kernel_eq
  have h3 := congrArg (PowerSeries.map psi2) kernel_eq
  simp only [map_mul, map_sub, map_add, PowerSeries.map_C, PowerSeries.map_X,
    phi2_K_ser, psi2_K_ser, phi2_lxy, psi2_lxy, map_map_eq,
    phi2_comp_embedL, phi2_comp_embedY, psi2_comp_embedY] at h2 h3
  have hz : (1 - 1 : ℤ) = 0 := rfl
  have h01 : (0 - 1 : ℤ) = -1 := by norm_num
  have hm0 : (-0 : ℤ) = 0 := rfl
  have h10 : (1 - 0 : ℤ) = 1 := rfl
  have hphi1 : phi2 1 = 1 := map_one _
  have hpsi1 : psi2 1 = 1 := map_one _
  rw [hz, h01, hm0, h10] at h2 h3
  rw [hphi1] at h2
  rw [hpsi1] at h3
  have hcomb : K_ser * (PowerSeries.C (lxy 1 1) * Q_ser -
        PowerSeries.C (lxy (-1) 0) * PowerSeries.map phi2 Q_ser +
        PowerSeries.C (lxy 0 (-1)) * PowerSeries.map psi2 Q_ser) =
      K_ser * (PowerSeries.C (lxy 1 1) * Q_ser) -
        K_ser * (PowerSeries.C (lxy (-1) 0) * PowerSeries.map phi2 Q_ser) +
        K_ser * (PowerSeries.C (lxy 0 (-1)) * PowerSeries.map psi2 Q_ser) := by ring
  have halg_phi : phi2.comp (algebraMap ℚ L2) = algebraMap ℚ L2 := by
    apply RingHom.ext; intro r
    change phi2 (AddMonoidAlgebra.single (0, 0) r) = AddMonoidAlgebra.single (0, 0) r
    unfold phi2
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      ← Prod.zero_eq_mk, map_zero]
  have halg_psi : psi2.comp (algebraMap ℚ L2) = algebraMap ℚ L2 := by
    apply RingHom.ext; intro r
    change psi2 (AddMonoidAlgebra.single (0, 0) r) = AddMonoidAlgebra.single (0, 0) r
    unfold psi2
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      ← Prod.zero_eq_mk, map_zero]
  rw [halg_phi] at h2
  rw [halg_psi] at h3
  rw [hcomb, h1, h2, h3]
  simp only [map_add, map_sub]
  ring

private lemma coeffYT_half_orbit_lhs :
    coeffYT 0 (PowerSeries.C (lxy 1 1) * Q_ser -
        PowerSeries.C (lxy (-1) 0) * PowerSeries.map phi2 Q_ser +
        PowerSeries.C (lxy 0 (-1)) * PowerSeries.map psi2 Q_ser) =
      -(PowerSeries.C (lx (-1)) * PowerSeries.map invX Qd_ser) := by
  apply PowerSeries.ext
  intro n
  rw [← AddMonoidAlgebra.coeff_inj]
  ext i
  simp only [map_add, map_sub, map_neg, coeff_coeffYT, coeff_C_mul, coeff_map]
  rw [show coeff n Q_ser = qPoly n from coeff_mk _ _,
    show coeff n Qd_ser = qdPoly n from coeff_mk _ _]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
    Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply]
  have hterm1 : (coeffY 0 (lxy 1 1 * qPoly n)).coeff i = 0 := by
    rw [coeff_coeffY]
    unfold lxy
    rw [show (i, (0 : ℤ)) = (1, 1) + (i - 1, -1) from
        Prod.ext (by rw [Prod.fst_add]; dsimp only; omega)
          (by rw [Prod.snd_add]; dsimp only; omega),
      AddMonoidAlgebra.coeff_single_mul_add, one_mul, coeff_qPoly,
      walkCount_eq_zero_of_lt_zero (Or.inr (by omega : (-1 : ℤ) < 0))]
    simp
  have hterm3 : (coeffY 0 (lxy 0 (-1) * psi2 (qPoly n))).coeff i = 0 := by
    rw [coeff_coeffY]
    unfold lxy
    rw [show (i, (0 : ℤ)) = (0, -1) + (i, 1) from
        Prod.ext (by rw [Prod.fst_add]; dsimp only; omega)
          (by rw [Prod.snd_add]; dsimp only; omega),
      AddMonoidAlgebra.coeff_single_mul_add, one_mul, coeff_psi2, coeff_qPoly,
      walkCount_eq_zero_of_lt_zero (Or.inl (by omega : (-1 : ℤ) < 0))]
    simp
  have hterm2 : (coeffY 0 (lxy (-1) 0 * phi2 (qPoly n))).coeff i =
      (lx (-1) * invX (qdPoly n)).coeff i := by
    trans (walkCount n (-(i + 1)) (-(i + 1)) : ℚ)
    · rw [coeff_coeffY]
      unfold lxy
      rw [show (i, (0 : ℤ)) = (-1, 0) + (i + 1, 0) from
          Prod.ext (by rw [Prod.fst_add]; dsimp only; omega)
            (by rw [Prod.snd_add]; dsimp only; omega),
        AddMonoidAlgebra.coeff_single_mul_add, one_mul, coeff_phi2, coeff_qPoly, zero_sub]
    · symm
      unfold lx
      rw [show i = (-1 : ℤ) + (i + 1) from by omega,
        AddMonoidAlgebra.coeff_single_mul_add, one_mul, coeff_invX, coeff_qdPoly,
        show -(-1 + (i + 1) + 1) = -(i + 1) from by ring]
  rw [hterm1, hterm2, hterm3]
  ring

/-! ### Section 4: Exponential / square root power series, kernel factorization, and canonical factorization -/

private lemma constantCoeff_subst_of_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : R⟦X⟧} {g : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff (subst f g) = algebraMap ℚ R (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  rw [finsum_eq_single _ 0]
  · rw [pow_zero, coeff_zero_one, Algebra.algebraMap_eq_smul_one, coeff_zero_eq_constantCoeff]
  · intro d hd
    have hc : coeff 0 (f ^ d) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, hf, zero_pow hd]
    simp [hc]

private lemma subst_exp_neg_mul_subst_exp (f : ℚ⟦X⟧) (hf : constantCoeff f = 0) :
    subst f (PowerSeries.exp ℚ) * subst (-f) (PowerSeries.exp ℚ) = 1 := by
  have hsf : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have hnf : constantCoeff (-f) = 0 := by simp [hf]
  have hsnf : HasSubst (-f) := HasSubst.of_constantCoeff_zero' hnf
  refine derivative.ext ?_ ?_
  · rw [Derivation.leibniz, derivative_subst hsf, derivative_subst hsnf,
      derivative_exp ℚ, (derivative ℚ).map_neg, derivative_one]
    simp only [smul_eq_mul]
    ring
  · simp [map_mul, constantCoeff_subst_of_zero hf, constantCoeff_subst_of_zero hnf]

private lemma subst_exp_add (f g : ℚ⟦X⟧) (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    subst (f + g) (PowerSeries.exp ℚ) =
      subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ) := by
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hnf : constantCoeff (-f) = 0 := by simp [hf]
  have hng : constantCoeff (-g) = 0 := by simp [hg]
  have hsfg : HasSubst (f + g) := HasSubst.of_constantCoeff_zero' hfg
  have hsnf : HasSubst (-f) := HasSubst.of_constantCoeff_zero' hnf
  have hsng : HasSubst (-g) := HasSubst.of_constantCoeff_zero' hng
  have h1 : subst (f + g) (PowerSeries.exp ℚ) *
      (subst (-f) (PowerSeries.exp ℚ) * subst (-g) (PowerSeries.exp ℚ)) = 1 := by
    refine derivative.ext ?_ ?_
    · simp only [Derivation.leibniz, derivative_subst hsfg, derivative_subst hsnf,
        derivative_subst hsng, derivative_exp ℚ, (derivative ℚ).map_add,
        (derivative ℚ).map_neg, derivative_one, smul_eq_mul]
      ring
    · simp [map_mul, constantCoeff_subst_of_zero hfg, constantCoeff_subst_of_zero hnf,
        constantCoeff_subst_of_zero hng]
  have hinvf : subst (-f) (PowerSeries.exp ℚ) * subst f (PowerSeries.exp ℚ) = 1 := by
    rw [mul_comm]
    exact subst_exp_neg_mul_subst_exp f hf
  have hinvg : subst (-g) (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ) = 1 := by
    rw [mul_comm]
    exact subst_exp_neg_mul_subst_exp g hg
  calc
    subst (f + g) (PowerSeries.exp ℚ)
        = subst (f + g) (PowerSeries.exp ℚ) *
            ((subst (-f) (PowerSeries.exp ℚ) * subst f (PowerSeries.exp ℚ)) *
              (subst (-g) (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ))) := by
          rw [hinvf, hinvg, mul_one, mul_one]
    _ = subst (f + g) (PowerSeries.exp ℚ) *
          (subst (-f) (PowerSeries.exp ℚ) * subst (-g) (PowerSeries.exp ℚ)) *
          (subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ)) := by ring
    _ = 1 * (subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ)) := by rw [h1]
    _ = subst f (PowerSeries.exp ℚ) * subst g (PowerSeries.exp ℚ) := one_mul _

private lemma one_add_X_mul_deriv_log : (1 + (X : ℚ⟦X⟧)) * d⁄dX ℚ (PowerSeries.log ℚ) = 1 := by
  rw [PowerSeries.deriv_log]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [add_mul, one_mul, map_add, coeff_mk, coeff_succ_X_mul, coeff_mk, coeff_one,
      if_neg (Nat.succ_ne_zero n)]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, pow_succ]
    ring

private lemma subst_log_exp : subst (PowerSeries.log ℚ) (PowerSeries.exp ℚ) = 1 + X := by
  have hlog0 : constantCoeff (PowerSeries.log ℚ) = 0 := PowerSeries.constantCoeff_log
  have hnl0 : constantCoeff (-PowerSeries.log ℚ) = 0 := by simp [hlog0]
  have hsnl : HasSubst (-PowerSeries.log ℚ) := HasSubst.of_constantCoeff_zero' hnl0
  have h1 : subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ) * (1 + X) = 1 := by
    refine derivative.ext ?_ ?_
    · rw [Derivation.leibniz, derivative_subst hsnl, derivative_exp ℚ,
        (derivative ℚ).map_neg, (derivative ℚ).map_add, derivative_one, derivative_X,
        zero_add]
      simp only [smul_eq_mul]
      have hmul : subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ) * 1 +
          (1 + X) * (subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ) *
            -(d⁄dX ℚ (PowerSeries.log ℚ))) =
          subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ) *
            (1 - (1 + X) * d⁄dX ℚ (PowerSeries.log ℚ)) := by ring
      rw [hmul, one_add_X_mul_deriv_log, sub_self, mul_zero]
    · simp [map_mul, constantCoeff_subst_of_zero hnl0]
  have hinv := subst_exp_neg_mul_subst_exp (PowerSeries.log ℚ) hlog0
  calc
    subst (PowerSeries.log ℚ) (PowerSeries.exp ℚ)
        = subst (PowerSeries.log ℚ) (PowerSeries.exp ℚ) *
            (subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ) * (1 + X)) := by
          rw [h1, mul_one]
    _ = (subst (PowerSeries.log ℚ) (PowerSeries.exp ℚ) *
            subst (-PowerSeries.log ℚ) (PowerSeries.exp ℚ)) * (1 + X) := by ring
    _ = 1 + X := by rw [hinv, one_mul]

private def sqrt1p : ℚ⟦X⟧ :=
  subst ((1 / 2 : ℚ) • PowerSeries.log ℚ) (PowerSeries.exp ℚ)

private lemma sqrt1p_sq : sqrt1p ^ 2 = 1 + X := by
  unfold sqrt1p
  rw [sq, ← subst_exp_add _ _ (by simp) (by simp)]
  have hhalf : (1 / 2 : ℚ) • PowerSeries.log ℚ + (1 / 2 : ℚ) • PowerSeries.log ℚ =
      PowerSeries.log ℚ := by
    rw [← add_smul]
    norm_num
  rw [hhalf, subst_log_exp]

private lemma constantCoeff_sqrt1p : constantCoeff sqrt1p = 1 := by
  unfold sqrt1p
  rw [constantCoeff_subst_of_zero (by simp)]
  simp

private def psqrt {R : Type*} [CommRing R] [Algebra ℚ R] (A : R⟦X⟧) : R⟦X⟧ :=
  subst (A - 1) sqrt1p

private lemma constantCoeff_psqrt {R : Type*} [CommRing R] [Algebra ℚ R]
    {A : R⟦X⟧} (hA : constantCoeff A = 1) :
    constantCoeff (psqrt A) = 1 := by
  unfold psqrt
  rw [constantCoeff_subst_of_zero (by simp [hA]), constantCoeff_sqrt1p, map_one]

private lemma psqrt_sq {R : Type*} [CommRing R] [Algebra ℚ R]
    {A : R⟦X⟧} (hA : constantCoeff A = 1) :
    psqrt A ^ 2 = A := by
  have hs : HasSubst (A - 1) := HasSubst.of_constantCoeff_zero' (by simp [hA])
  unfold psqrt
  rw [← subst_pow hs, sqrt1p_sq, ← coe_substAlgHom hs, map_add, map_one,
    coe_substAlgHom hs, subst_X hs]
  ring

private lemma psqrt_unique {R : Type*} [CommRing R] [Algebra ℚ R]
    {A S : R⟦X⟧} (hS_sq : S ^ 2 = A) (hS_cc : constantCoeff S = 1)
    (hA : constantCoeff A = 1) :
    S = psqrt A := by
  have h1 : constantCoeff (S + psqrt A) = 2 := by
    rw [map_add, hS_cc, constantCoeff_psqrt hA]
    norm_num
  have hu : IsUnit (S + psqrt A) := by
    rw [isUnit_iff_constantCoeff, h1]
    exact isUnit_iff_exists_inv.mpr ⟨algebraMap ℚ R (1 / 2), by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num⟩
  have hdiff : (S - psqrt A) * (S + psqrt A) = 0 := by
    calc
      (S - psqrt A) * (S + psqrt A) = S ^ 2 - psqrt A ^ 2 := by ring
      _ = A - A := by rw [hS_sq, psqrt_sq hA]
      _ = 0 := sub_self A
  obtain ⟨u, hu'⟩ := hu
  have hmul := congrArg (· * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) hdiff
  rw [mul_assoc, ← hu', u.mul_inv, mul_one, zero_mul] at hmul
  exact sub_eq_zero.mp hmul

private lemma constantCoeff_map' {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (x : A⟦X⟧) : constantCoeff (PowerSeries.map f x) = f (constantCoeff x) := rfl

private lemma psqrt_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    {A B : R⟦X⟧} (hA : constantCoeff A = 1) (hB : constantCoeff B = 1) :
    psqrt (A * B) = psqrt A * psqrt B := by
  symm
  refine psqrt_unique ?_ ?_ (by simp [hA, hB])
  · rw [mul_pow, psqrt_sq hA, psqrt_sq hB]
  · simp [constantCoeff_psqrt hA, constantCoeff_psqrt hB]

private lemma psqrt_map {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (_hf : f.comp (algebraMap ℚ R) = algebraMap ℚ S)
    {A : R⟦X⟧} (hA : constantCoeff A = 1) :
    PowerSeries.map f (psqrt A) = psqrt (PowerSeries.map f A) := by
  refine psqrt_unique ?_ ?_ (by rw [constantCoeff_map', hA, map_one])
  · rw [← map_pow, psqrt_sq hA]
  · rw [constantCoeff_map', constantCoeff_psqrt hA, map_one]

private def invSqrt1p : ℚ⟦X⟧ :=
  subst (-(1 / 2 : ℚ) • PowerSeries.log ℚ) (PowerSeries.exp ℚ)

private lemma sqrt1p_mul_invSqrt1p : sqrt1p * invSqrt1p = 1 := by
  unfold sqrt1p invSqrt1p
  rw [← subst_exp_add _ _ (by simp) (by simp)]
  have hzero : (1 / 2 : ℚ) • PowerSeries.log ℚ + -(1 / 2 : ℚ) • PowerSeries.log ℚ = 0 := by
    rw [← add_smul]
    norm_num
  rw [hzero]
  ext n
  rw [coeff_subst' HasSubst.zero']
  cases n with
  | zero =>
    rw [finsum_eq_single _ 0]
    · simp
    · intro d hd; simp [zero_pow hd]
  | succ n =>
    rw [finsum_eq_zero_of_forall_eq_zero]
    · simp
    · intro d; cases d with | zero => simp | succ d => simp [zero_pow (Nat.succ_ne_zero d)]

private lemma coeff_zero_sqrt1p : coeff 0 sqrt1p = 1 := by
  rw [coeff_zero_eq_constantCoeff, constantCoeff_sqrt1p]

private lemma coeff_one_sqrt1p : coeff 1 sqrt1p = 1 / 2 := by
  have hsq : coeff 1 (sqrt1p ^ 2) = coeff 1 (1 + X : ℚ⟦X⟧) := congrArg (coeff 1) sqrt1p_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_sqrt1p] at hsq
  simp only [map_add, coeff_one, coeff_X, Nat.one_ne_zero, ↓reduceIte, zero_add] at hsq
  linarith

private lemma coeff_zero_invSqrt1p : coeff 0 invSqrt1p = 1 := by
  have hmul : coeff 0 (sqrt1p * invSqrt1p) = coeff 0 (1 : ℚ⟦X⟧) :=
    congrArg (coeff 0) sqrt1p_mul_invSqrt1p
  rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_sqrt1p,
    one_mul, coeff_zero_one] at hmul
  exact hmul

private lemma coeff_one_invSqrt1p : coeff 1 invSqrt1p = -1 / 2 := by
  have hmul : coeff 1 (sqrt1p * invSqrt1p) = coeff 1 (1 : ℚ⟦X⟧) :=
    congrArg (coeff 1) sqrt1p_mul_invSqrt1p
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_sqrt1p, coeff_one_sqrt1p,
    coeff_zero_invSqrt1p, coeff_one] at hmul
  simp only [Nat.one_ne_zero, ↓reduceIte] at hmul
  linarith

private def pinv {R : Type*} [CommRing R] (φ : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.invOfUnit φ 1

private lemma mul_pinv {R : Type*} [CommRing R] {φ : R⟦X⟧} (hφ : constantCoeff φ = 1) :
    φ * pinv φ = 1 :=
  PowerSeries.mul_invOfUnit φ 1 (by simpa using hφ)

private lemma pinv_mul {R : Type*} [CommRing R] {φ : R⟦X⟧} (hφ : constantCoeff φ = 1) :
    pinv φ * φ = 1 :=
  PowerSeries.invOfUnit_mul φ 1 (by simpa using hφ)

private lemma pinv_unique {R : Type*} [CommRing R] {φ ψ : R⟦X⟧}
    (hφ : constantCoeff φ = 1) (hmul : φ * ψ = 1) : ψ = pinv φ := by
  calc
    ψ = (pinv φ * φ) * ψ := by rw [pinv_mul hφ, one_mul]
    _ = pinv φ * (φ * ψ) := by ring
    _ = pinv φ := by rw [hmul, mul_one]

private lemma map_pinv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {φ : R⟦X⟧} (hφ : constantCoeff φ = 1) :
    PowerSeries.map f (pinv φ) = pinv (PowerSeries.map f φ) := by
  refine pinv_unique (by rw [constantCoeff_map', hφ, map_one]) ?_
  rw [← map_mul, mul_pinv hφ, map_one]

private lemma pinv_mul_eq_one_cancel {R : Type*} [CommRing R] {u a b : R⟦X⟧}
    (hu : constantCoeff u = 1) (h : u * a = u * b) : a = b := by
  have h1 := congrArg (pinv u * ·) h
  simpa only [← mul_assoc, pinv_mul hu, one_mul] using h1

private lemma pinv_psqrt_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {A : R⟦X⟧} (hA : constantCoeff A = 1) :
    pinv (psqrt A) = subst (A - 1) invSqrt1p := by
  symm
  refine pinv_unique (constantCoeff_psqrt hA) ?_
  have hs : HasSubst (A - 1) := HasSubst.of_constantCoeff_zero' (by simp [hA])
  unfold psqrt
  rw [← subst_mul hs, sqrt1p_mul_invSqrt1p, ← coe_substAlgHom hs, map_one]

private lemma coeff_subst_range {R : Type*} [CommRing R] [Algebra ℚ R]
    {f : R⟦X⟧} (hf : constantCoeff f = 0) (g : ℚ⟦X⟧) (n : ℕ) :
    coeff n (subst f g) = ∑ k ∈ Finset.range (n + 1), coeff k g • coeff n (f ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro k hk
  simp only [Function.mem_support, ne_eq] at hk
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hkn
  have hdiv : X ^ (n + 1) ∣ f ^ k :=
    (pow_dvd_pow X (show n + 1 ≤ k by omega)).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) k)
  rw [X_pow_dvd_iff] at hdiv
  apply hk
  rw [hdiv n (Nat.lt_succ_self n), smul_zero]

private lemma subst_neg_quad (g : ℚ⟦X⟧) (c d : L1⟦X⟧)
    (hc : ∀ n i, 0 ≤ i → (coeff n c).coeff i = 0)
    (hd : ∀ n i, -1 ≤ i → (coeff n d).coeff i = 0)
    (h1 : constantCoeff c = 0) (h2 : constantCoeff d = 0) :
    (∀ n i, 0 < i → (coeff n (subst (c + d) g)).coeff i = 0) ∧
    (PowerSeries.mk fun n => (coeff n (subst (c + d) g)).coeff 0) =
      PowerSeries.C (coeff 0 g) ∧
    (PowerSeries.mk fun n => (coeff n (subst (c + d) g)).coeff (-1)) =
      coeff 1 g • PowerSeries.mk fun n => (coeff n c).coeff (-1) := by
  have hd0 : ∀ n i, 0 ≤ i → (coeff n d).coeff i = 0 := fun n i hi => hd n i (by omega)
  have hU_cc : constantCoeff (c + d) = 0 := by simp [h1, h2]
  have hU_nonpos : ∀ k n i, 0 < i → (coeff n ((c + d) ^ k)).coeff i = 0 := by
    intro k
    induction k with
    | zero =>
      intro n i hi
      cases n with
      | zero =>
        simp only [pow_zero, coeff_zero_one]
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          if_neg (by omega)]
      | succ n => simp [pow_zero]
    | succ k ih =>
      intro n i hi
      rw [pow_succ, coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [AddMonoidAlgebra.coeff_mul]
      unfold Finsupp.sum
      refine Finset.sum_eq_zero fun m₁ hm1 => Finset.sum_eq_zero fun m₂ hm2 => ?_
      dsimp only
      split_ifs with heq
      · exfalso
        have hm1' : m₁ ≤ 0 := by
          by_contra hm1_pos
          exact Finsupp.mem_support_iff.mp hm1 (ih p.1 m₁ (by omega))
        have hm2' : m₂ < 0 := by
          by_contra hm2_nn
          have hcd : (coeff p.2 (c + d)).coeff m₂ = 0 := by
            rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              hc p.2 m₂ (by omega), hd0 p.2 m₂ (by omega), add_zero]
          exact Finsupp.mem_support_iff.mp hm2 hcd
        omega
      · rfl
  have hU_zero : ∀ k : ℕ, 1 ≤ k → ∀ n, (coeff n ((c + d) ^ k)).coeff 0 = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro n
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [zero_add, pow_one, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          hc n 0 (le_refl 0), hd0 n 0 (le_refl 0), add_zero]
      · rw [pow_succ, coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
          Finset.sum_apply]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [AddMonoidAlgebra.coeff_mul]
        unfold Finsupp.sum
        refine Finset.sum_eq_zero fun m₁ hm1 => Finset.sum_eq_zero fun m₂ hm2 => ?_
        dsimp only
        split_ifs with heq
        · exfalso
          have hm1' : m₁ < 0 := by
            rcases lt_trichotomy m₁ 0 with hm1_lt | rfl | hm1_gt
            · exact hm1_lt
            · exact (Finsupp.mem_support_iff.mp hm1 (ih hk_pos p.1)).elim
            · exact (Finsupp.mem_support_iff.mp hm1 (hU_nonpos k p.1 m₁ hm1_gt)).elim
          have hm2' : m₂ < 0 := by
            by_contra hm2_nn
            have hcd : (coeff p.2 (c + d)).coeff m₂ = 0 := by
              rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
                hc p.2 m₂ (by omega), hd0 p.2 m₂ (by omega), add_zero]
            exact Finsupp.mem_support_iff.mp hm2 hcd
          omega
        · rfl
  have hU_neg_one : ∀ k : ℕ, 2 ≤ k → ∀ n, (coeff n ((c + d) ^ k)).coeff (-1) = 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro n
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hk_gt
      · rw [pow_two, coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
          Finset.sum_apply]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [AddMonoidAlgebra.coeff_mul]
        unfold Finsupp.sum
        refine Finset.sum_eq_zero fun m₁ hm1 => Finset.sum_eq_zero fun m₂ hm2 => ?_
        dsimp only
        split_ifs with heq
        · exfalso
          have hm1' : m₁ < 0 := by
            by_contra hm1_nn
            have hcd : (coeff p.1 (c + d)).coeff m₁ = 0 := by
              rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
                hc p.1 m₁ (by omega), hd0 p.1 m₁ (by omega), add_zero]
            exact Finsupp.mem_support_iff.mp hm1 hcd
          have hm2' : m₂ < 0 := by
            by_contra hm2_nn
            have hcd : (coeff p.2 (c + d)).coeff m₂ = 0 := by
              rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
                hc p.2 m₂ (by omega), hd0 p.2 m₂ (by omega), add_zero]
            exact Finsupp.mem_support_iff.mp hm2 hcd
          omega
        · rfl
      · rw [pow_succ, coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
          Finset.sum_apply]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [AddMonoidAlgebra.coeff_mul]
        unfold Finsupp.sum
        refine Finset.sum_eq_zero fun m₁ hm1 => Finset.sum_eq_zero fun m₂ hm2 => ?_
        dsimp only
        split_ifs with heq
        · exfalso
          have hm1' : m₁ ≤ -2 := by
            by_contra hm1_gt
            rcases show m₁ = -1 ∨ m₁ = 0 ∨ 0 < m₁ by omega with rfl | rfl | hm1_pos
            · exact Finsupp.mem_support_iff.mp hm1 (ih hk_gt p.1)
            · exact Finsupp.mem_support_iff.mp hm1 (hU_zero k (by omega) p.1)
            · exact Finsupp.mem_support_iff.mp hm1 (hU_nonpos k p.1 m₁ hm1_pos)
          have hm2' : m₂ < 0 := by
            by_contra hm2_nn
            have hcd : (coeff p.2 (c + d)).coeff m₂ = 0 := by
              rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
                hc p.2 m₂ (by omega), hd0 p.2 m₂ (by omega), add_zero]
            exact Finsupp.mem_support_iff.mp hm2 hcd
          omega
        · rfl
  refine ⟨?_, ?_, ?_⟩
  · intro n i hi
    rw [coeff_subst_range hU_cc g n, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hU_nonpos k n i hi, smul_zero]
  · ext n
    rw [coeff_mk, coeff_subst_range hU_cc g n, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    rw [Finset.sum_eq_single 0]
    · cases n with
      | zero =>
        simp only [pow_zero, coeff_zero_one, Algebra.smul_def, ↓reduceIte, mul_one,
          PowerSeries.coeff_C]
        change (AddMonoidAlgebra.single (0 : ℤ) (coeff 0 g)).coeff 0 = coeff 0 g
        simp
      | succ n =>
        simp [pow_zero]
    · intro k _ hk
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hU_zero k (Nat.pos_of_ne_zero hk) n,
        smul_zero]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim
  · ext n
    rw [coeff_mk, coeff_subst_range hU_cc g n, AddMonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply, coeff_smul, coeff_mk]
    cases n with
    | zero =>
      have hc0 : (coeff 0 c).coeff (-1) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply c, h1]
        simp
      have hsum0 : (∑ k ∈ Finset.range 1, (coeff k g • coeff 0 ((c + d) ^ k)).coeff (-1)) = 0 := by
        rw [Finset.range_one, Finset.sum_singleton, pow_zero, coeff_zero_one,
          AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega), smul_zero]
      rw [hsum0, hc0, smul_zero]
    | succ n =>
      rw [Finset.sum_eq_single 1]
      · simp only [pow_one, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_add,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hd (n + 1) (-1) (le_refl (-1)),
          add_zero]
      · intro k hk hk1
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [pow_zero, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), smul_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
            hU_neg_one k (by omega) (n + 1), smul_zero]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-! ### Section 5: Kernel factorization, half-orbit evaluation, and algebraic GF -/

private def A_m1 : L1 := 1 + lx (-1)
private def A_0 : L1 := lx 1 + lx (-1)
private def A_1 : L1 := 1 + lx 1

private lemma stepS_eq :
    stepS = embedL A_m1 * lxy 0 (-1) + embedL A_0 + embedL A_1 * lxy 0 1 := by
  unfold stepS A_m1 A_0 A_1
  simp only [map_add, map_one, embedL_lx, add_mul, one_mul, lxy_mul]
  ring

private def DeltaL : L1⟦X⟧ :=
  (1 - PowerSeries.C A_0 * X) ^ 2 - 4 * PowerSeries.C (A_m1 * A_1) * X ^ 2

private lemma constantCoeff_DeltaL : constantCoeff DeltaL = 1 := by
  unfold DeltaL
  simp

private def sDelta : L1⟦X⟧ := psqrt DeltaL

private def D_half : L1⟦X⟧ :=
  algebraMap ℚ L1 (1 / 2) • (1 - PowerSeries.C A_0 * X + sDelta)

private lemma constantCoeff_D_half : constantCoeff D_half = 1 := by
  unfold D_half sDelta
  rw [constantCoeff_smul, map_add, map_sub, map_one, map_mul, constantCoeff_C, constantCoeff_X,
    mul_zero, sub_zero, constantCoeff_psqrt constantCoeff_DeltaL, smul_eq_mul,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← two_smul ℚ (1 : L1), smul_smul]
  norm_num

private def Y_0 : L1⟦X⟧ := PowerSeries.C A_m1 * X * pinv D_half
private def Y_1inv : L1⟦X⟧ := PowerSeries.C A_1 * X * pinv D_half

private lemma constantCoeff_Y_0 : constantCoeff Y_0 = 0 := by simp [Y_0]
private lemma constantCoeff_Y_1inv : constantCoeff Y_1inv = 0 := by simp [Y_1inv]

private lemma D_half_mul_Y_0_Y_1inv :
    D_half * (1 - Y_0 * Y_1inv) = sDelta := by
  have hDh : 2 * D_half = 1 - PowerSeries.C A_0 * X + sDelta := by
    unfold D_half
    rw [smul_eq_C_mul, ← mul_assoc]
    have h2 : (2 : L1⟦X⟧) * PowerSeries.C (algebraMap ℚ L1 (1 / 2)) = 1 := by
      rw [show (2 : L1⟦X⟧) = PowerSeries.C (algebraMap ℚ L1 2) by
        simp [map_ofNat]]
      rw [← map_mul, ← map_mul]
      norm_num
    rw [h2, one_mul]
  have hsq : sDelta ^ 2 = DeltaL := psqrt_sq constantCoeff_DeltaL
  have h1 : D_half * (1 - Y_0 * Y_1inv) = D_half - PowerSeries.C (A_m1 * A_1) * X ^ 2 * pinv D_half := by
    unfold Y_0 Y_1inv
    have hmul : PowerSeries.C A_m1 * X * pinv D_half * (PowerSeries.C A_1 * X * pinv D_half) =
        PowerSeries.C (A_m1 * A_1) * X ^ 2 * pinv D_half * pinv D_half := by
      simp only [map_mul]; ring
    rw [mul_sub, mul_one, hmul]
    rw [show D_half * (PowerSeries.C (A_m1 * A_1) * X ^ 2 * pinv D_half * pinv D_half) =
        PowerSeries.C (A_m1 * A_1) * X ^ 2 * (D_half * pinv D_half) * pinv D_half by ring,
      mul_pinv constantCoeff_D_half, mul_one]
  rw [h1]
  have hrel : D_half ^ 2 - D_half * (1 - PowerSeries.C A_0 * X) + PowerSeries.C (A_m1 * A_1) * X ^ 2 = 0 := by
    have h2 : 4 * (D_half ^ 2 - D_half * (1 - PowerSeries.C A_0 * X) + PowerSeries.C (A_m1 * A_1) * X ^ 2) =
        (2 * D_half - (1 - PowerSeries.C A_0 * X)) ^ 2 - DeltaL := by
      unfold DeltaL
      ring
    rw [hDh, add_sub_cancel_left, hsq, sub_self] at h2
    have h4 : (4 : L1⟦X⟧) * _ = 0 := h2
    have h4inv := congrArg (PowerSeries.C (algebraMap ℚ L1 (1 / 4)) * ·) h4
    have hq : PowerSeries.C (algebraMap ℚ L1 (1 / 4)) * (4 : L1⟦X⟧) = 1 := by
      rw [show (4 : L1⟦X⟧) = PowerSeries.C (algebraMap ℚ L1 4) by simp [map_ofNat], ← map_mul, ← map_mul]
      norm_num
    rw [← mul_assoc, hq, one_mul, mul_zero] at h4inv
    exact h4inv
  have hsub : D_half - PowerSeries.C (A_m1 * A_1) * X ^ 2 * pinv D_half =
      2 * D_half - (1 - PowerSeries.C A_0 * X) := by
    have hstep : PowerSeries.C (A_m1 * A_1) * X ^ 2 =
        D_half * (1 - PowerSeries.C A_0 * X) - D_half ^ 2 := by
      linear_combination hrel
    rw [hstep, sub_mul, mul_comm (D_half * (1 - PowerSeries.C A_0 * X)) (pinv D_half),
      ← mul_assoc, pinv_mul constantCoeff_D_half, one_mul, sq,
      mul_comm (D_half * D_half) (pinv D_half), ← mul_assoc,
      pinv_mul constantCoeff_D_half, one_mul]
    ring
  rw [hsub, hDh, add_sub_cancel_left]

private lemma D_half_mul_add_Y_0_Y_1inv :
    D_half * (1 + Y_0 * Y_1inv) = 1 - PowerSeries.C A_0 * X := by
  have h := D_half_mul_Y_0_Y_1inv
  have hDh : 2 * D_half = 1 - PowerSeries.C A_0 * X + sDelta := by
    unfold D_half
    rw [smul_eq_C_mul, ← mul_assoc]
    have h2 : (2 : L1⟦X⟧) * PowerSeries.C (algebraMap ℚ L1 (1 / 2)) = 1 := by
      rw [show (2 : L1⟦X⟧) = PowerSeries.C (algebraMap ℚ L1 2) by simp [map_ofNat],
        ← map_mul, ← map_mul]
      norm_num
    rw [h2, one_mul]
  linear_combination hDh - h

private lemma K_ser_factor :
    K_ser = PowerSeries.map embedL D_half *
      (1 - PowerSeries.C (lxy 0 (-1)) * PowerSeries.map embedL Y_0) *
      (1 - PowerSeries.C (lxy 0 1) * PowerSeries.map embedL Y_1inv) := by
  have hlxy : lxy 0 (-1) * lxy 0 1 = 1 := by simp [lxy_mul, lxy_zero]
  have h0 : D_half * Y_0 = PowerSeries.C A_m1 * X := by
    unfold Y_0
    rw [← mul_assoc, mul_comm D_half, mul_assoc, mul_assoc,
      mul_pinv constantCoeff_D_half, mul_one]
  have h1 : D_half * Y_1inv = PowerSeries.C A_1 * X := by
    unfold Y_1inv
    rw [← mul_assoc, mul_comm D_half, mul_assoc, mul_assoc,
      mul_pinv constantCoeff_D_half, mul_one]
  have hexp : PowerSeries.map embedL D_half *
      (1 - PowerSeries.C (lxy 0 (-1)) * PowerSeries.map embedL Y_0) *
      (1 - PowerSeries.C (lxy 0 1) * PowerSeries.map embedL Y_1inv) =
      PowerSeries.map embedL (D_half * (1 + Y_0 * Y_1inv)) -
        PowerSeries.C (lxy 0 (-1)) * PowerSeries.map embedL (D_half * Y_0) -
        PowerSeries.C (lxy 0 1) * PowerSeries.map embedL (D_half * Y_1inv) := by
    simp only [map_mul, map_add, map_one]
    calc
      PowerSeries.map embedL D_half *
          (1 - PowerSeries.C (lxy 0 (-1)) * PowerSeries.map embedL Y_0) *
          (1 - PowerSeries.C (lxy 0 1) * PowerSeries.map embedL Y_1inv)
          = PowerSeries.map embedL D_half *
              (1 + PowerSeries.C (lxy 0 (-1) * lxy 0 1) *
                (PowerSeries.map embedL Y_0 * PowerSeries.map embedL Y_1inv)) -
              PowerSeries.C (lxy 0 (-1)) * (PowerSeries.map embedL D_half * PowerSeries.map embedL Y_0) -
              PowerSeries.C (lxy 0 1) * (PowerSeries.map embedL D_half * PowerSeries.map embedL Y_1inv) := by
            rw [map_mul PowerSeries.C]
            ring
      _ = _ := by
        rw [hlxy, map_one, one_mul]
  rw [hexp, D_half_mul_add_Y_0_Y_1inv, h0, h1]
  unfold K_ser
  rw [stepS_eq]
  simp only [map_sub, map_add, map_mul, map_one, PowerSeries.map_C, PowerSeries.map_X]
  ring

private lemma X_pow_dvd_pinv_one_sub_sub_sum {R : Type*} [CommRing R] (U : R⟦X⟧)
    (hU : constantCoeff U = 0) (N : ℕ) :
    X ^ (N + 1) ∣ pinv (1 - U) - ∑ k ∈ Finset.range (N + 1), U ^ k := by
  have h1u : constantCoeff (1 - U) = 1 := by simp [hU]
  have hgeom : (1 - U) * ∑ k ∈ Finset.range (N + 1), U ^ k = 1 - U ^ (N + 1) := by
    rw [Finset.mul_sum]
    have hsub : ∑ k ∈ Finset.range (N + 1), (1 - U) * U ^ k =
        ∑ k ∈ Finset.range (N + 1), (U ^ k - U ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_mul, one_mul, pow_succ']
    rw [hsub, Finset.sum_range_sub' (fun k => U ^ k) (N + 1), pow_zero]
  have hmul : (1 - U) * (pinv (1 - U) - ∑ k ∈ Finset.range (N + 1), U ^ k) = U ^ (N + 1) := by
    rw [mul_sub, mul_pinv h1u, hgeom]
    ring
  have heq : pinv (1 - U) - ∑ k ∈ Finset.range (N + 1), U ^ k = pinv (1 - U) * U ^ (N + 1) := by
    have h0 := congrArg (pinv (1 - U) * ·) hmul
    simpa only [← mul_assoc, pinv_mul h1u, one_mul] using h0
  rw [heq]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hU) (N + 1)) _

private lemma coeffYT_pinv_K_ser :
    coeffYT 0 (pinv K_ser) = pinv sDelta ∧
    coeffYT 1 (pinv K_ser) = Y_1inv * pinv sDelta ∧
    coeffYT (-1) (pinv K_ser) = Y_0 * pinv sDelta := by
  have hK_cc : constantCoeff K_ser = 1 := by simp [K_ser]
  have hS_cc : constantCoeff sDelta = 1 := constantCoeff_psqrt constantCoeff_DeltaL
  have hY01_cc : constantCoeff (Y_0 * Y_1inv) = 0 := by simp [constantCoeff_Y_0]
  let U0 : L2⟦X⟧ := PowerSeries.C (lxy 0 (-1)) * PowerSeries.map embedL Y_0
  let U1 : L2⟦X⟧ := PowerSeries.C (lxy 0 1) * PowerSeries.map embedL Y_1inv
  have hU0_cc : constantCoeff U0 = 0 := by
    dsimp only [U0]
    rw [map_mul, constantCoeff_C, constantCoeff_map', constantCoeff_Y_0, map_zero, mul_zero]
  have hU1_cc : constantCoeff U1 = 0 := by
    dsimp only [U1]
    rw [map_mul, constantCoeff_C, constantCoeff_map', constantCoeff_Y_1inv, map_zero, mul_zero]
  have hKinv : pinv K_ser =
      PowerSeries.map embedL (pinv D_half) * pinv (1 - U0) * pinv (1 - U1) := by
    refine (pinv_unique hK_cc ?_).symm
    rw [K_ser_factor]
    have hD := congrArg (PowerSeries.map embedL) (mul_pinv constantCoeff_D_half)
    simp only [map_mul, map_one] at hD
    calc
      PowerSeries.map embedL D_half * (1 - U0) * (1 - U1) *
          (PowerSeries.map embedL (pinv D_half) * pinv (1 - U0) * pinv (1 - U1))
          = (PowerSeries.map embedL D_half * PowerSeries.map embedL (pinv D_half)) *
              ((1 - U0) * pinv (1 - U0)) * ((1 - U1) * pinv (1 - U1)) := by ring
      _ = 1 := by
        rw [hD, mul_pinv (by simp [hU0_cc]), mul_pinv (by simp [hU1_cc]), mul_one, mul_one]
  have hgen : ∀ (j : ℤ) (hj : j = 0 ∨ j = 1 ∨ j = -1),
      coeffYT j (pinv K_ser) =
        (if j = 0 then 1 else if j = 1 then Y_1inv else Y_0) * pinv sDelta := by
    intro j hj
    apply PowerSeries.ext
    intro n
    let S0 : L2⟦X⟧ := ∑ k ∈ Finset.range (n + 1), U0 ^ k
    let S1 : L2⟦X⟧ := ∑ m ∈ Finset.range (n + 1), U1 ^ m
    have hd0 : X ^ (n + 1) ∣ pinv (1 - U0) - S0 := X_pow_dvd_pinv_one_sub_sub_sum U0 hU0_cc n
    have hd1 : X ^ (n + 1) ∣ pinv (1 - U1) - S1 := X_pow_dvd_pinv_one_sub_sub_sum U1 hU1_cc n
    have hdiff : X ^ (n + 1) ∣
        pinv K_ser - PowerSeries.map embedL (pinv D_half) * S0 * S1 := by
      rw [hKinv]
      have hdecomp : PowerSeries.map embedL (pinv D_half) * pinv (1 - U0) * pinv (1 - U1) -
            PowerSeries.map embedL (pinv D_half) * S0 * S1 =
          PowerSeries.map embedL (pinv D_half) * (pinv (1 - U0) - S0) * pinv (1 - U1) +
            PowerSeries.map embedL (pinv D_half) * S0 * (pinv (1 - U1) - S1) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd0 _) _)
        (dvd_mul_of_dvd_right hd1 _)
    rw [X_pow_dvd_iff] at hdiff
    have hc_eq : coeff n (coeffYT j (pinv K_ser)) =
        coeff n (coeffYT j (PowerSeries.map embedL (pinv D_half) * S0 * S1)) := by
      simp only [coeff_coeffYT]
      have h0 := hdiff n (Nat.lt_succ_self n)
      rw [map_sub, sub_eq_zero] at h0
      rw [h0]
    rw [hc_eq]
    have hprod_S : PowerSeries.map embedL (pinv D_half) * S0 * S1 =
        ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          PowerSeries.map embedL (pinv D_half * Y_0 ^ k * Y_1inv ^ m) *
            PowerSeries.C (lxy 0 (m - k : ℤ)) := by
      dsimp only [S0, S1]
      have hS0 : PowerSeries.map embedL (pinv D_half) * ∑ k ∈ Finset.range (n + 1), U0 ^ k =
          ∑ k ∈ Finset.range (n + 1), PowerSeries.map embedL (pinv D_half) * U0 ^ k :=
        Finset.mul_sum _ _ _
      rw [hS0, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hpow0 : ∀ j : ℕ, lxy 0 (-1) ^ j = lxy 0 (-j : ℤ) := by
        intro j
        induction j with
        | zero => simp [lxy_zero]
        | succ j ih =>
          rw [pow_succ, ih, lxy_mul, show (0 : ℤ) + 0 = 0 from rfl,
            show -(j : ℤ) + -1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring]
      have hpow1 : ∀ j : ℕ, lxy 0 (1 : ℤ) ^ j = lxy 0 (j : ℤ) := by
        intro j
        induction j with
        | zero => simp [lxy_zero]
        | succ j ih =>
          rw [pow_succ, ih, lxy_mul, show (0 : ℤ) + 0 = 0 from rfl,
            show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
      have hU0k : U0 ^ k = PowerSeries.C (lxy 0 (-k : ℤ)) * PowerSeries.map embedL (Y_0 ^ k) := by
        unfold U0
        rw [mul_pow, ← map_pow PowerSeries.C, ← map_pow (PowerSeries.map embedL), hpow0]
      have hU1m : U1 ^ m = PowerSeries.C (lxy 0 (m : ℤ)) * PowerSeries.map embedL (Y_1inv ^ m) := by
        unfold U1
        rw [mul_pow, ← map_pow PowerSeries.C, ← map_pow (PowerSeries.map embedL), hpow1]
      rw [hU0k, hU1m]
      simp only [map_mul]
      have hl : PowerSeries.C (lxy 0 (-k : ℤ)) * PowerSeries.C (lxy 0 (m : ℤ)) =
          PowerSeries.C (lxy 0 (m - k : ℤ)) := by
        rw [← map_mul, lxy_mul, show (0 : ℤ) + 0 = 0 from rfl,
          show -(k : ℤ) + (m : ℤ) = (m : ℤ) - (k : ℤ) by ring]
      calc
        PowerSeries.map embedL (pinv D_half) *
            (PowerSeries.C (lxy 0 (-k : ℤ)) * PowerSeries.map embedL (Y_0 ^ k)) *
            (PowerSeries.C (lxy 0 (m : ℤ)) * PowerSeries.map embedL (Y_1inv ^ m))
            = (PowerSeries.map embedL (pinv D_half) * PowerSeries.map embedL (Y_0 ^ k) *
                PowerSeries.map embedL (Y_1inv ^ m)) *
              (PowerSeries.C (lxy 0 (-k : ℤ)) * PowerSeries.C (lxy 0 (m : ℤ))) := by ring
        _ = _ := by rw [hl]
    rw [hprod_S, map_sum]
    have hcoeff_term : ∀ k m : ℕ,
        coeffYT j (PowerSeries.map embedL (pinv D_half * Y_0 ^ k * Y_1inv ^ m) *
          PowerSeries.C (lxy 0 (m - k : ℤ))) =
        if (m : ℤ) - k = j then pinv D_half * Y_0 ^ k * Y_1inv ^ m else 0 := by
      intro k m
      rw [coeffYT_mul_C_lxy_zero]
      ext r
      simp only [coeff_coeffYT, coeff_map]
      have hemb : ∀ q : L1, coeffY (j - (m - k : ℤ)) (embedL q) =
          if (m : ℤ) - k = j then q else 0 := by
        intro q
        rw [← AddMonoidAlgebra.coeff_inj]
        ext i
        rw [coeff_coeffY]
        unfold embedL
        have hinl : Function.Injective (AddMonoidHom.inl ℤ ℤ) :=
          fun x₁ x₂ h => congrArg Prod.fst h
        change (q.coeff.mapDomain (AddMonoidHom.inl ℤ ℤ)) (i, j - (m - k : ℤ)) = _
        split_ifs with heq
        · have hj0 : j - (m - k : ℤ) = 0 := by omega
          rw [hj0]
          change (q.coeff.mapDomain (AddMonoidHom.inl ℤ ℤ)) (AddMonoidHom.inl ℤ ℤ i) = q.coeff i
          exact Finsupp.mapDomain_apply hinl _ _
        · rw [Finsupp.mapDomain_of_notMem_range]
          · simp
          · rintro ⟨a, ha⟩
            have h2 := congrArg Prod.snd ha
            simp at h2
            omega
      rw [hemb]
      split_ifs <;> simp
    simp_rw [map_sum, hcoeff_term]
    have htrunc_sum : ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        (if (m : ℤ) - k = j then pinv D_half * Y_0 ^ k * Y_1inv ^ m else 0) =
        (if j = 0 then 1 else if j = 1 then Y_1inv else Y_0) * pinv D_half *
          ∑ k ∈ Finset.range (n + 1), (Y_0 * Y_1inv) ^ k -
        (if j = 0 then 0 else if j = 1 then
          pinv D_half * Y_1inv * (Y_0 * Y_1inv) ^ n
        else pinv D_half * Y_0 * (Y_0 * Y_1inv) ^ n) := by
      rcases hj with rfl | rfl | rfl
      · simp only [↓reduceIte, one_mul, sub_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [Finset.sum_eq_single k]
        · simp [mul_pow, mul_assoc]
        · intro m _ hmk
          rw [if_neg (by omega)]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr (by omega))).elim
      · simp only [one_ne_zero, ↓reduceIte]
        have hsplit : ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
            (if (m : ℤ) - k = 1 then pinv D_half * Y_0 ^ k * Y_1inv ^ m else 0) =
            ∑ k ∈ Finset.range n, pinv D_half * Y_0 ^ k * Y_1inv ^ (k + 1) := by
          rw [Finset.sum_range_succ]
          have hlast : ∑ m ∈ Finset.range (n + 1),
              (if (m : ℤ) - (n : ℕ) = 1 then pinv D_half * Y_0 ^ n * Y_1inv ^ m else 0) = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            rw [Finset.mem_range] at hm
            rw [if_neg (by omega)]
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [Finset.sum_eq_single (k + 1)]
          · rw [if_pos (by omega)]
          · intro m _ hm; rw [if_neg (by omega)]
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        rw [hsplit, Finset.sum_range_succ (f := fun k => (Y_0 * Y_1inv) ^ k), mul_add,
          Finset.mul_sum]
        have hcon : ∑ k ∈ Finset.range n, Y_1inv * pinv D_half * (Y_0 * Y_1inv) ^ k =
            ∑ k ∈ Finset.range n, pinv D_half * Y_0 ^ k * Y_1inv ^ (k + 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow, pow_succ]
          ring
        rw [hcon]
        ring
      · simp only [show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
        have hsplit : ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
            (if (m : ℤ) - k = -1 then pinv D_half * Y_0 ^ k * Y_1inv ^ m else 0) =
            ∑ m ∈ Finset.range n, pinv D_half * Y_0 ^ (m + 1) * Y_1inv ^ m := by
          rw [Finset.sum_comm, Finset.sum_range_succ]
          have hlast : ∑ k ∈ Finset.range (n + 1),
              (if ((n : ℕ) : ℤ) - k = -1 then pinv D_half * Y_0 ^ k * Y_1inv ^ n else 0) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [if_neg (by omega)]
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          rw [Finset.sum_eq_single (m + 1)]
          · rw [if_pos (by omega)]
          · intro k _ hk; rw [if_neg (by omega)]
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        rw [hsplit, Finset.sum_range_succ (f := fun k => (Y_0 * Y_1inv) ^ k), mul_add,
          Finset.mul_sum]
        have hcon : ∑ m ∈ Finset.range n, Y_0 * pinv D_half * (Y_0 * Y_1inv) ^ m =
            ∑ m ∈ Finset.range n, pinv D_half * Y_0 ^ (m + 1) * Y_1inv ^ m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_pow, pow_succ]
          ring
        rw [hcon]
        ring
    have hcoeff_sum : (∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        coeff n (if (m : ℤ) - k = j then pinv D_half * Y_0 ^ k * Y_1inv ^ m else 0)) =
        coeff n (∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
          if (m : ℤ) - k = j then pinv D_half * Y_0 ^ k * Y_1inv ^ m else 0) := by
      simp only [map_sum]
    rw [hcoeff_sum, htrunc_sum, map_sub]
    have htail : coeff n (if j = 0 then 0 else if j = 1 then
        pinv D_half * Y_1inv * (Y_0 * Y_1inv) ^ n
        else pinv D_half * Y_0 * (Y_0 * Y_1inv) ^ n) = 0 := by
      rcases hj with rfl | rfl | rfl
      · simp
      · simp only [one_ne_zero, ↓reduceIte]
        have hdvd : X ^ (n + 1) ∣ pinv D_half * Y_1inv * (Y_0 * Y_1inv) ^ n := by
          have hx1 : X ∣ Y_1inv := X_dvd_iff.mpr constantCoeff_Y_1inv
          have hx2 : X ^ n ∣ (Y_0 * Y_1inv) ^ n :=
            pow_dvd_pow_of_dvd (X_dvd_iff.mpr hY01_cc) n
          have hxn : X ^ (n + 1) ∣ Y_1inv * (Y_0 * Y_1inv) ^ n := by
            rw [pow_succ']
            exact mul_dvd_mul hx1 hx2
          rw [mul_assoc]
          exact dvd_mul_of_dvd_right hxn _
        rw [X_pow_dvd_iff] at hdvd
        exact hdvd n (Nat.lt_succ_self n)
      · simp only [show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
        have hdvd : X ^ (n + 1) ∣ pinv D_half * Y_0 * (Y_0 * Y_1inv) ^ n := by
          have hx1 : X ∣ Y_0 := X_dvd_iff.mpr constantCoeff_Y_0
          have hx2 : X ^ n ∣ (Y_0 * Y_1inv) ^ n :=
            pow_dvd_pow_of_dvd (X_dvd_iff.mpr hY01_cc) n
          have hxn : X ^ (n + 1) ∣ Y_0 * (Y_0 * Y_1inv) ^ n := by
            rw [pow_succ']
            exact mul_dvd_mul hx1 hx2
          rw [mul_assoc]
          exact dvd_mul_of_dvd_right hxn _
        rw [X_pow_dvd_iff] at hdvd
        exact hdvd n (Nat.lt_succ_self n)
    rw [htail, sub_zero]
    have hgeom_err : X ^ (n + 1) ∣
        pinv (1 - Y_0 * Y_1inv) - ∑ k ∈ Finset.range (n + 1), (Y_0 * Y_1inv) ^ k :=
      X_pow_dvd_pinv_one_sub_sub_sum (Y_0 * Y_1inv) hY01_cc n
    have hfull : X ^ (n + 1) ∣
        (if j = 0 then 1 else if j = 1 then Y_1inv else Y_0) * pinv D_half *
          (pinv (1 - Y_0 * Y_1inv) - ∑ k ∈ Finset.range (n + 1), (Y_0 * Y_1inv) ^ k) :=
      dvd_mul_of_dvd_right hgeom_err _
    rw [X_pow_dvd_iff] at hfull
    have h0 := hfull n (Nat.lt_succ_self n)
    rw [mul_sub, map_sub, sub_eq_zero] at h0
    rw [← h0]
    have hpinv_sDelta : pinv D_half * pinv (1 - Y_0 * Y_1inv) = pinv sDelta := by
      refine pinv_unique hS_cc ?_
      calc
        sDelta * (pinv D_half * pinv (1 - Y_0 * Y_1inv))
            = (D_half * (1 - Y_0 * Y_1inv)) * (pinv D_half * pinv (1 - Y_0 * Y_1inv)) := by
              rw [D_half_mul_Y_0_Y_1inv]
        _ = (D_half * pinv D_half) * ((1 - Y_0 * Y_1inv) * pinv (1 - Y_0 * Y_1inv)) := by ring
        _ = 1 := by
          rw [mul_pinv constantCoeff_D_half, mul_pinv (by simp [hY01_cc]), mul_one]
    rw [mul_assoc, hpinv_sDelta]
  exact ⟨by simpa using hgen 0 (Or.inl rfl), by simpa using hgen 1 (Or.inr (Or.inl rfl)),
    by simpa using hgen (-1) (Or.inr (Or.inr rfl))⟩

private def R0_ser : L1⟦X⟧ :=
  PowerSeries.C (-lx (-1)) - 2 * PowerSeries.C A_1 * X * Q0_ser +
    X * PowerSeries.map (algebraMap ℚ L1) Q00_ser

private def inner_ser : L1⟦X⟧ :=
  PowerSeries.C (lx 1) * (1 - PowerSeries.C A_0 * X) + PowerSeries.C A_1 * X * R0_ser

private lemma half_orbit_diag_eq :
    PowerSeries.C (lx 1) - PowerSeries.C (1 + lx (-1)) * X * PowerSeries.map invX Qd_ser =
      inner_ser * pinv sDelta := by
  have hK_cc : constantCoeff K_ser = 1 := by simp [K_ser]
  have hho := congrArg (coeffYT 0) (congrArg (pinv K_ser * ·) half_orbit_eq)
  rw [← mul_assoc, pinv_mul hK_cc, one_mul, coeffYT_half_orbit_lhs] at hho
  have hrhs_decomp :
      PowerSeries.C (lxy 1 1 - lxy (-1) 0 + lxy 0 (-1)) -
        2 * PowerSeries.C (1 + lxy 1 0) * X * PowerSeries.map embedL Q0_ser +
        X * PowerSeries.map (algebraMap ℚ L2) Q00_ser =
      PowerSeries.map embedL (PowerSeries.C (lx 1)) * PowerSeries.C (lxy 0 1) +
        1 * PowerSeries.C (lxy 0 (-1)) + PowerSeries.map embedL R0_ser := by
    unfold R0_ser A_1
    have h11 : lxy 1 1 = embedL (lx 1) * lxy 0 1 := by simp [lxy_mul]
    have hm10 : lxy (-1) 0 = embedL (lx (-1)) := by simp
    have h10' : PowerSeries.C (1 : L2) + PowerSeries.C (lxy 1 0) =
        PowerSeries.C (embedL 1) + PowerSeries.C (embedL (lx 1)) := by
      simp
    have halg : (algebraMap ℚ L2) = embedL.comp (algebraMap ℚ L1) := by
      apply RingHom.ext; intro r
      change AddMonoidAlgebra.single (0, 0) r = embedL (AddMonoidAlgebra.single 0 r)
      unfold embedL
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      rfl
    rw [halg, ← map_map_eq]
    simp only [map_add, map_sub, map_neg, map_mul, PowerSeries.map_C, PowerSeries.map_X,
      map_ofNat]
    rw [h11, hm10, h10', map_mul PowerSeries.C]
    ring
  rw [hrhs_decomp, mul_add, mul_add, map_add, map_add] at hho
  have hterm1 : coeffYT 0 (pinv K_ser *
      (PowerSeries.map embedL (PowerSeries.C (lx 1)) * PowerSeries.C (lxy 0 1))) =
      Y_1inv * pinv sDelta := by
    rw [show pinv K_ser * (PowerSeries.map embedL (PowerSeries.C (lx 1)) * PowerSeries.C (lxy 0 1)) =
      PowerSeries.map embedL (PowerSeries.C (lx 1)) * (pinv K_ser * PowerSeries.C (lxy 0 1)) by ring]
    rw [coeffYT_map_embedL_mul, coeffYT_mul_C_lxy_zero, zero_sub, coeffYT_pinv_K_ser.2.2]
    have hxy : PowerSeries.C (lx 1) * Y_0 = Y_1inv := by
      unfold Y_0 Y_1inv A_m1 A_1
      have hmul_lx : lx 1 * (1 + lx (-1)) = 1 + lx 1 := by
        rw [mul_add, mul_one, lx_mul, add_neg_cancel, lx_zero, add_comm]
      calc
        PowerSeries.C (lx 1) * (PowerSeries.C (1 + lx (-1)) * X * pinv D_half)
            = PowerSeries.C (lx 1 * (1 + lx (-1))) * X * pinv D_half := by
              rw [← mul_assoc, ← mul_assoc, ← map_mul PowerSeries.C]
        _ = PowerSeries.C (1 + lx 1) * X * pinv D_half := by rw [hmul_lx]
    rw [← mul_assoc, hxy]
  have hterm2 : coeffYT 0 (pinv K_ser * (1 * PowerSeries.C (lxy 0 (-1)))) =
      Y_1inv * pinv sDelta := by
    rw [one_mul, coeffYT_mul_C_lxy_zero, zero_sub, neg_neg]
    exact coeffYT_pinv_K_ser.2.1
  have hterm3 : coeffYT 0 (pinv K_ser * PowerSeries.map embedL R0_ser) =
      R0_ser * pinv sDelta := by
    rw [mul_comm (pinv K_ser), coeffYT_map_embedL_mul, coeffYT_pinv_K_ser.1]
  rw [hterm1, hterm2, hterm3] at hho
  have hmulA : PowerSeries.C A_1 * X * -(PowerSeries.C (lx (-1)) * PowerSeries.map invX Qd_ser) =
      -(PowerSeries.C (1 + lx (-1)) * X * PowerSeries.map invX Qd_ser) := by
    have hlx : A_1 * lx (-1) = 1 + lx (-1) := by
      unfold A_1
      rw [add_mul, one_mul, lx_mul, add_neg_cancel, lx_zero, add_comm]
    calc
      PowerSeries.C A_1 * X * -(PowerSeries.C (lx (-1)) * PowerSeries.map invX Qd_ser)
          = -(PowerSeries.C (A_1 * lx (-1)) * X * PowerSeries.map invX Qd_ser) := by
            rw [map_mul PowerSeries.C]; ring
      _ = _ := by rw [hlx]
  have h2Y1 : 2 * PowerSeries.C A_1 * X * Y_1inv =
      PowerSeries.C (lx 1) * (1 - PowerSeries.C A_0 * X - sDelta) := by
    have hA1_eq : A_1 * A_1 = lx 1 * (A_m1 * A_1) := by
      unfold A_1 A_m1
      have h1 : lx 1 * (1 + lx (-1)) = 1 + lx 1 := by
        rw [mul_add, mul_one, lx_mul, add_neg_cancel, lx_zero, add_comm]
      calc
        (1 + lx 1) * (1 + lx 1) = (lx 1 * (1 + lx (-1))) * (1 + lx 1) := by rw [h1]
        _ = lx 1 * ((1 + lx (-1)) * (1 + lx 1)) := by ring
    have hD2 : PowerSeries.C (A_m1 * A_1) * X ^ 2 * pinv D_half = D_half - sDelta := by
      have hd := D_half_mul_Y_0_Y_1inv
      have hmul : PowerSeries.C A_m1 * X * pinv D_half * (PowerSeries.C A_1 * X * pinv D_half) =
          PowerSeries.C (A_m1 * A_1) * X ^ 2 * pinv D_half * pinv D_half := by
        simp only [map_mul]; ring
      unfold Y_0 Y_1inv at hd
      rw [mul_sub, mul_one, hmul,
        show D_half * (PowerSeries.C (A_m1 * A_1) * X ^ 2 * pinv D_half * pinv D_half) =
          PowerSeries.C (A_m1 * A_1) * X ^ 2 * (D_half * pinv D_half) * pinv D_half by ring,
        mul_pinv constantCoeff_D_half, mul_one] at hd
      linear_combination -hd
    have hDh : 2 * D_half = 1 - PowerSeries.C A_0 * X + sDelta := by
      unfold D_half
      rw [smul_eq_C_mul, ← mul_assoc]
      have h2 : (2 : L1⟦X⟧) * PowerSeries.C (algebraMap ℚ L1 (1 / 2)) = 1 := by
        rw [show (2 : L1⟦X⟧) = PowerSeries.C (algebraMap ℚ L1 2) by simp [map_ofNat],
          ← map_mul, ← map_mul]
        norm_num
      rw [h2, one_mul]
    calc
      2 * PowerSeries.C A_1 * X * Y_1inv
          = PowerSeries.C (lx 1) * (2 * (PowerSeries.C (A_m1 * A_1) * X ^ 2 * pinv D_half)) := by
            unfold Y_1inv
            have hc : PowerSeries.C (A_1 * A_1) = PowerSeries.C (lx 1) * PowerSeries.C (A_m1 * A_1) := by
              rw [hA1_eq, map_mul]
            calc
              2 * PowerSeries.C A_1 * X * (PowerSeries.C A_1 * X * pinv D_half)
                  = 2 * PowerSeries.C (A_1 * A_1) * X ^ 2 * pinv D_half := by
                    rw [map_mul PowerSeries.C]; ring
              _ = _ := by rw [hc]; ring
      _ = PowerSeries.C (lx 1) * (2 * D_half - 2 * sDelta) := by rw [hD2]; ring
      _ = PowerSeries.C (lx 1) * (1 - PowerSeries.C A_0 * X - sDelta) := by rw [hDh]; ring
  have hS_cc : constantCoeff sDelta = 1 := constantCoeff_psqrt constantCoeff_DeltaL
  have hmul := congrArg (PowerSeries.C A_1 * X * ·) hho
  rw [hmulA] at hmul
  calc
    PowerSeries.C (lx 1) - PowerSeries.C (1 + lx (-1)) * X * PowerSeries.map invX Qd_ser
        = PowerSeries.C (lx 1) + (PowerSeries.C A_1 * X *
            ((Y_1inv * pinv sDelta + Y_1inv * pinv sDelta) + R0_ser * pinv sDelta)) := by
          rw [← hmul]; ring
    _ = PowerSeries.C (lx 1) + ((2 * PowerSeries.C A_1 * X * Y_1inv) + PowerSeries.C A_1 * X * R0_ser) *
          pinv sDelta := by ring
    _ = PowerSeries.C (lx 1) + (PowerSeries.C (lx 1) * (1 - PowerSeries.C A_0 * X) -
          PowerSeries.C (lx 1) * sDelta + PowerSeries.C A_1 * X * R0_ser) * pinv sDelta := by
        rw [h2Y1]; ring
    _ = PowerSeries.C (lx 1) - PowerSeries.C (lx 1) * (sDelta * pinv sDelta) +
          inner_ser * pinv sDelta := by
        unfold inner_ser; ring
    _ = inner_ser * pinv sDelta := by rw [mul_pinv hS_cc, mul_one]; ring

/-! ### Section 6: Canonical factorization via Z, evaluation at x = 1, and Mathar recurrence -/

private def P_Z : ℚ⟦X⟧ :=
  X * (1 - X) ^ 2 * pinv (1 - 2 * X + 6 * X ^ 2 - 2 * X ^ 3 + X ^ 4)

private lemma constantCoeff_P_Z : constantCoeff P_Z = 0 := by
  simp [P_Z]

private lemma coeff_one_P_Z : coeff 1 P_Z = 1 := by
  have hcc : constantCoeff ((1 - X : ℚ⟦X⟧) ^ 2 *
      pinv (1 - 2 * X + 6 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)) = 1 := by
    have hp : constantCoeff (pinv (1 - 2 * X + 6 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)) = 1 := by
      have h0 := congrArg constantCoeff (mul_pinv (by simp : constantCoeff (1 - 2 * X + 6 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧) = 1))
      simpa using h0
    simp [hp]
  have h1 : P_Z = X * ((1 - X : ℚ⟦X⟧) ^ 2 *
      pinv (1 - 2 * X + 6 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)) := by unfold P_Z; ring
  rw [h1, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, hcc]

private instance instInvertibleCoeffOnePZ : Invertible (coeff 1 P_Z) :=
  ⟨1, by rw [coeff_one_P_Z, one_mul], by rw [coeff_one_P_Z, one_mul]⟩

private def Z_ser : ℚ⟦X⟧ :=
  P_Z.substInv

private lemma constantCoeff_Z_ser : constantCoeff Z_ser = 0 := by
  unfold Z_ser
  exact PowerSeries.constantCoeff_substInv P_Z

private def D_Z : ℚ⟦X⟧ :=
  1 - 2 * Z_ser + 6 * Z_ser ^ 2 - 2 * Z_ser ^ 3 + Z_ser ^ 4

private lemma constantCoeff_D_Z : constantCoeff D_Z = 1 := by
  unfold D_Z
  simp [constantCoeff_Z_ser]

private lemma Z_ser_eq : Z_ser * (1 - Z_ser) ^ 2 = X * D_Z := by
  have hinv := PowerSeries.subst_substInv_right P_Z constantCoeff_P_Z
  have hsZ : HasSubst Z_ser := HasSubst.of_constantCoeff_zero' constantCoeff_Z_ser
  let denom : ℚ⟦X⟧ := 1 - 2 * X + 6 * X ^ 2 - 2 * X ^ 3 + X ^ 4
  have hdenom_cc : constantCoeff denom = 1 := by simp [denom]
  have hPZ_mul : P_Z * denom = X * (1 - X) ^ 2 := by
    unfold P_Z
    rw [mul_assoc, pinv_mul hdenom_cc, mul_one]
  have hsub := congrArg (substAlgHom hsZ) hPZ_mul
  simp only [coe_substAlgHom, map_mul, map_sub, map_one, map_pow, subst_X hsZ] at hsub
  have hDZ : subst Z_ser denom = D_Z := by
    dsimp only [denom, D_Z]
    rw [← coe_substAlgHom hsZ]
    simp only [map_add, map_sub, map_mul, map_one, map_pow, map_ofNat]
    rw [coe_substAlgHom, subst_X hsZ]
  rw [hDZ] at hsub
  change subst Z_ser P_Z = X at hinv
  rw [hinv] at hsub
  exact hsub.symm

private def c_Z : ℚ⟦X⟧ := Z_ser * (1 + Z_ser ^ 2) * pinv ((1 - Z_ser) ^ 2)

private lemma constantCoeff_c_Z : constantCoeff c_Z = 0 := by
  unfold c_Z
  simp [constantCoeff_Z_ser]

private def ZL : L1⟦X⟧ := PowerSeries.map (algebraMap ℚ L1) Z_ser
private def DZL : L1⟦X⟧ := PowerSeries.map (algebraMap ℚ L1) D_Z
private def cZL : L1⟦X⟧ := PowerSeries.map (algebraMap ℚ L1) c_Z

private lemma constantCoeff_ZL : constantCoeff ZL = 0 := by
  rw [ZL, constantCoeff_map', constantCoeff_Z_ser, map_zero]
private lemma constantCoeff_DZL : constantCoeff DZL = 1 := by
  rw [DZL, constantCoeff_map', constantCoeff_D_Z, map_one]
private lemma constantCoeff_cZL : constantCoeff cZL = 0 := by
  rw [cZL, constantCoeff_map', constantCoeff_c_Z, map_zero]

private lemma ZL_eq : ZL * (1 - ZL) ^ 2 = X * DZL := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ L1)) Z_ser_eq
  simpa [ZL, DZL] using h

private def Dm : L1⟦X⟧ :=
  1 - 2 * cZL * PowerSeries.C (lx (-1)) + ZL ^ 2 * PowerSeries.C (lx (-2))

private def Dp : L1⟦X⟧ :=
  PowerSeries.map invX Dm

private lemma Dp_eq :
    Dp = 1 - 2 * cZL * PowerSeries.C (lx 1) + ZL ^ 2 * PowerSeries.C (lx 2) := by
  unfold Dp Dm
  have hinv_alg : invX.comp (algebraMap ℚ L1) = algebraMap ℚ L1 := by
    apply RingHom.ext; intro r
    change invX (AddMonoidAlgebra.single (0 : ℤ) r) = AddMonoidAlgebra.single (0 : ℤ) r
    unfold invX
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero]
  have hZ : PowerSeries.map invX ZL = ZL := by
    unfold ZL
    rw [map_map_eq, hinv_alg]
  have hcZ : PowerSeries.map invX cZL = cZL := by
    unfold cZL
    rw [map_map_eq, hinv_alg]
  simp only [map_add, map_sub, map_mul, map_one, map_pow, map_ofNat, PowerSeries.map_C,
    invX_lx, hZ, hcZ, neg_neg]

private lemma constantCoeff_Dm : constantCoeff Dm = 1 := by
  unfold Dm
  simp [constantCoeff_cZL, constantCoeff_ZL]

private lemma constantCoeff_Dp : constantCoeff Dp = 1 := by
  rw [Dp, constantCoeff_map', constantCoeff_Dm, map_one]

private lemma DeltaL_factor :
    DeltaL = ((1 - ZL) ^ 2 * pinv DZL) ^ 2 * Dm * Dp := by
  have hZ : ZL * (1 - ZL) ^ 2 = X * DZL := ZL_eq
  have hcZL_mul : cZL * (1 - ZL) ^ 2 = ZL * (1 + ZL ^ 2) := by
    have hmul : (1 - Z_ser) ^ 2 * c_Z = Z_ser * (1 + Z_ser ^ 2) := by
      unfold c_Z
      calc
        (1 - Z_ser) ^ 2 * (Z_ser * (1 + Z_ser ^ 2) * pinv ((1 - Z_ser) ^ 2))
            = Z_ser * (1 + Z_ser ^ 2) * ((1 - Z_ser) ^ 2 * pinv ((1 - Z_ser) ^ 2)) := by ring
        _ = Z_ser * (1 + Z_ser ^ 2) := by
            rw [mul_pinv (by simp [constantCoeff_Z_ser]), mul_one]
    have hm := congrArg (PowerSeries.map (algebraMap ℚ L1)) hmul
    simp only [map_mul, map_sub, map_add, map_one, map_pow] at hm
    change (1 - ZL) ^ 2 * cZL = ZL * (1 + ZL ^ 2) at hm
    linear_combination hm
  have hDZL_def : DZL = 1 - 2 * ZL + 6 * ZL ^ 2 - 2 * ZL ^ 3 + ZL ^ 4 := by
    unfold DZL D_Z ZL
    simp only [map_add, map_sub, map_mul, map_one, map_pow, map_ofNat]
  have hclear : (DZL ^ 2 * (1 - ZL) ^ 4) * DeltaL =
      (DZL ^ 2 * (1 - ZL) ^ 4) * (((1 - ZL) ^ 2 * pinv DZL) ^ 2 * Dm * Dp) := by
    have hX : DZL * X = ZL * (1 - ZL) ^ 2 := by rw [mul_comm, hZ]
    have hLHS : (DZL ^ 2 * (1 - ZL) ^ 4) * DeltaL =
        (1 - ZL) ^ 4 * ((DZL - PowerSeries.C A_0 * (DZL * X)) ^ 2 -
          4 * PowerSeries.C (A_m1 * A_1) * (DZL * X) ^ 2) := by
      unfold DeltaL; ring
    rw [hLHS, hX]
    have hRHS1 : DZL ^ 2 * ((1 - ZL) ^ 2 * pinv DZL) ^ 2 = (1 - ZL) ^ 4 := by
      have hd : DZL * pinv DZL = 1 := mul_pinv constantCoeff_DZL
      calc
        DZL ^ 2 * ((1 - ZL) ^ 2 * pinv DZL) ^ 2 = (DZL * pinv DZL) ^ 2 * (1 - ZL) ^ 4 := by ring
        _ = (1 - ZL) ^ 4 := by rw [hd, one_pow, one_mul]
    have hDm' : (1 - ZL) ^ 2 * Dm =
        (1 - ZL) ^ 2 - 2 * (ZL * (1 + ZL ^ 2)) * PowerSeries.C (lx (-1)) +
          ZL ^ 2 * (1 - ZL) ^ 2 * PowerSeries.C (lx (-2)) := by
      unfold Dm
      calc
        (1 - ZL) ^ 2 * (1 - 2 * cZL * PowerSeries.C (lx (-1)) + ZL ^ 2 * PowerSeries.C (lx (-2)))
            = (1 - ZL) ^ 2 - 2 * (cZL * (1 - ZL) ^ 2) * PowerSeries.C (lx (-1)) +
              ZL ^ 2 * (1 - ZL) ^ 2 * PowerSeries.C (lx (-2)) := by ring
        _ = _ := by rw [hcZL_mul]
    have hDp' : (1 - ZL) ^ 2 * Dp =
        (1 - ZL) ^ 2 - 2 * (ZL * (1 + ZL ^ 2)) * PowerSeries.C (lx 1) +
          ZL ^ 2 * (1 - ZL) ^ 2 * PowerSeries.C (lx 2) := by
      rw [Dp_eq]
      calc
        (1 - ZL) ^ 2 * (1 - 2 * cZL * PowerSeries.C (lx 1) + ZL ^ 2 * PowerSeries.C (lx 2))
            = (1 - ZL) ^ 2 - 2 * (cZL * (1 - ZL) ^ 2) * PowerSeries.C (lx 1) +
              ZL ^ 2 * (1 - ZL) ^ 2 * PowerSeries.C (lx 2) := by ring
        _ = _ := by rw [hcZL_mul]
    have hRHS : (DZL ^ 2 * (1 - ZL) ^ 4) * (((1 - ZL) ^ 2 * pinv DZL) ^ 2 * Dm * Dp) =
        (1 - ZL) ^ 4 * (((1 - ZL) ^ 2 * Dm) * ((1 - ZL) ^ 2 * Dp)) := by
      calc
        (DZL ^ 2 * (1 - ZL) ^ 4) * (((1 - ZL) ^ 2 * pinv DZL) ^ 2 * Dm * Dp)
            = (DZL ^ 2 * ((1 - ZL) ^ 2 * pinv DZL) ^ 2) * ((1 - ZL) ^ 2 * Dm) * ((1 - ZL) ^ 2 * Dp) := by
              ring
        _ = (1 - ZL) ^ 4 * (((1 - ZL) ^ 2 * Dm) * ((1 - ZL) ^ 2 * Dp)) := by
              rw [hRHS1]; ring
    rw [hRHS, hDm', hDp', hDZL_def]
    congr 1
    have hlx_inv : PowerSeries.C (lx 1) * PowerSeries.C (lx (-1)) = (1 : L1⟦X⟧) := by
      rw [← map_mul PowerSeries.C, lx_mul, add_neg_cancel, lx_zero, map_one]
    have hlx2 : PowerSeries.C (lx 2) = PowerSeries.C (lx 1) ^ 2 := by
      rw [sq, ← map_mul PowerSeries.C, lx_mul]; rfl
    have hlxm2 : PowerSeries.C (lx (-2)) = PowerSeries.C (lx (-1)) ^ 2 := by
      rw [sq, ← map_mul PowerSeries.C, lx_mul, show (-1 : ℤ) + -1 = -2 by norm_num]
    have hA0 : PowerSeries.C A_0 = PowerSeries.C (lx 1) + PowerSeries.C (lx (-1)) := by
      unfold A_0; rw [map_add]
    have hAm11 : PowerSeries.C (A_m1 * A_1) =
        (1 + PowerSeries.C (lx (-1))) * (1 + PowerSeries.C (lx 1)) := by
      unfold A_m1 A_1; rw [map_mul, map_add, map_add, map_one]
    rw [hlx2, hlxm2, hA0, hAm11]
    generalize PowerSeries.C (lx 1) = x1 at hlx_inv ⊢
    generalize PowerSeries.C (lx (-1)) = xm1 at hlx_inv ⊢
    have hdiff : (1 - 2 * ZL + 6 * ZL ^ 2 - 2 * ZL ^ 3 + ZL ^ 4 -
          (x1 + xm1) * (ZL * (1 - ZL) ^ 2)) ^ 2 -
        4 * ((1 + xm1) * (1 + x1)) * (ZL * (1 - ZL) ^ 2) ^ 2 -
        ((1 - ZL) ^ 2 - 2 * (ZL * (1 + ZL ^ 2)) * xm1 + ZL ^ 2 * (1 - ZL) ^ 2 * xm1 ^ 2) *
          ((1 - ZL) ^ 2 - 2 * (ZL * (1 + ZL ^ 2)) * x1 + ZL ^ 2 * (1 - ZL) ^ 2 * x1 ^ 2) = 0 := by
      have h1 : x1 * xm1 - 1 = 0 := sub_eq_zero.mpr hlx_inv
      linear_combination
        (-6 * ZL ^ 2 + 8 * ZL ^ 3 - 21 * ZL ^ 4 + 12 * ZL ^ 5 - 12 * ZL ^ 6 + 4 * ZL ^ 7 -
          ZL ^ 8 + (2 * ZL ^ 3 - 4 * ZL ^ 4 + 4 * ZL ^ 5 - 4 * ZL ^ 6 + 2 * ZL ^ 7) * (x1 + xm1) +
          (-ZL ^ 4 + 4 * ZL ^ 5 - 6 * ZL ^ 6 + 4 * ZL ^ 7 - ZL ^ 8) * (x1 * xm1)) * h1
    exact sub_eq_zero.mp hdiff
  refine pinv_mul_eq_one_cancel ?_ hclear
  simp [constantCoeff_DZL, constantCoeff_ZL]

private lemma sDelta_factor :
    sDelta = (1 - ZL) ^ 2 * pinv DZL * psqrt Dm * psqrt Dp := by
  have h1mz_cc : constantCoeff ((1 - ZL) ^ 2 * pinv DZL) = 1 := by
    have h0 := congrArg constantCoeff (mul_pinv constantCoeff_DZL)
    simp only [map_mul, map_one, constantCoeff_DZL, one_mul] at h0
    simp [constantCoeff_ZL, h0]
  have hsq : ((1 - ZL) ^ 2 * pinv DZL * psqrt Dm * psqrt Dp) ^ 2 = DeltaL := by
    rw [DeltaL_factor, mul_pow, mul_pow, psqrt_sq constantCoeff_Dm, psqrt_sq constantCoeff_Dp]
  have hcc : constantCoeff ((1 - ZL) ^ 2 * pinv DZL * psqrt Dm * psqrt Dp) = 1 := by
    simp [h1mz_cc, constantCoeff_psqrt constantCoeff_Dm, constantCoeff_psqrt constantCoeff_Dp]
  exact (psqrt_unique hsq hcc constantCoeff_DeltaL).symm

private lemma pinv_sDelta_factor :
    pinv sDelta = DZL * pinv ((1 - ZL) ^ 2) * pinv (psqrt Dm) * pinv (psqrt Dp) := by
  have hS_cc : constantCoeff sDelta = 1 := constantCoeff_psqrt constantCoeff_DeltaL
  have h1mz_cc : constantCoeff ((1 - ZL) ^ 2) = 1 := by simp [constantCoeff_ZL]
  symm
  refine pinv_unique hS_cc ?_
  rw [sDelta_factor]
  calc
    (1 - ZL) ^ 2 * pinv DZL * psqrt Dm * psqrt Dp *
        (DZL * pinv ((1 - ZL) ^ 2) * pinv (psqrt Dm) * pinv (psqrt Dp))
        = ((1 - ZL) ^ 2 * pinv ((1 - ZL) ^ 2)) * (DZL * pinv DZL) *
            (psqrt Dm * pinv (psqrt Dm)) * (psqrt Dp * pinv (psqrt Dp)) := by ring
    _ = 1 := by
      rw [mul_pinv h1mz_cc, mul_pinv constantCoeff_DZL,
        mul_pinv (constantCoeff_psqrt constantCoeff_Dm),
        mul_pinv (constantCoeff_psqrt constantCoeff_Dp), mul_one, mul_one, mul_one]

private def lhs_Z : L1⟦X⟧ :=
  psqrt Dm * (PowerSeries.C (lx 1) - PowerSeries.C (1 + lx (-1)) * X * PowerSeries.map invX Qd_ser)

private def rhs_Z : L1⟦X⟧ :=
  DZL * pinv ((1 - ZL) ^ 2) * pinv (psqrt Dp) * inner_ser

private lemma lhs_Z_eq_rhs_Z : lhs_Z = rhs_Z := by
  have h := congrArg (psqrt Dm * ·) half_orbit_diag_eq
  rw [pinv_sDelta_factor] at h
  unfold lhs_Z rhs_Z
  rw [h]
  calc
    psqrt Dm * (inner_ser * (DZL * pinv ((1 - ZL) ^ 2) * pinv (psqrt Dm) * pinv (psqrt Dp)))
        = (psqrt Dm * pinv (psqrt Dm)) * (DZL * pinv ((1 - ZL) ^ 2) * pinv (psqrt Dp) * inner_ser) := by
          ring
    _ = DZL * pinv ((1 - ZL) ^ 2) * pinv (psqrt Dp) * inner_ser := by
      rw [mul_pinv (constantCoeff_psqrt constantCoeff_Dm), one_mul]

private lemma coeff_one_L1 (i : ℤ) : (1 : L1).coeff i = if i = 0 then 1 else 0 := by
  change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ)).coeff i = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hi : i = 0 <;> simp [hi, Ne.symm]

private lemma coeff_lx (k i : ℤ) : (lx k).coeff i = if i = k then 1 else 0 := by
  unfold lx
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hik : i = k <;> simp [hik, Ne.symm]

private lemma coeff_algebraMap_L1 (r : ℚ) (i : ℤ) :
    (algebraMap ℚ L1 r).coeff i = if i = 0 then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    coeff_one_L1, smul_eq_mul]
  split_ifs <;> ring

private lemma finsupp_sum_eq_zero {α M N : Type*} [Zero M] [AddCommMonoid N]
    {f : α →₀ M} {g : α → M → N} (h : ∀ x ∈ f.support, g x (f x) = 0) :
    f.sum g = 0 :=
  Finset.sum_eq_zero h

private lemma coeff_lhs_Z_bounds :
    (∀ n i, 1 < i → (coeff n lhs_Z).coeff i = 0) ∧
    (PowerSeries.mk fun n => (coeff n lhs_Z).coeff 1) = 1 ∧
    (PowerSeries.mk fun n => (coeff n lhs_Z).coeff 0) = -c_Z - X * Q00_ser := by
  have hc_dm : ∀ n i, 0 ≤ i → (coeff n (-2 * cZL * PowerSeries.C (lx (-1)))).coeff i = 0 := by
    intro n i hi
    rw [show -2 * cZL * PowerSeries.C (lx (-1)) = PowerSeries.map (algebraMap ℚ L1) (-2 * c_Z) *
        PowerSeries.C (lx (-1)) by
      unfold cZL
      rw [map_mul, map_neg, map_ofNat], coeff_mul_C]
    rw [coeff_map, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      AddMonoidAlgebra.coeff_smul]
    unfold lx
    rw [AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply,
      if_neg (by omega), smul_zero]
  have hd_dm : ∀ n i, -1 ≤ i → (coeff n (ZL ^ 2 * PowerSeries.C (lx (-2)))).coeff i = 0 := by
    intro n i hi
    rw [show ZL ^ 2 * PowerSeries.C (lx (-2)) = PowerSeries.map (algebraMap ℚ L1) (Z_ser ^ 2) *
        PowerSeries.C (lx (-2)) by unfold ZL; rw [map_pow], coeff_mul_C]
    rw [coeff_map, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      AddMonoidAlgebra.coeff_smul]
    unfold lx
    rw [AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply,
      if_neg (by omega), smul_zero]
  have hsqrt_dm := subst_neg_quad sqrt1p (-2 * cZL * PowerSeries.C (lx (-1)))
    (ZL ^ 2 * PowerSeries.C (lx (-2))) hc_dm hd_dm
    (by simp [constantCoeff_cZL]) (by simp [constantCoeff_ZL])
  rw [show (-2 * cZL * PowerSeries.C (lx (-1))) + (ZL ^ 2 * PowerSeries.C (lx (-2))) =
    Dm - 1 by unfold Dm; ring] at hsqrt_dm
  have hs_zero : (PowerSeries.mk fun n => (coeff n (psqrt Dm)).coeff 0) = 1 := by
    unfold psqrt
    rw [hsqrt_dm.2.1, coeff_zero_sqrt1p, map_one]
  have hs_neg1 : (PowerSeries.mk fun n => (coeff n (psqrt Dm)).coeff (-1)) = -c_Z := by
    unfold psqrt
    rw [hsqrt_dm.2.2, coeff_one_sqrt1p]
    ext n
    rw [coeff_smul, coeff_mk, LinearMap.map_neg, smul_eq_mul]
    rw [show -2 * cZL * PowerSeries.C (lx (-1)) = PowerSeries.map (algebraMap ℚ L1) (-2 * c_Z) *
        PowerSeries.C (lx (-1)) by unfold cZL; rw [map_mul, map_neg, map_ofNat], coeff_mul_C]
    rw [coeff_map, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
    change (1 / 2 : ℚ) * (coeff n (-2 * c_Z) • (lx (-1)).coeff (-1)) = -coeff n c_Z
    rw [show (lx (-1)).coeff (-1) = 1 by simp [lx], smul_eq_mul, mul_one,
      show -2 * c_Z = PowerSeries.C (-2 : ℚ) * c_Z by rw [map_neg, map_ofNat], coeff_C_mul]
    ring
  have hs_gt0 : ∀ n i, 0 < i → (coeff n (psqrt Dm)).coeff i = 0 :=
    hsqrt_dm.1
  let B : L1⟦X⟧ := PowerSeries.C (lx 1) - PowerSeries.C (1 + lx (-1)) * X * PowerSeries.map invX Qd_ser
  have hB_gt1 : ∀ n i, 1 < i → (coeff n B).coeff i = 0 := by
    intro n i hi
    unfold B
    rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have h1 : (coeff n (PowerSeries.C (lx 1))).coeff i = 0 := by
      cases n with
      | zero => simp [lx, show (1 : ℤ) ≠ i by omega]
      | succ n => simp
    have h2 : (coeff n (PowerSeries.C (1 + lx (-1)) * X * PowerSeries.map invX Qd_ser)).coeff i = 0 := by
      cases n with
      | zero => simp
      | succ n =>
        rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_map, AddMonoidAlgebra.coeff_mul]
        refine finsupp_sum_eq_zero fun m₁ hm₁ => finsupp_sum_eq_zero fun m₂ hm₂ => ?_
        split_ifs with heq
        · exfalso
          have hm1' : m₁ ≤ 0 := by
            by_contra hpos
            have h1p : (1 + lx (-1)).coeff m₁ = 0 := by
              simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx,
                if_neg (by omega : m₁ ≠ 0), if_neg (by omega : m₁ ≠ -1), add_zero]
            exact Finsupp.mem_support_iff.mp hm₁ h1p
          have hm2' : m₂ ≤ 0 := by
            by_contra hpos
            have h2p : (invX (coeff n Qd_ser)).coeff m₂ = 0 := by
              rw [coeff_invX]
              simp [Qd_ser, coeff_qdPoly, walkCount_eq_zero_of_lt_zero (Or.inl (by omega : -m₂ < 0))]
            exact Finsupp.mem_support_iff.mp hm₂ h2p
          omega
        · rfl
    rw [h1, h2, sub_zero]
  have hB_one : (PowerSeries.mk fun n => (coeff n B).coeff 1) = 1 := by
    ext n
    rw [coeff_mk]
    unfold B
    rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have h2 : (coeff n (PowerSeries.C (1 + lx (-1)) * X * PowerSeries.map invX Qd_ser)).coeff 1 = 0 := by
      cases n with
      | zero => simp
      | succ n =>
        rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_map, AddMonoidAlgebra.coeff_mul]
        refine finsupp_sum_eq_zero fun m₁ hm₁ => finsupp_sum_eq_zero fun m₂ hm₂ => ?_
        split_ifs with heq
        · exfalso
          have hm1' : m₁ ≤ 0 := by
            by_contra hpos
            have h1p : (1 + lx (-1)).coeff m₁ = 0 := by
              simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx,
                if_neg (by omega : m₁ ≠ 0), if_neg (by omega : m₁ ≠ -1), add_zero]
            exact Finsupp.mem_support_iff.mp hm₁ h1p
          have hm2' : m₂ ≤ 0 := by
            by_contra hpos
            have h2p : (invX (coeff n Qd_ser)).coeff m₂ = 0 := by
              rw [coeff_invX]
              simp [Qd_ser, coeff_qdPoly, walkCount_eq_zero_of_lt_zero (Or.inl (by omega : -m₂ < 0))]
            exact Finsupp.mem_support_iff.mp hm₂ h2p
          omega
        · rfl
    rw [h2, sub_zero]
    cases n with
    | zero => simp [lx]
    | succ n => simp
  have hB_zero : (PowerSeries.mk fun n => (coeff n B).coeff 0) = -X * Q00_ser := by
    ext n
    rw [coeff_mk]
    unfold B
    rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have h1 : (coeff n (PowerSeries.C (lx 1))).coeff 0 = 0 := by
      cases n with
      | zero => simp [lx]
      | succ n => simp
    rw [h1, zero_sub]
    cases n with
    | zero => simp [Q00_ser]
    | succ n =>
      rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_map, AddMonoidAlgebra.coeff_mul,
        neg_mul, LinearMap.map_neg, coeff_succ_X_mul]
      congr 1
      rw [Finsupp.sum_eq_single 0]
      · rw [Finsupp.sum_eq_single 0]
        · have h01 : (1 + lx (-1)).coeff 0 = 1 := by
            simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx]
            norm_num
          rw [h01, coeff_invX, neg_zero, one_mul]
          simp [Qd_ser, Q00_ser, coeff_qdPoly]
        · intro m₂ _ hm2_ne
          split_ifs with heq
          · exfalso; omega
          · rfl
        · intro _
          simp
      · intro m₁ hm₁ hm1_ne
        rw [finsupp_sum_eq_zero]
        intro m₂ hm₂
        split_ifs with heq
        · exfalso
          have hm1' : m₁ < 0 := by
            by_contra hge
            have h1p : (1 + lx (-1)).coeff m₁ = 0 := by
              simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx,
                if_neg (by omega : m₁ ≠ 0), if_neg (by omega : m₁ ≠ -1), add_zero]
            exact hm₁ h1p
          have hm2' : m₂ ≤ 0 := by
            by_contra hpos
            have h2p : (invX (coeff n Qd_ser)).coeff m₂ = 0 := by
              rw [coeff_invX]
              simp [Qd_ser, coeff_qdPoly, walkCount_eq_zero_of_lt_zero (Or.inl (by omega : -m₂ < 0))]
            exact Finsupp.mem_support_iff.mp hm₂ h2p
          omega
        · rfl
      · intro hnot
        have h01 : (1 + lx (-1)).coeff 0 = 1 := by
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx]
          norm_num
        linarith
  have hprod_coeff : ∀ (i : ℤ) (hi : 1 < i), ∀ n, (coeff n lhs_Z).coeff i = 0 := by
    intro i hi n
    unfold lhs_Z
    change (coeff n (psqrt Dm * B)).coeff i = 0
    rw [coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [AddMonoidAlgebra.coeff_mul]
    refine finsupp_sum_eq_zero fun m₁ hm₁ => finsupp_sum_eq_zero fun m₂ hm₂ => ?_
    split_ifs with heq
    · exfalso
      have hm1' : m₁ ≤ 0 := by
        by_contra hpos
        exact Finsupp.mem_support_iff.mp hm₁ (hs_gt0 p.1 m₁ (by omega))
      have hm2' : m₂ ≤ 1 := by
        by_contra hgt
        exact Finsupp.mem_support_iff.mp hm₂ (hB_gt1 p.2 m₂ (by omega))
      omega
    · rfl
  refine ⟨fun n i hi => hprod_coeff i hi n, ?_, ?_⟩
  · ext n
    rw [coeff_mk]
    unfold lhs_Z
    change (coeff n (psqrt Dm * B)).coeff 1 = coeff n (1 : ℚ⟦X⟧)
    rw [coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (coeff p.1 (psqrt Dm) * coeff p.2 B).coeff 1 =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (coeff p.1 (psqrt Dm)).coeff 0 * (coeff p.2 B).coeff 1 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [AddMonoidAlgebra.coeff_mul]
      by_cases h0 : (0 : ℤ) ∈ (coeff p.1 (psqrt Dm)).coeff.support
      · rw [Finsupp.sum_eq_single 0]
        · by_cases h1' : (1 : ℤ) ∈ (coeff p.2 B).coeff.support
          · rw [Finsupp.sum_eq_single 1]
            · simp
            · intro m₂ _ hm2_ne; rw [if_neg (by omega)]
            · intro hnot; simp
          · rw [Finsupp.notMem_support_iff.mp h1', mul_zero, finsupp_sum_eq_zero]
            intro m₂ hm₂; rw [if_neg (fun heq => by apply h1'; convert hm₂ using 2; omega)]
        · intro m₁ hm₁ hm1_ne
          rw [finsupp_sum_eq_zero]
          intro m₂ hm₂
          split_ifs with heq
          · exfalso
            have hm1' : m₁ < 0 := by
              by_contra hge
              exact hm₁ (hs_gt0 p.1 m₁ (by omega))
            have hm2' : m₂ ≤ 1 := by
              by_contra hgt
              exact Finsupp.mem_support_iff.mp hm₂ (hB_gt1 p.2 m₂ (by omega))
            omega
          · rfl
        · intro hnot; exact (Finsupp.mem_support_iff.mp h0 hnot).elim
      · rw [Finsupp.notMem_support_iff.mp h0, zero_mul, finsupp_sum_eq_zero]
        intro m₁ hm₁
        rw [finsupp_sum_eq_zero]
        intro m₂ hm₂
        split_ifs with heq
        · exfalso
          have hm1' : m₁ < 0 := by
            rcases lt_trichotomy m₁ 0 with hlt | rfl | hgt
            · exact hlt
            · exact (h0 hm₁).elim
            · exact (Finsupp.mem_support_iff.mp hm₁ (hs_gt0 p.1 m₁ hgt)).elim
          have hm2' : m₂ ≤ 1 := by
            by_contra hgt
            exact Finsupp.mem_support_iff.mp hm₂ (hB_gt1 p.2 m₂ (by omega))
          omega
        · rfl
    rw [hsum]
    have hmul_c := congrArg (coeff n) (show (PowerSeries.mk fun k => (coeff k (psqrt Dm)).coeff 0) *
        (PowerSeries.mk fun k => (coeff k B).coeff 1) = (1 : ℚ⟦X⟧) by
      rw [hs_zero, hB_one, one_mul])
    simpa [coeff_mul] using hmul_c
  · ext n
    rw [coeff_mk]
    unfold lhs_Z
    change (coeff n (psqrt Dm * B)).coeff 0 = coeff n (-c_Z - X * Q00_ser)
    rw [coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (coeff p.1 (psqrt Dm) * coeff p.2 B).coeff 0 =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((coeff p.1 (psqrt Dm)).coeff (-1) * (coeff p.2 B).coeff 1 +
            (coeff p.1 (psqrt Dm)).coeff 0 * (coeff p.2 B).coeff 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [AddMonoidAlgebra.coeff_mul]
      have hterm_filter : (coeff p.1 (psqrt Dm)).coeff.sum (fun m₁ r₁ =>
          (coeff p.2 B).coeff.sum (fun m₂ r₂ => if m₁ + m₂ = 0 then r₁ * r₂ else 0)) =
          (coeff p.1 (psqrt Dm)).coeff (-1) * (coeff p.2 B).coeff 1 +
            (coeff p.1 (psqrt Dm)).coeff 0 * (coeff p.2 B).coeff 0 := by
        have hsum_m1 : ∀ m₁ ∈ (coeff p.1 (psqrt Dm)).coeff.support,
            ((coeff p.2 B).coeff.sum (fun m₂ r₂ =>
              if m₁ + m₂ = 0 then (coeff p.1 (psqrt Dm)).coeff m₁ * r₂ else 0)) =
            if m₁ = -1 then (coeff p.1 (psqrt Dm)).coeff (-1) * (coeff p.2 B).coeff 1
            else if m₁ = 0 then (coeff p.1 (psqrt Dm)).coeff 0 * (coeff p.2 B).coeff 0
            else 0 := by
          intro m₁ hm₁
          rcases show m₁ = -1 ∨ m₁ = 0 ∨ m₁ ≤ -2 ∨ 0 < m₁ by omega with rfl | rfl | hm1_le | hm1_gt
          · simp only [↓reduceIte]
            by_cases h1' : (1 : ℤ) ∈ (coeff p.2 B).coeff.support
            · rw [Finsupp.sum_eq_single 1]
              · simp
              · intro m₂ _ hm2_ne; rw [if_neg (by omega)]
              · intro hnot; exact (Finsupp.mem_support_iff.mp h1' hnot).elim
            · rw [Finsupp.notMem_support_iff.mp h1', mul_zero, finsupp_sum_eq_zero]
              intro m₂ hm₂; rw [if_neg (fun heq => by apply h1'; convert hm₂ using 2; omega)]
          · simp only [show (0 : ℤ) ≠ -1 by decide, ↓reduceIte]
            by_cases h0' : (0 : ℤ) ∈ (coeff p.2 B).coeff.support
            · rw [Finsupp.sum_eq_single 0]
              · simp
              · intro m₂ _ hm2_ne; rw [if_neg (by omega)]
              · intro hnot; exact (Finsupp.mem_support_iff.mp h0' hnot).elim
            · rw [Finsupp.notMem_support_iff.mp h0', mul_zero, finsupp_sum_eq_zero]
              intro m₂ hm₂; rw [if_neg (fun heq => by apply h0'; convert hm₂ using 2; omega)]
          · rw [if_neg (by omega), if_neg (by omega), finsupp_sum_eq_zero]
            intro m₂ hm₂
            split_ifs with heq
            · exfalso
              have hm2' : m₂ ≤ 1 := by
                by_contra hgt
                exact Finsupp.mem_support_iff.mp hm₂ (hB_gt1 p.2 m₂ (by omega))
              omega
            · rfl
          · exfalso
            exact Finsupp.mem_support_iff.mp hm₁ (hs_gt0 p.1 m₁ hm1_gt)
        change (∑ m₁ ∈ (coeff p.1 (psqrt Dm)).coeff.support, _) = _
        have hsum_split :
            (∑ m₁ ∈ (coeff p.1 (psqrt Dm)).coeff.support,
              if m₁ = -1 then (coeff p.1 (psqrt Dm)).coeff (-1) * (coeff p.2 B).coeff 1
              else if m₁ = 0 then (coeff p.1 (psqrt Dm)).coeff 0 * (coeff p.2 B).coeff 0
              else 0) =
            (∑ m₁ ∈ (coeff p.1 (psqrt Dm)).coeff.support,
              if m₁ = -1 then (coeff p.1 (psqrt Dm)).coeff (-1) * (coeff p.2 B).coeff 1 else 0) +
            (∑ m₁ ∈ (coeff p.1 (psqrt Dm)).coeff.support,
              if m₁ = 0 then (coeff p.1 (psqrt Dm)).coeff 0 * (coeff p.2 B).coeff 0 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx1 : x = -1
          · simp only [if_pos hx1, if_neg (by omega : x ≠ 0), add_zero]
          · by_cases hx0 : x = 0
            · simp only [if_neg hx1, if_pos hx0, zero_add]
            · simp only [if_neg hx1, if_neg hx0, add_zero]
        rw [Finset.sum_congr rfl hsum_m1, hsum_split, Finset.sum_ite_eq', Finset.sum_ite_eq']
        by_cases h1m : (-1 : ℤ) ∈ (coeff p.1 (psqrt Dm)).coeff.support <;>
          by_cases h0m : (0 : ℤ) ∈ (coeff p.1 (psqrt Dm)).coeff.support
        · rw [if_pos h1m, if_pos h0m]
        · rw [if_pos h1m, if_neg h0m, Finsupp.notMem_support_iff.mp h0m, zero_mul, add_zero]
        · rw [if_neg h1m, if_pos h0m, Finsupp.notMem_support_iff.mp h1m, zero_mul, zero_add]
        · rw [if_neg h1m, if_neg h0m, Finsupp.notMem_support_iff.mp h1m,
            Finsupp.notMem_support_iff.mp h0m, zero_mul, zero_mul, add_zero]
      exact hterm_filter
    rw [hsum]
    have hmul_c := congrArg (coeff n) (show
        (PowerSeries.mk fun k => (coeff k (psqrt Dm)).coeff (-1)) *
          (PowerSeries.mk fun k => (coeff k B).coeff 1) +
        (PowerSeries.mk fun k => (coeff k (psqrt Dm)).coeff 0) *
          (PowerSeries.mk fun k => (coeff k B).coeff 0) = -c_Z - X * Q00_ser by
      rw [hs_neg1, hB_one, hs_zero, hB_zero]
      ring)
    simpa [coeff_mul, Finset.sum_add_distrib] using hmul_c

private lemma coeffX_map_mul (U : ℚ⟦X⟧) (V : L1⟦X⟧) (i : ℤ) :
    (PowerSeries.mk fun n => (coeff n (PowerSeries.map (algebraMap ℚ L1) U * V)).coeff i) =
      U * PowerSeries.mk fun n => (coeff n V).coeff i := by
  ext n
  simp only [coeff_mk, coeff_mul, coeff_map, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul]

private lemma coeff_zero_L1_mul_of_nonneg {a b : L1}
    (ha : ∀ i < 0, a.coeff i = 0) (hb : ∀ i < 0, b.coeff i = 0) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  rw [AddMonoidAlgebra.coeff_mul]
  by_cases ha0 : (0 : ℤ) ∈ a.coeff.support
  · rw [Finsupp.sum_eq_single 0]
    · by_cases hb0 : (0 : ℤ) ∈ b.coeff.support
      · rw [Finsupp.sum_eq_single 0]
        · simp
        · intro m₂ _ hm2_ne; rw [if_neg (by omega)]
        · intro _; simp
      · rw [Finsupp.notMem_support_iff.mp hb0, mul_zero]
        change (∑ m₂ ∈ b.coeff.support, if 0 + m₂ = 0 then a.coeff 0 * b.coeff m₂ else 0) = 0
        rw [Finset.sum_eq_zero]
        intro m₂ hm₂; split_ifs with heq
        · exfalso; apply hb0; convert hm₂ using 2; omega
        · rfl
    · intro m₁ hm₁ hm1_ne
      change (∑ m₂ ∈ b.coeff.support, if m₁ + m₂ = 0 then a.coeff m₁ * b.coeff m₂ else 0) = 0
      rw [Finset.sum_eq_zero]
      intro m₂ hm₂
      split_ifs with heq
      · exfalso
        have hm1' : 0 < m₁ := by
          by_contra hle
          exact hm₁ (ha m₁ (by omega))
        have hm2' : 0 ≤ m₂ := by
          by_contra hlt
          exact Finsupp.mem_support_iff.mp hm₂ (hb m₂ (by omega))
        omega
      · rfl
    · intro _; simp
  · rw [Finsupp.notMem_support_iff.mp ha0, zero_mul]
    change (∑ m₁ ∈ a.coeff.support, b.coeff.sum fun m₂ r₂ =>
      if m₁ + m₂ = 0 then a.coeff m₁ * r₂ else 0) = 0
    rw [Finset.sum_eq_zero]
    intro m₁ hm₁
    change (∑ m₂ ∈ b.coeff.support, if m₁ + m₂ = 0 then a.coeff m₁ * b.coeff m₂ else 0) = 0
    rw [Finset.sum_eq_zero]
    intro m₂ hm₂
    split_ifs with heq
    · exfalso
      have hm1' : 0 < m₁ := by
        rcases lt_trichotomy m₁ 0 with hlt | rfl | hgt
        · exact (Finsupp.mem_support_iff.mp hm₁ (ha m₁ hlt)).elim
        · exact (ha0 hm₁).elim
        · exact hgt
      have hm2' : 0 ≤ m₂ := by
        by_contra hlt
        exact Finsupp.mem_support_iff.mp hm₂ (hb m₂ (by omega))
      omega
    · rfl

private lemma coeff_rhs_Z_bounds :
    (∀ n i, i < -1 → (coeff n rhs_Z).coeff i = 0) ∧
    (PowerSeries.mk fun n => (coeff n rhs_Z).coeff (-1)) = -Z_ser ∧
    (PowerSeries.mk fun n => (coeff n rhs_Z).coeff 0) = -Z_ser * (2 + X * Q00_ser + c_Z) := by
  have hc_dp : ∀ n i, 0 ≤ i → (coeff n (-2 * cZL * PowerSeries.C (lx (-1)))).coeff i = 0 := by
    intro n i hi
    rw [show -2 * cZL * PowerSeries.C (lx (-1)) = PowerSeries.map (algebraMap ℚ L1) (-2 * c_Z) *
        PowerSeries.C (lx (-1)) by unfold cZL; rw [map_mul, map_neg, map_ofNat], coeff_mul_C]
    rw [coeff_map, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      AddMonoidAlgebra.coeff_smul]
    unfold lx
    rw [AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply,
      if_neg (by omega), smul_zero]
  have hd_dp : ∀ n i, -1 ≤ i → (coeff n (ZL ^ 2 * PowerSeries.C (lx (-2)))).coeff i = 0 := by
    intro n i hi
    rw [show ZL ^ 2 * PowerSeries.C (lx (-2)) = PowerSeries.map (algebraMap ℚ L1) (Z_ser ^ 2) *
        PowerSeries.C (lx (-2)) by unfold ZL; rw [map_pow], coeff_mul_C]
    rw [coeff_map, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      AddMonoidAlgebra.coeff_smul]
    unfold lx
    rw [AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply,
      if_neg (by omega), smul_zero]
  have hinv_dm := subst_neg_quad invSqrt1p (-2 * cZL * PowerSeries.C (lx (-1)))
    (ZL ^ 2 * PowerSeries.C (lx (-2))) hc_dp hd_dp
    (by simp [constantCoeff_cZL]) (by simp [constantCoeff_ZL])
  rw [show (-2 * cZL * PowerSeries.C (lx (-1))) + (ZL ^ 2 * PowerSeries.C (lx (-2))) =
    Dm - 1 by unfold Dm; ring, ← pinv_psqrt_eq constantCoeff_Dm] at hinv_dm
  have hpinv_dp_map : pinv (psqrt Dp) = PowerSeries.map invX (pinv (psqrt Dm)) := by
    rw [show Dp = PowerSeries.map invX Dm from rfl, ← psqrt_map invX (by ext r; simp) constantCoeff_Dm,
      map_pinv invX (constantCoeff_psqrt constantCoeff_Dm)]
  have hdp_nonneg : ∀ n i, i < 0 → (coeff n (pinv (psqrt Dp))).coeff i = 0 := by
    intro n i hi
    rw [hpinv_dp_map, coeff_map, coeff_invX]
    exact hinv_dm.1 n (-i) (by omega)
  have hdp_zero : (PowerSeries.mk fun n => (coeff n (pinv (psqrt Dp))).coeff 0) = 1 := by
    ext n
    rw [coeff_mk, hpinv_dp_map, coeff_map, coeff_invX, neg_zero]
    have h0 := congrArg (coeff n) hinv_dm.2.1
    simpa [coeff_zero_invSqrt1p] using h0
  have hdp_one : (PowerSeries.mk fun n => (coeff n (pinv (psqrt Dp))).coeff 1) = c_Z := by
    ext n
    rw [coeff_mk, hpinv_dp_map, coeff_map, coeff_invX]
    have h1 := congrArg (coeff n) hinv_dm.2.2
    rw [coeff_mk, coeff_smul, coeff_mk, coeff_one_invSqrt1p, smul_eq_mul] at h1
    rw [show -2 * cZL * PowerSeries.C (lx (-1)) = PowerSeries.map (algebraMap ℚ L1) (-2 * c_Z) *
        PowerSeries.C (lx (-1)) by unfold cZL; rw [map_mul, map_neg, map_ofNat], coeff_mul_C] at h1
    rw [coeff_map, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at h1
    change _ = (-1 / 2 : ℚ) * (coeff n (-2 * c_Z) • (lx (-1)).coeff (-1)) at h1
    rw [show (lx (-1)).coeff (-1) = 1 by simp [lx], smul_eq_mul, mul_one,
      show -2 * c_Z = PowerSeries.C (-2 : ℚ) * c_Z by rw [map_neg, map_ofNat], coeff_C_mul] at h1
    linarith
  -- Write inner_ser cleanly as C(lx 1) - C(lx 2 + 1)*X - C(lx (-1) + 1)*X + X^2 * rest_nonneg!
  let rest : L1⟦X⟧ := -2 * PowerSeries.C (A_1 ^ 2) * Q0_ser +
      PowerSeries.C A_1 * PowerSeries.map (algebraMap ℚ L1) Q00_ser
  have hinner_eq : inner_ser =
      PowerSeries.C (lx 1) - PowerSeries.C (lx 2 + 1) * X - PowerSeries.C (1 + lx (-1)) * X +
        X ^ 2 * rest := by
    unfold inner_ser R0_ser A_0 rest
    have hx1 : lx 1 * (lx 1 + lx (-1)) = lx 2 + 1 := by
      rw [mul_add, lx_mul, lx_mul]; norm_num; rfl
    have hx2 : A_1 * (-lx (-1)) = -(1 + lx (-1)) := by
      unfold A_1; rw [mul_neg, add_mul, one_mul, lx_mul]; norm_num; rw [lx_zero, add_comm]
    have hc1 : PowerSeries.C (lx 1) * PowerSeries.C (lx 1 + lx (-1)) = PowerSeries.C (lx 2 + 1) := by
      rw [← map_mul PowerSeries.C, hx1]
    have hc2 : PowerSeries.C A_1 * PowerSeries.C (-lx (-1)) = PowerSeries.C (-(1 + lx (-1))) := by
      rw [← map_mul PowerSeries.C, hx2]
    calc
      PowerSeries.C (lx 1) * (1 - PowerSeries.C (lx 1 + lx (-1)) * X) +
          PowerSeries.C A_1 * X * (PowerSeries.C (-lx (-1)) - 2 * PowerSeries.C A_1 * X * Q0_ser +
            X * PowerSeries.map (algebraMap ℚ L1) Q00_ser)
          = PowerSeries.C (lx 1) - (PowerSeries.C (lx 1) * PowerSeries.C (lx 1 + lx (-1))) * X +
              (PowerSeries.C A_1 * PowerSeries.C (-lx (-1))) * X +
              X ^ 2 * (-2 * PowerSeries.C (A_1 * A_1) * Q0_ser +
                PowerSeries.C A_1 * PowerSeries.map (algebraMap ℚ L1) Q00_ser) := by
            rw [map_mul PowerSeries.C]; ring
      _ = _ := by rw [hc1, hc2, map_neg, sq]; ring
  have hrest_nonneg : ∀ n i, i < 0 → (coeff n rest).coeff i = 0 := by
    intro n i hi
    unfold rest A_1
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h1 : (coeff n (-2 * PowerSeries.C ((1 + lx 1) ^ 2) * Q0_ser)).coeff i = 0 := by
      have hsm : -2 * PowerSeries.C ((1 + lx 1) ^ 2) * Q0_ser =
          PowerSeries.C (-((2 : ℚ) • (1 + lx 1) ^ 2)) * Q0_ser := by
        rw [show (2 : ℚ) • (1 + lx 1) ^ 2 = (1 + lx 1) ^ 2 + (1 + lx 1) ^ 2 by module,
          map_neg, map_add]
        ring
      rw [hsm, coeff_C_mul, neg_mul, smul_mul_assoc, AddMonoidAlgebra.coeff_neg,
        Finsupp.neg_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        AddMonoidAlgebra.coeff_mul, neg_eq_zero, smul_eq_zero_iff_right (by norm_num : (2 : ℚ) ≠ 0)]
      refine finsupp_sum_eq_zero fun m₁ hm₁ => finsupp_sum_eq_zero fun m₂ hm₂ => ?_
      split_ifs with heq
      · exfalso
        have hm1' : 0 ≤ m₁ := by
          by_contra hlt
          have hp : ((1 + lx 1) ^ 2).coeff m₁ = 0 := by
            rw [sq, add_mul, one_mul, mul_add, mul_one, lx_mul]
            simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx,
              if_neg (by omega : m₁ ≠ 0), if_neg (by omega : m₁ ≠ 1),
              if_neg (by omega : m₁ ≠ 1 + 1)]
            norm_num
          exact Finsupp.mem_support_iff.mp hm₁ hp
        have hm2' : 0 ≤ m₂ := by
          by_contra hlt
          exact Finsupp.mem_support_iff.mp hm₂ (by
            simp [Q0_ser, coeff_q0Poly, walkCount_eq_zero_of_lt_zero (Or.inl (by omega : m₂ < 0))])
        omega
      · rfl
    have h2 : (coeff n (PowerSeries.C (1 + lx 1) * PowerSeries.map (algebraMap ℚ L1) Q00_ser)).coeff i = 0 := by
      rw [coeff_C_mul, coeff_map, AddMonoidAlgebra.coeff_mul]
      refine finsupp_sum_eq_zero fun m₁ hm₁ => finsupp_sum_eq_zero fun m₂ hm₂ => ?_
      split_ifs with heq
      · exfalso
        have hm1' : 0 ≤ m₁ := by
          by_contra hlt
          have hp : (1 + lx 1).coeff m₁ = 0 := by
            simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx,
              if_neg (by omega : m₁ ≠ 0), if_neg (by omega : m₁ ≠ 1), add_zero]
          exact Finsupp.mem_support_iff.mp hm₁ hp
        have hm2' : 0 ≤ m₂ := by
          by_contra hlt
          have hp : (algebraMap ℚ L1 (coeff n Q00_ser)).coeff m₂ = 0 := by
            rw [coeff_algebraMap_L1, if_neg (by omega : m₂ ≠ 0)]
          exact Finsupp.mem_support_iff.mp hm₂ hp
        omega
      · rfl
    rw [h1, h2, add_zero]
  have hrest_zero : (PowerSeries.mk fun n => (coeff n rest).coeff 0) = -Q00_ser := by
    ext n
    rw [coeff_mk]
    unfold rest A_1
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h1 : (coeff n (-2 * PowerSeries.C ((1 + lx 1) ^ 2) * Q0_ser)).coeff 0 = -2 * coeff n Q00_ser := by
      have hsm : -2 * PowerSeries.C ((1 + lx 1) ^ 2) * Q0_ser =
          PowerSeries.C (-((2 : ℚ) • (1 + lx 1) ^ 2)) * Q0_ser := by
        rw [show (2 : ℚ) • (1 + lx 1) ^ 2 = (1 + lx 1) ^ 2 + (1 + lx 1) ^ 2 by module,
          map_neg, map_add]
        ring
      rw [hsm, coeff_C_mul, neg_mul, smul_mul_assoc, AddMonoidAlgebra.coeff_neg,
        Finsupp.neg_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        coeff_zero_L1_mul_of_nonneg]
      · have hc1 : ((1 + lx 1) ^ 2).coeff 0 = 1 := by
          rw [sq, add_mul, one_mul, mul_add, mul_one, lx_mul]
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx]
          norm_num
        have hc2 : (coeff n Q0_ser).coeff 0 = coeff n Q00_ser := by
          simp [Q0_ser, Q00_ser, coeff_q0Poly]
        rw [hc1, hc2]; ring
      · intro i hi
        rw [sq, add_mul, one_mul, mul_add, mul_one, lx_mul]
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx,
          if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 1), if_neg (by omega : i ≠ 1 + 1)]
        norm_num
      · intro i hi
        simp [Q0_ser, coeff_q0Poly, walkCount_eq_zero_of_lt_zero (Or.inl hi)]
    have h2 : (coeff n (PowerSeries.C (1 + lx 1) * PowerSeries.map (algebraMap ℚ L1) Q00_ser)).coeff 0 =
        coeff n Q00_ser := by
      rw [coeff_C_mul, coeff_map, coeff_zero_L1_mul_of_nonneg]
      · have hc1 : (1 + lx 1).coeff 0 = 1 := by
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx]
          norm_num
        have hc2 : (algebraMap ℚ L1 (coeff n Q00_ser)).coeff 0 = coeff n Q00_ser := by
          rw [coeff_algebraMap_L1, if_pos rfl]
        rw [hc1, hc2, one_mul]
      · intro i hi
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx,
          if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 1), add_zero]
      · intro i hi
        rw [coeff_algebraMap_L1, if_neg (by omega : i ≠ 0)]
    rw [h1, h2, LinearMap.map_neg]
    ring
  have hinner_ge : ∀ n i, i < -1 → (coeff n inner_ser).coeff i = 0 := by
    intro n i hi
    rw [hinner_eq, map_add, map_sub, map_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have ha : (coeff n (PowerSeries.C (lx 1))).coeff i = 0 := by
      cases n <;> simp [coeff_lx, show i ≠ 1 by omega]
    have hb : (coeff n (PowerSeries.C (lx 2 + 1) * X)).coeff i = 0 := by
      cases n with
      | zero => simp
      | succ n =>
        rw [mul_comm _ X, coeff_succ_X_mul, coeff_C]
        split_ifs with h0
        · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx,
            if_neg (by omega : i ≠ 2), if_neg (by omega : i ≠ 0), add_zero]
        · simp
    have hc : (coeff n (PowerSeries.C (1 + lx (-1)) * X)).coeff i = 0 := by
      cases n with
      | zero => simp
      | succ n =>
        rw [mul_comm _ X, coeff_succ_X_mul, coeff_C]
        split_ifs with h0
        · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx,
            if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ -1), add_zero]
        · simp
    have hd : (coeff n (X ^ 2 * rest)).coeff i = 0 := by
      rcases show n < 2 ∨ 2 ≤ n by omega with hlt | hle
      · have hdvd : X ^ 2 ∣ X ^ 2 * rest := dvd_mul_right _ _
        rw [X_pow_dvd_iff] at hdvd
        simp [hdvd n hlt]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [add_comm 2 k, coeff_X_pow_mul]
        exact hrest_nonneg k i (by omega)
    rw [ha, hb, hc, hd]; ring
  have hinner_neg1 : (PowerSeries.mk fun n => (coeff n inner_ser).coeff (-1)) = -X := by
    ext n
    rw [coeff_mk, hinner_eq, map_add, map_sub, map_sub, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have ha : (coeff n (PowerSeries.C (lx 1))).coeff (-1) = 0 := by
      cases n <;> simp [coeff_lx]
    have hb : (coeff n (PowerSeries.C (lx 2 + 1) * X)).coeff (-1) = 0 := by
      cases n with
      | zero => simp
      | succ n =>
        rw [mul_comm _ X, coeff_succ_X_mul, coeff_C]
        split_ifs
        · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx]
          norm_num
        · simp
    have hc : (coeff n (PowerSeries.C (1 + lx (-1)) * X)).coeff (-1) = coeff n X := by
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero =>
          rw [mul_comm _ X, coeff_succ_X_mul, coeff_C, if_pos rfl, coeff_X, if_pos rfl]
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx]
          norm_num
        | succ k =>
          rw [mul_comm _ X, coeff_succ_X_mul, coeff_C, if_neg (Nat.succ_ne_zero k), coeff_X,
            if_neg (by omega : k + 1 + 1 ≠ 1)]
          rfl
    have hd : (coeff n (X ^ 2 * rest)).coeff (-1) = 0 := by
      rcases show n < 2 ∨ 2 ≤ n by omega with hlt | hle
      · have hdvd : X ^ 2 ∣ X ^ 2 * rest := dvd_mul_right _ _
        rw [X_pow_dvd_iff] at hdvd
        simp [hdvd n hlt]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [add_comm 2 k, coeff_X_pow_mul]
        exact hrest_nonneg k (-1) (by omega)
    rw [ha, hb, hc, hd, LinearMap.map_neg]; ring
  have hinner_zero : (PowerSeries.mk fun n => (coeff n inner_ser).coeff 0) =
      -2 * X - X ^ 2 * Q00_ser := by
    ext n
    rw [coeff_mk, hinner_eq, map_add, map_sub, map_sub, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have ha : (coeff n (PowerSeries.C (lx 1))).coeff 0 = 0 := by
      cases n <;> simp [coeff_lx]
    have hb : (coeff n (PowerSeries.C (lx 2 + 1) * X)).coeff 0 = coeff n X := by
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero =>
          rw [mul_comm _ X, coeff_succ_X_mul, coeff_C, if_pos rfl, coeff_X, if_pos rfl]
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx]
          norm_num
        | succ k =>
          rw [mul_comm _ X, coeff_succ_X_mul, coeff_C, if_neg (Nat.succ_ne_zero k), coeff_X,
            if_neg (by omega : k + 1 + 1 ≠ 1)]
          rfl
    have hc : (coeff n (PowerSeries.C (1 + lx (-1)) * X)).coeff 0 = coeff n X := by
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero =>
          rw [mul_comm _ X, coeff_succ_X_mul, coeff_C, if_pos rfl, coeff_X, if_pos rfl]
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_L1, coeff_lx]
          norm_num
        | succ k =>
          rw [mul_comm _ X, coeff_succ_X_mul, coeff_C, if_neg (Nat.succ_ne_zero k), coeff_X,
            if_neg (by omega : k + 1 + 1 ≠ 1)]
          rfl
    have hd : (coeff n (X ^ 2 * rest)).coeff 0 = coeff n (-X ^ 2 * Q00_ser) := by
      rcases show n < 2 ∨ 2 ≤ n by omega with hlt | hle
      · have hdvd1 : X ^ 2 ∣ X ^ 2 * rest := dvd_mul_right _ _
        have hdvd2 : X ^ 2 ∣ -X ^ 2 * Q00_ser := by
          rw [neg_mul]; exact dvd_neg.mpr (dvd_mul_right _ _)
        rw [X_pow_dvd_iff] at hdvd1 hdvd2
        rw [hdvd1 n hlt, hdvd2 n hlt]
        simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [add_comm 2 k, coeff_X_pow_mul]
        have h0 := congrArg (coeff k) hrest_zero
        rw [coeff_mk, map_neg] at h0
        rw [neg_mul, map_neg, coeff_X_pow_mul, h0]
    have hlhs_d : coeff n (-X ^ 2 * Q00_ser) = -coeff n (X ^ 2 * Q00_ser) := by
      rw [neg_mul, LinearMap.map_neg]
    have hrhs : coeff n (-2 * X - X ^ 2 * Q00_ser) =
        -2 * coeff n X - coeff n (X ^ 2 * Q00_ser) := by
      rw [map_sub, neg_mul, LinearMap.map_neg,
        show (2 : ℚ⟦X⟧) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm, coeff_C_mul]
      ring
    rw [ha, hb, hc, hd, hlhs_d, hrhs]
    ring
  -- Now multiply by pinv (psqrt Dp) and then by U = D_Z * pinv ((1 - Z_ser)^2)!
  let V : L1⟦X⟧ := pinv (psqrt Dp) * inner_ser
  have hV_lt : ∀ n i, i < -1 → (coeff n V).coeff i = 0 := by
    intro n i hi
    unfold V
    rw [coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [AddMonoidAlgebra.coeff_mul]
    refine finsupp_sum_eq_zero fun m₁ hm₁ => finsupp_sum_eq_zero fun m₂ hm₂ => ?_
    split_ifs with heq
    · exfalso
      have hm1' : 0 ≤ m₁ := by
        by_contra hlt; exact Finsupp.mem_support_iff.mp hm₁ (hdp_nonneg p.1 m₁ (by omega))
      have hm2' : -1 ≤ m₂ := by
        by_contra hlt; exact Finsupp.mem_support_iff.mp hm₂ (hinner_ge p.2 m₂ (by omega))
      omega
    · rfl
  have hV_neg1 : (PowerSeries.mk fun n => (coeff n V).coeff (-1)) = -X := by
    ext n
    rw [coeff_mk]
    unfold V
    rw [coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (coeff p.1 (pinv (psqrt Dp)) * coeff p.2 inner_ser).coeff (-1) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (coeff p.1 (pinv (psqrt Dp))).coeff 0 * (coeff p.2 inner_ser).coeff (-1) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [AddMonoidAlgebra.coeff_mul]
      by_cases h0 : (0 : ℤ) ∈ (coeff p.1 (pinv (psqrt Dp))).coeff.support
      · rw [Finsupp.sum_eq_single 0]
        · by_cases hm1 : (-1 : ℤ) ∈ (coeff p.2 inner_ser).coeff.support
          · rw [Finsupp.sum_eq_single (-1)]
            · simp
            · intro m₂ _ hm2_ne; rw [if_neg (by omega)]
            · intro hnot; exact (Finsupp.mem_support_iff.mp hm1 hnot).elim
          · rw [Finsupp.notMem_support_iff.mp hm1, mul_zero, finsupp_sum_eq_zero]
            intro m₂ hm₂; rw [if_neg (fun heq => by apply hm1; convert hm₂ using 2; omega)]
        · intro m₁ hm₁ hm1_ne
          rw [finsupp_sum_eq_zero]
          intro m₂ hm₂
          split_ifs with heq
          · exfalso
            have hm1' : 0 < m₁ := by
              have hm1_ge : 0 ≤ m₁ := by
                by_contra hlt; exact hm₁ (hdp_nonneg p.1 m₁ (by omega))
              omega
            have hm2' : -1 ≤ m₂ := by
              by_contra hlt; exact Finsupp.mem_support_iff.mp hm₂ (hinner_ge p.2 m₂ (by omega))
            omega
          · rfl
        · intro hnot; exact (Finsupp.mem_support_iff.mp h0 hnot).elim
      · rw [Finsupp.notMem_support_iff.mp h0, zero_mul, finsupp_sum_eq_zero]
        intro m₁ hm₁; rw [finsupp_sum_eq_zero]; intro m₂ hm₂
        split_ifs with heq
        · exfalso
          have hm1' : 0 < m₁ := by
            rcases lt_trichotomy m₁ 0 with hlt | rfl | hgt
            · exact (Finsupp.mem_support_iff.mp hm₁ (hdp_nonneg p.1 m₁ hlt)).elim
            · exact (h0 hm₁).elim
            · exact hgt
          have hm2' : -1 ≤ m₂ := by
            by_contra hlt; exact Finsupp.mem_support_iff.mp hm₂ (hinner_ge p.2 m₂ (by omega))
          omega
        · rfl
    rw [hsum]
    have hmul := congrArg (coeff n) (show (PowerSeries.mk fun k => (coeff k (pinv (psqrt Dp))).coeff 0) *
        (PowerSeries.mk fun k => (coeff k inner_ser).coeff (-1)) = -X by
      rw [hdp_zero, hinner_neg1, one_mul])
    simpa [coeff_mul] using hmul
  have hV_zero : (PowerSeries.mk fun n => (coeff n V).coeff 0) = -X * (2 + X * Q00_ser + c_Z) := by
    ext n
    rw [coeff_mk]
    unfold V
    rw [coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (coeff p.1 (pinv (psqrt Dp)) * coeff p.2 inner_ser).coeff 0 =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((coeff p.1 (pinv (psqrt Dp))).coeff 0 * (coeff p.2 inner_ser).coeff 0 +
            (coeff p.1 (pinv (psqrt Dp))).coeff 1 * (coeff p.2 inner_ser).coeff (-1)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [AddMonoidAlgebra.coeff_mul]
      have hsum_m1 : ∀ m₁ ∈ (coeff p.1 (pinv (psqrt Dp))).coeff.support,
          ((coeff p.2 inner_ser).coeff.sum (fun m₂ r₂ =>
            if m₁ + m₂ = 0 then (coeff p.1 (pinv (psqrt Dp))).coeff m₁ * r₂ else 0)) =
          if m₁ = 0 then (coeff p.1 (pinv (psqrt Dp))).coeff 0 * (coeff p.2 inner_ser).coeff 0
          else if m₁ = 1 then (coeff p.1 (pinv (psqrt Dp))).coeff 1 * (coeff p.2 inner_ser).coeff (-1)
          else 0 := by
        intro m₁ hm₁
        rcases show m₁ < 0 ∨ m₁ = 0 ∨ m₁ = 1 ∨ 2 ≤ m₁ by omega with hlt | rfl | rfl | hge
        · exfalso; exact Finsupp.mem_support_iff.mp hm₁ (hdp_nonneg p.1 m₁ hlt)
        · simp only [↓reduceIte]
          by_cases h0' : (0 : ℤ) ∈ (coeff p.2 inner_ser).coeff.support
          · rw [Finsupp.sum_eq_single 0]
            · simp
            · intro m₂ _ hm2_ne; rw [if_neg (by omega)]
            · intro hnot; exact (Finsupp.mem_support_iff.mp h0' hnot).elim
          · rw [Finsupp.notMem_support_iff.mp h0', mul_zero, finsupp_sum_eq_zero]
            intro m₂ hm₂; rw [if_neg (fun heq => by apply h0'; convert hm₂ using 2; omega)]
        · simp only [show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
          by_cases hm1 : (-1 : ℤ) ∈ (coeff p.2 inner_ser).coeff.support
          · rw [Finsupp.sum_eq_single (-1)]
            · simp
            · intro m₂ _ hm2_ne; rw [if_neg (by omega)]
            · intro hnot; exact (Finsupp.mem_support_iff.mp hm1 hnot).elim
          · rw [Finsupp.notMem_support_iff.mp hm1, mul_zero, finsupp_sum_eq_zero]
            intro m₂ hm₂; rw [if_neg (fun heq => by apply hm1; convert hm₂ using 2; omega)]
        · rw [if_neg (by omega), if_neg (by omega), finsupp_sum_eq_zero]
          intro m₂ hm₂
          split_ifs with heq
          · exfalso
            have hm2' : -1 ≤ m₂ := by
              by_contra hlt; exact Finsupp.mem_support_iff.mp hm₂ (hinner_ge p.2 m₂ (by omega))
            omega
          · rfl
      change (∑ m₁ ∈ (coeff p.1 (pinv (psqrt Dp))).coeff.support, _) = _
      have hsum_split :
          (∑ m₁ ∈ (coeff p.1 (pinv (psqrt Dp))).coeff.support,
            if m₁ = 0 then (coeff p.1 (pinv (psqrt Dp))).coeff 0 * (coeff p.2 inner_ser).coeff 0
            else if m₁ = 1 then (coeff p.1 (pinv (psqrt Dp))).coeff 1 * (coeff p.2 inner_ser).coeff (-1)
            else 0) =
          (∑ m₁ ∈ (coeff p.1 (pinv (psqrt Dp))).coeff.support,
            if m₁ = 0 then (coeff p.1 (pinv (psqrt Dp))).coeff 0 * (coeff p.2 inner_ser).coeff 0 else 0) +
          (∑ m₁ ∈ (coeff p.1 (pinv (psqrt Dp))).coeff.support,
            if m₁ = 1 then (coeff p.1 (pinv (psqrt Dp))).coeff 1 * (coeff p.2 inner_ser).coeff (-1) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx0 : x = 0
        · simp only [if_pos hx0, if_neg (by omega : x ≠ 1), add_zero]
        · by_cases hx1 : x = 1
          · simp only [if_neg hx0, if_pos hx1, zero_add]
          · simp only [if_neg hx0, if_neg hx1, add_zero]
      rw [Finset.sum_congr rfl hsum_m1, hsum_split, Finset.sum_ite_eq', Finset.sum_ite_eq']
      by_cases h0m : (0 : ℤ) ∈ (coeff p.1 (pinv (psqrt Dp))).coeff.support <;>
        by_cases h1m : (1 : ℤ) ∈ (coeff p.1 (pinv (psqrt Dp))).coeff.support
      · rw [if_pos h0m, if_pos h1m]
      · rw [if_pos h0m, if_neg h1m, Finsupp.notMem_support_iff.mp h1m, zero_mul, add_zero]
      · rw [if_neg h0m, if_pos h1m, Finsupp.notMem_support_iff.mp h0m, zero_mul, zero_add]
      · rw [if_neg h0m, if_neg h1m, Finsupp.notMem_support_iff.mp h0m,
          Finsupp.notMem_support_iff.mp h1m, zero_mul, zero_mul, add_zero]
    rw [hsum]
    have hmul := congrArg (coeff n) (show
        (PowerSeries.mk fun k => (coeff k (pinv (psqrt Dp))).coeff 0) *
          (PowerSeries.mk fun k => (coeff k inner_ser).coeff 0) +
        (PowerSeries.mk fun k => (coeff k (pinv (psqrt Dp))).coeff 1) *
          (PowerSeries.mk fun k => (coeff k inner_ser).coeff (-1)) =
        -X * (2 + X * Q00_ser + c_Z) by
      rw [hdp_zero, hinner_zero, hdp_one, hinner_neg1]
      ring)
    simpa [coeff_mul, Finset.sum_add_distrib] using hmul
  -- Finally multiply V by U = D_Z * pinv ((1 - Z_ser)^2)!
  let U : ℚ⟦X⟧ := D_Z * pinv ((1 - Z_ser) ^ 2)
  have hU_mul_X : U * X = Z_ser := by
    unfold U
    have h1mz_cc : constantCoeff ((1 - Z_ser) ^ 2) = 1 := by simp [constantCoeff_Z_ser]
    calc
      D_Z * pinv ((1 - Z_ser) ^ 2) * X
          = (X * D_Z) * pinv ((1 - Z_ser) ^ 2) := by ring
      _ = Z_ser * ((1 - Z_ser) ^ 2 * pinv ((1 - Z_ser) ^ 2)) := by rw [← Z_ser_eq]; ring
      _ = Z_ser := by rw [mul_pinv h1mz_cc, mul_one]
  have hrhs_eq : rhs_Z = PowerSeries.map (algebraMap ℚ L1) U * V := by
    unfold rhs_Z V U
    have h1 : DZL * pinv ((1 - ZL) ^ 2) = PowerSeries.map (algebraMap ℚ L1) (D_Z * pinv ((1 - Z_ser) ^ 2)) := by
      unfold DZL ZL
      rw [show (1 - PowerSeries.map (algebraMap ℚ L1) Z_ser) ^ 2 =
          PowerSeries.map (algebraMap ℚ L1) ((1 - Z_ser) ^ 2) by
        simp only [map_pow, map_sub, map_one]]
      rw [← map_pinv (algebraMap ℚ L1) (by simp [constantCoeff_Z_ser]), map_mul]
    rw [h1, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro n i hi
    rw [hrhs_eq]
    have h0 := congrArg (coeff n) (coeffX_map_mul U V i)
    have hVi : (PowerSeries.mk fun k => (coeff k V).coeff i) = 0 := by
      ext k; simp [hV_lt k i hi]
    rw [hVi, mul_zero, coeff_mk, map_zero] at h0
    exact h0
  · rw [hrhs_eq, coeffX_map_mul U V (-1), hV_neg1]
    calc
      U * -X = -(U * X) := by ring
      _ = -Z_ser := by rw [hU_mul_X]
  · rw [hrhs_eq, coeffX_map_mul U V 0, hV_zero]
    calc
      U * (-X * (2 + X * Q00_ser + c_Z)) = -(U * X) * (2 + X * Q00_ser + c_Z) := by ring
      _ = -Z_ser * (2 + X * Q00_ser + c_Z) := by rw [hU_mul_X]

private def A_ser : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (OMA.S_oeis_a151323.a n : ℚ)

private def F_ser : ℚ⟦X⟧ := 1 + 2 * X * A_ser

private lemma X_Q00_eq :
    X * Q00_ser = Z_ser * (1 - 2 * Z_ser - Z_ser ^ 2) * pinv ((1 - Z_ser) ^ 2) := by
  have h0_l := coeff_lhs_Z_bounds.2.2
  have h0_r := coeff_rhs_Z_bounds.2.2
  have heq : -c_Z - X * Q00_ser = -Z_ser * (2 + X * Q00_ser + c_Z) := by
    rw [← h0_l, ← h0_r, lhs_Z_eq_rhs_Z]
  have h1mz_cc : constantCoeff (1 - Z_ser) = 1 := by simp [constantCoeff_Z_ser]
  have hc_mul : c_Z * (1 - Z_ser) ^ 2 = Z_ser * (1 + Z_ser ^ 2) := by
    unfold c_Z
    calc
      Z_ser * (1 + Z_ser ^ 2) * pinv ((1 - Z_ser) ^ 2) * (1 - Z_ser) ^ 2
          = Z_ser * (1 + Z_ser ^ 2) * ((1 - Z_ser) ^ 2 * pinv ((1 - Z_ser) ^ 2)) := by ring
      _ = Z_ser * (1 + Z_ser ^ 2) := by rw [mul_pinv (by simp [constantCoeff_Z_ser]), mul_one]
  have hclear : (1 - Z_ser) ^ 2 * (1 - Z_ser) * (X * Q00_ser) =
      (1 - Z_ser) * (Z_ser * (1 - 2 * Z_ser - Z_ser ^ 2)) := by
    have heq2 : (1 - Z_ser) * (X * Q00_ser) = 2 * Z_ser - (1 - Z_ser) * c_Z := by
      linear_combination -heq
    calc
      (1 - Z_ser) ^ 2 * (1 - Z_ser) * (X * Q00_ser)
          = (1 - Z_ser) ^ 2 * ((1 - Z_ser) * (X * Q00_ser)) := by ring
      _ = (1 - Z_ser) ^ 2 * (2 * Z_ser) - (1 - Z_ser) * (c_Z * (1 - Z_ser) ^ 2) := by
            rw [heq2]; ring
      _ = (1 - Z_ser) ^ 2 * (2 * Z_ser) - (1 - Z_ser) * (Z_ser * (1 + Z_ser ^ 2)) := by
            rw [hc_mul]
      _ = (1 - Z_ser) * (Z_ser * (1 - 2 * Z_ser - Z_ser ^ 2)) := by ring
  have h1 : (1 - Z_ser) * ((1 - Z_ser) ^ 2 * (X * Q00_ser)) =
      (1 - Z_ser) * (Z_ser * (1 - 2 * Z_ser - Z_ser ^ 2)) := by
    linear_combination hclear
  have h2 := pinv_mul_eq_one_cancel h1mz_cc h1
  calc
    X * Q00_ser = ((1 - Z_ser) ^ 2 * (X * Q00_ser)) * pinv ((1 - Z_ser) ^ 2) := by
          rw [mul_comm ((1 - Z_ser) ^ 2), mul_assoc, mul_pinv (by simp [constantCoeff_Z_ser]), mul_one]
    _ = Z_ser * (1 - 2 * Z_ser - Z_ser ^ 2) * pinv ((1 - Z_ser) ^ 2) := by rw [h2]

private lemma rhs_Z_explicit :
    rhs_Z = PowerSeries.map (algebraMap ℚ L1) (-c_Z - X * Q00_ser) + PowerSeries.C (lx 1) -
      PowerSeries.map (algebraMap ℚ L1) Z_ser * PowerSeries.C (lx (-1)) := by
  ext n i
  rcases show i < -1 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ 1 < i by omega with hlt | rfl | rfl | rfl | hgt
  · have hl := coeff_rhs_Z_bounds.1 n i hlt
    rw [hl]
    symm
    rw [map_sub, map_add, coeff_map, coeff_mul_C, coeff_map, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have ha : (algebraMap ℚ L1 (coeff n (-c_Z - X * Q00_ser))).coeff i = 0 := by
      rw [coeff_algebraMap_L1, if_neg (by omega : i ≠ 0)]
    have hb : (coeff n (PowerSeries.C (lx 1))).coeff i = 0 := by
      cases n <;> simp [coeff_lx, show i ≠ 1 by omega]
    have hc : (algebraMap ℚ L1 (coeff n Z_ser) * lx (-1)).coeff i = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_lx, if_neg (by omega : i ≠ -1),
        smul_zero]
    rw [ha, hb, hc]; ring
  · have h0 := congrArg (coeff n) coeff_rhs_Z_bounds.2.1
    rw [coeff_mk, LinearMap.map_neg] at h0
    rw [h0]
    symm
    rw [map_sub, map_add, coeff_map, coeff_mul_C, coeff_map, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have ha : (algebraMap ℚ L1 (coeff n (-c_Z - X * Q00_ser))).coeff (-1) = 0 := by
      rw [coeff_algebraMap_L1, if_neg (by decide)]
    have hb : (coeff n (PowerSeries.C (lx 1))).coeff (-1) = 0 := by
      cases n <;> simp [coeff_lx]
    have hc : (algebraMap ℚ L1 (coeff n Z_ser) * lx (-1)).coeff (-1) = coeff n Z_ser := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_lx, if_pos rfl, smul_eq_mul,
        mul_one]
    rw [ha, hb, hc]; ring
  · have h0 := congrArg (coeff n) coeff_lhs_Z_bounds.2.2
    rw [coeff_mk, lhs_Z_eq_rhs_Z] at h0
    rw [h0]
    symm
    rw [map_sub, map_add, coeff_map, coeff_mul_C, coeff_map, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have ha : (algebraMap ℚ L1 (coeff n (-c_Z - X * Q00_ser))).coeff 0 =
        coeff n (-c_Z - X * Q00_ser) := by
      rw [coeff_algebraMap_L1, if_pos rfl]
    have hb : (coeff n (PowerSeries.C (lx 1))).coeff 0 = 0 := by
      cases n <;> simp [coeff_lx]
    have hc : (algebraMap ℚ L1 (coeff n Z_ser) * lx (-1)).coeff 0 = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_lx, if_neg (by decide), smul_zero]
    rw [ha, hb, hc]; ring
  · have h0 := congrArg (coeff n) coeff_lhs_Z_bounds.2.1
    rw [coeff_mk, lhs_Z_eq_rhs_Z] at h0
    rw [h0]
    symm
    rw [map_sub, map_add, coeff_map, coeff_mul_C, coeff_map, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have ha : (algebraMap ℚ L1 (coeff n (-c_Z - X * Q00_ser))).coeff 1 = 0 := by
      rw [coeff_algebraMap_L1, if_neg (by decide)]
    have hb : (coeff n (PowerSeries.C (lx 1))).coeff 1 = coeff n (1 : ℚ⟦X⟧) := by
      cases n <;> simp [coeff_lx]
    have hc : (algebraMap ℚ L1 (coeff n Z_ser) * lx (-1)).coeff 1 = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_lx, if_neg (by decide), smul_zero]
    rw [ha, hb, hc]; ring
  · have hl := coeff_lhs_Z_bounds.1 n i hgt
    rw [lhs_Z_eq_rhs_Z] at hl
    rw [hl]
    symm
    rw [map_sub, map_add, coeff_map, coeff_mul_C, coeff_map, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have ha : (algebraMap ℚ L1 (coeff n (-c_Z - X * Q00_ser))).coeff i = 0 := by
      rw [coeff_algebraMap_L1, if_neg (by omega : i ≠ 0)]
    have hb : (coeff n (PowerSeries.C (lx 1))).coeff i = 0 := by
      cases n <;> simp [coeff_lx, show i ≠ 1 by omega]
    have hc : (algebraMap ℚ L1 (coeff n Z_ser) * lx (-1)).coeff i = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_lx, if_neg (by omega : i ≠ -1),
        smul_zero]
    rw [ha, hb, hc]; ring

private lemma gf_eq : F_ser ^ 4 * (1 - 6 * X) = 1 + 2 * X := by
  let R_ser : ℚ⟦X⟧ := PowerSeries.map eval1 Q0_ser
  have hA_eq : PowerSeries.map eval11 Q_ser = A_ser := by
    ext n
    simp [Q_ser, A_ser, eval11_qPoly]
  have hk11 := congrArg (PowerSeries.map eval11) kernel_eq
  have heval11_stepS : eval11 stepS = 6 := by
    unfold stepS
    simp only [map_add, eval11_lxy]
    norm_num
  have heval11_1x : eval11 (1 + lxy 1 0) = 2 := by simp; norm_num
  have heval11_1y : eval11 (1 + lxy 0 1) = 2 := by simp; norm_num
  have halg11 : eval11.comp (algebraMap ℚ L2) = RingHom.id ℚ := by ext; simp
  have hemb11_y : eval11.comp embedY = eval1 := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro r; simp
    · intro j
      unfold embedY
      rw [RingHom.comp_apply, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      exact (eval11_lxy 0 j).trans (by simp)
  simp only [map_mul, map_sub, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
    map_map_eq, eval11_comp_embedL, hemb11_y, halg11, PowerSeries.map_id,
    id_eq, eval11_lxy, hA_eq] at hk11
  have hK11 : PowerSeries.map eval11 K_ser = 1 - 6 * X := by
    unfold K_ser
    simp only [map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, heval11_stepS]
    simp [show (PowerSeries.C (6 : ℚ) : ℚ⟦X⟧) = 6 from rfl]
  rw [hK11] at hk11
  have hA_rel : (1 - 6 * X) * A_ser = 1 - X * (4 * R_ser - Q00_ser) := by
    have hk11' : (1 - 6 * X) * A_ser = 1 - 4 * X * R_ser + X * Q00_ser := by
      dsimp only [R_ser]
      linear_combination hk11
    linear_combination hk11'
  have hF_inner : 1 - 4 * X - 2 * X ^ 2 * (4 * R_ser - Q00_ser) = (1 - 6 * X) * F_ser := by
    unfold F_ser
    calc
      1 - 4 * X - 2 * X ^ 2 * (4 * R_ser - Q00_ser)
          = 1 - 4 * X - 2 * X * (X * (4 * R_ser - Q00_ser)) := by ring
      _ = 1 - 4 * X - 2 * X * (1 - (1 - 6 * X) * A_ser) := by
            have h' : X * (4 * R_ser - Q00_ser) = 1 - (1 - 6 * X) * A_ser := by
              linear_combination hA_rel
            rw [h']
      _ = (1 - 6 * X) * (1 + 2 * X * A_ser) := by ring
  -- Now evaluate rhs_Z_explicit via eval1!
  have halg1 : eval1.comp (algebraMap ℚ L1) = RingHom.id ℚ := by ext; simp
  have hrhs1 := congrArg (PowerSeries.map eval1) rhs_Z_explicit
  have heval1_inner : PowerSeries.map eval1 inner_ser = (1 - 6 * X) * F_ser := by
    unfold inner_ser R0_ser A_0 A_1
    have hR : PowerSeries.map eval1 Q0_ser = R_ser := rfl
    simp only [map_add, map_sub, map_neg, map_mul, map_one, map_ofNat, PowerSeries.map_C,
      PowerSeries.map_X, map_map_eq, halg1, PowerSeries.map_id, id_eq, eval1_lx, hR]
    rw [← hF_inner]
    ring
  have hDp1 : PowerSeries.map eval1 Dp = 1 - 2 * c_Z + Z_ser ^ 2 := by
    rw [Dp_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_C,
      eval1_lx, cZL, ZL, map_map_eq, halg1, PowerSeries.map_id, id_eq]
    ring
  have hDp1_cc : constantCoeff (1 - 2 * c_Z + Z_ser ^ 2) = 1 := by
    simp [constantCoeff_c_Z, constantCoeff_Z_ser]
  have hsDp1 : PowerSeries.map eval1 (pinv (psqrt Dp)) = pinv (psqrt (1 - 2 * c_Z + Z_ser ^ 2)) := by
    rw [map_pinv eval1 (constantCoeff_psqrt constantCoeff_Dp),
      psqrt_map eval1 halg1 constantCoeff_Dp, hDp1]
  have hrhs_eval1 : D_Z * pinv ((1 - Z_ser) ^ 2) * pinv (psqrt (1 - 2 * c_Z + Z_ser ^ 2)) *
      ((1 - 6 * X) * F_ser) = 1 - Z_ser - c_Z - X * Q00_ser := by
    have hr' := hrhs1
    unfold rhs_Z at hr'
    have h1mz : PowerSeries.map eval1 ((1 - ZL) ^ 2) = (1 - Z_ser) ^ 2 := by
      simp [ZL, map_map_eq, halg1]
    have hDZ1 : PowerSeries.map eval1 DZL = D_Z := by
      simp [DZL, map_map_eq, halg1]
    rw [map_mul, map_mul, map_mul, map_pinv eval1 (by simp [constantCoeff_ZL]), h1mz, hDZ1,
      hsDp1, heval1_inner, map_sub, map_add, map_map_eq, halg1, PowerSeries.map_id, id_eq,
      PowerSeries.map_C, eval1_lx, map_mul, map_map_eq, halg1, PowerSeries.map_id, id_eq,
      PowerSeries.map_C, eval1_lx, show (PowerSeries.C (1 : ℚ) : ℚ⟦X⟧) = 1 from rfl] at hr'
    linear_combination hr'
  have h1mz_cc : constantCoeff ((1 - Z_ser) ^ 2) = 1 := by simp [constantCoeff_Z_ser]
  have h1mz1_cc : constantCoeff (1 - Z_ser) = 1 := by simp [constantCoeff_Z_ser]
  have hval_num : (1 - Z_ser) * (1 - Z_ser - c_Z - X * Q00_ser) = 1 - 4 * Z_ser + Z_ser ^ 2 := by
    rw [X_Q00_eq]
    have hc_mul : c_Z * (1 - Z_ser) ^ 2 = Z_ser * (1 + Z_ser ^ 2) := by
      unfold c_Z
      calc
        Z_ser * (1 + Z_ser ^ 2) * pinv ((1 - Z_ser) ^ 2) * (1 - Z_ser) ^ 2
            = Z_ser * (1 + Z_ser ^ 2) * ((1 - Z_ser) ^ 2 * pinv ((1 - Z_ser) ^ 2)) := by ring
        _ = Z_ser * (1 + Z_ser ^ 2) := by rw [mul_pinv h1mz_cc, mul_one]
    have hmul_c : (1 - Z_ser) ^ 2 * ((1 - Z_ser) * (1 - Z_ser - c_Z -
        Z_ser * (1 - 2 * Z_ser - Z_ser ^ 2) * pinv ((1 - Z_ser) ^ 2))) =
        (1 - Z_ser) ^ 2 * (1 - 4 * Z_ser + Z_ser ^ 2) := by
      calc
        (1 - Z_ser) ^ 2 * ((1 - Z_ser) * (1 - Z_ser - c_Z -
            Z_ser * (1 - 2 * Z_ser - Z_ser ^ 2) * pinv ((1 - Z_ser) ^ 2)))
            = (1 - Z_ser) ^ 4 - (1 - Z_ser) * (c_Z * (1 - Z_ser) ^ 2) -
              (1 - Z_ser) * Z_ser * (1 - 2 * Z_ser - Z_ser ^ 2) *
                ((1 - Z_ser) ^ 2 * pinv ((1 - Z_ser) ^ 2)) := by ring
        _ = (1 - Z_ser) ^ 4 - (1 - Z_ser) * (Z_ser * (1 + Z_ser ^ 2)) -
              (1 - Z_ser) * Z_ser * (1 - 2 * Z_ser - Z_ser ^ 2) := by
            rw [hc_mul, mul_pinv h1mz_cc, mul_one]
        _ = (1 - Z_ser) ^ 2 * (1 - 4 * Z_ser + Z_ser ^ 2) := by ring
    exact pinv_mul_eq_one_cancel h1mz_cc hmul_c
  have hcleared : D_Z * ((1 - 6 * X) * F_ser) =
      (1 - Z_ser) * (1 - 4 * Z_ser + Z_ser ^ 2) * psqrt (1 - 2 * c_Z + Z_ser ^ 2) := by
    have hm := congrArg ((1 - Z_ser) ^ 2 * psqrt (1 - 2 * c_Z + Z_ser ^ 2) * ·) hrhs_eval1
    have hps_cc : constantCoeff (psqrt (1 - 2 * c_Z + Z_ser ^ 2)) = 1 :=
      constantCoeff_psqrt hDp1_cc
    calc
      D_Z * ((1 - 6 * X) * F_ser)
          = (D_Z * ((1 - Z_ser) ^ 2 * pinv ((1 - Z_ser) ^ 2))) *
              (psqrt (1 - 2 * c_Z + Z_ser ^ 2) * pinv (psqrt (1 - 2 * c_Z + Z_ser ^ 2))) *
              ((1 - 6 * X) * F_ser) := by
            rw [mul_pinv h1mz_cc, mul_pinv hps_cc, mul_one, mul_one]
      _ = (1 - Z_ser) ^ 2 * psqrt (1 - 2 * c_Z + Z_ser ^ 2) *
            (D_Z * pinv ((1 - Z_ser) ^ 2) * pinv (psqrt (1 - 2 * c_Z + Z_ser ^ 2)) *
              ((1 - 6 * X) * F_ser)) := by ring
      _ = (1 - Z_ser) ^ 2 * psqrt (1 - 2 * c_Z + Z_ser ^ 2) * (1 - Z_ser - c_Z - X * Q00_ser) := hm
      _ = (1 - Z_ser) * ((1 - Z_ser) * (1 - Z_ser - c_Z - X * Q00_ser)) *
            psqrt (1 - 2 * c_Z + Z_ser ^ 2) := by ring
      _ = _ := by rw [hval_num]
  have hsq1 := congrArg (· ^ 2) hcleared
  have hDp_cleared : (1 - Z_ser) ^ 2 * (1 - 2 * c_Z + Z_ser ^ 2) =
      (1 + Z_ser ^ 2) * (1 - 4 * Z_ser + Z_ser ^ 2) := by
    have hc_mul : c_Z * (1 - Z_ser) ^ 2 = Z_ser * (1 + Z_ser ^ 2) := by
      unfold c_Z
      calc
        Z_ser * (1 + Z_ser ^ 2) * pinv ((1 - Z_ser) ^ 2) * (1 - Z_ser) ^ 2
            = Z_ser * (1 + Z_ser ^ 2) * ((1 - Z_ser) ^ 2 * pinv ((1 - Z_ser) ^ 2)) := by ring
        _ = Z_ser * (1 + Z_ser ^ 2) := by rw [mul_pinv h1mz_cc, mul_one]
    calc
      (1 - Z_ser) ^ 2 * (1 - 2 * c_Z + Z_ser ^ 2)
          = (1 - Z_ser) ^ 2 - 2 * (c_Z * (1 - Z_ser) ^ 2) + Z_ser ^ 2 * (1 - Z_ser) ^ 2 := by ring
      _ = (1 - Z_ser) ^ 2 - 2 * (Z_ser * (1 + Z_ser ^ 2)) + Z_ser ^ 2 * (1 - Z_ser) ^ 2 := by
            rw [hc_mul]
      _ = (1 + Z_ser ^ 2) * (1 - 4 * Z_ser + Z_ser ^ 2) := by ring
  have hDZ_m6 : D_Z * (1 - 6 * X) = (1 - 4 * Z_ser + Z_ser ^ 2) ^ 2 := by
    have h6 : 6 * (X * D_Z) = 6 * (Z_ser * (1 - Z_ser) ^ 2) := congrArg (6 * ·) Z_ser_eq.symm
    calc
      D_Z * (1 - 6 * X) = D_Z - 6 * (X * D_Z) := by ring
      _ = (1 - 2 * Z_ser + 6 * Z_ser ^ 2 - 2 * Z_ser ^ 3 + Z_ser ^ 4) -
            6 * (Z_ser * (1 - Z_ser) ^ 2) := by unfold D_Z at *; linear_combination -h6
      _ = (1 - 4 * Z_ser + Z_ser ^ 2) ^ 2 := by ring
  have hDZ_p2 : D_Z * (1 + 2 * X) = (1 + Z_ser ^ 2) ^ 2 := by
    have h2 : 2 * (X * D_Z) = 2 * (Z_ser * (1 - Z_ser) ^ 2) := congrArg (2 * ·) Z_ser_eq.symm
    calc
      D_Z * (1 + 2 * X) = D_Z + 2 * (X * D_Z) := by ring
      _ = (1 - 2 * Z_ser + 6 * Z_ser ^ 2 - 2 * Z_ser ^ 3 + Z_ser ^ 4) +
            2 * (Z_ser * (1 - Z_ser) ^ 2) := by unfold D_Z at *; linear_combination h2
      _ = (1 + Z_ser ^ 2) ^ 2 := by ring
  have hquad : (1 - 4 * Z_ser + Z_ser ^ 2) ^ 3 * ((1 - 4 * Z_ser + Z_ser ^ 2) * F_ser ^ 2) =
      (1 - 4 * Z_ser + Z_ser ^ 2) ^ 3 * (1 + Z_ser ^ 2) := by
    calc
      (1 - 4 * Z_ser + Z_ser ^ 2) ^ 3 * ((1 - 4 * Z_ser + Z_ser ^ 2) * F_ser ^ 2)
          = ((1 - 4 * Z_ser + Z_ser ^ 2) ^ 2) ^ 2 * F_ser ^ 2 := by ring
      _ = (D_Z * (1 - 6 * X)) ^ 2 * F_ser ^ 2 := by rw [hDZ_m6]
      _ = (D_Z * ((1 - 6 * X) * F_ser)) ^ 2 := by ring
      _ = ((1 - Z_ser) * (1 - 4 * Z_ser + Z_ser ^ 2) * psqrt (1 - 2 * c_Z + Z_ser ^ 2)) ^ 2 := hsq1
      _ = ((1 - Z_ser) ^ 2 * (psqrt (1 - 2 * c_Z + Z_ser ^ 2) ^ 2)) *
            (1 - 4 * Z_ser + Z_ser ^ 2) ^ 2 := by ring
      _ = ((1 - Z_ser) ^ 2 * (1 - 2 * c_Z + Z_ser ^ 2)) * (1 - 4 * Z_ser + Z_ser ^ 2) ^ 2 := by
            rw [psqrt_sq hDp1_cc]
      _ = ((1 + Z_ser ^ 2) * (1 - 4 * Z_ser + Z_ser ^ 2)) * (1 - 4 * Z_ser + Z_ser ^ 2) ^ 2 := by
            rw [hDp_cleared]
      _ = (1 - 4 * Z_ser + Z_ser ^ 2) ^ 3 * (1 + Z_ser ^ 2) := by ring
  have hF2 : (1 - 4 * Z_ser + Z_ser ^ 2) * F_ser ^ 2 = 1 + Z_ser ^ 2 :=
    pinv_mul_eq_one_cancel (by simp [constantCoeff_Z_ser]) hquad
  have hsq2 := congrArg (· ^ 2) hF2
  have hfinal : D_Z * (F_ser ^ 4 * (1 - 6 * X)) = D_Z * (1 + 2 * X) := by
    calc
      D_Z * (F_ser ^ 4 * (1 - 6 * X)) = (D_Z * (1 - 6 * X)) * F_ser ^ 4 := by ring
      _ = (1 - 4 * Z_ser + Z_ser ^ 2) ^ 2 * F_ser ^ 4 := by rw [hDZ_m6]
      _ = ((1 - 4 * Z_ser + Z_ser ^ 2) * F_ser ^ 2) ^ 2 := by ring
      _ = (1 + Z_ser ^ 2) ^ 2 := hsq2
      _ = D_Z * (1 + 2 * X) := hDZ_p2.symm
  exact pinv_mul_eq_one_cancel constantCoeff_D_Z hfinal

private lemma recurrence_of_gf :
    ∀ n : ℕ, 2 ≤ n →
      ((n : ℤ) + 1) * OMA.S_oeis_a151323.a n -
        2 * (2 * n + 1) * OMA.S_oeis_a151323.a (n - 1) -
        12 * ((n : ℤ) - 1) * OMA.S_oeis_a151323.a (n - 2) = 0 := by
  have hgf := gf_eq
  have hderiv := congrArg (d⁄dX ℚ) hgf
  have hdl : d⁄dX ℚ (F_ser ^ 4 * (1 - 6 * X)) =
      4 * F_ser ^ 3 * d⁄dX ℚ F_ser * (1 - 6 * X) - 6 * F_ser ^ 4 := by
    rw [Derivation.leibniz, derivative_pow, (derivative ℚ).map_sub, derivative_one,
      show (6 : ℚ⟦X⟧) * X = PowerSeries.C 6 * X by rw [map_ofNat],
      Derivation.leibniz, derivative_C, derivative_X, map_ofNat]
    simp only [Nat.cast_ofNat, smul_eq_mul]
    ring
  have hdr : d⁄dX ℚ (1 + 2 * X : ℚ⟦X⟧) = 2 := by
    rw [(derivative ℚ).map_add, derivative_one,
      show (2 : ℚ⟦X⟧) * X = PowerSeries.C 2 * X by rw [map_ofNat],
      Derivation.leibniz, derivative_C, derivative_X, map_ofNat]
    simp only [smul_eq_mul]
    ring
  rw [hdl, hdr] at hderiv
  have hode1 : 4 * (1 + 2 * X) * (1 - 6 * X) * d⁄dX ℚ F_ser = 8 * F_ser := by
    calc
      4 * (1 + 2 * X) * (1 - 6 * X) * d⁄dX ℚ F_ser
          = 4 * (F_ser ^ 4 * (1 - 6 * X)) * (1 - 6 * X) * d⁄dX ℚ F_ser := by rw [hgf]
      _ = F_ser * (1 - 6 * X) * (4 * F_ser ^ 3 * d⁄dX ℚ F_ser * (1 - 6 * X)) := by ring
      _ = F_ser * (1 - 6 * X) * (2 + 6 * F_ser ^ 4) := by
            rw [show 4 * F_ser ^ 3 * d⁄dX ℚ F_ser * (1 - 6 * X) = 2 + 6 * F_ser ^ 4 by
              linear_combination hderiv]
      _ = 2 * F_ser * (1 - 6 * X) + 6 * F_ser * (F_ser ^ 4 * (1 - 6 * X)) := by ring
      _ = 2 * F_ser * (1 - 6 * X) + 6 * F_ser * (1 + 2 * X) := by rw [hgf]
      _ = 8 * F_ser := by ring
  have hFd : d⁄dX ℚ F_ser = 2 * (A_ser + X * d⁄dX ℚ A_ser) := by
    unfold F_ser
    rw [(derivative ℚ).map_add, derivative_one, zero_add,
      show (2 : ℚ⟦X⟧) * X * A_ser = PowerSeries.C 2 * (X * A_ser) by rw [map_ofNat]; ring,
      Derivation.leibniz, derivative_C, Derivation.leibniz, derivative_X, map_ofNat]
    simp only [smul_eq_mul]
    ring
  have hode2 : 8 * ((1 - 4 * X - 12 * X ^ 2) * (A_ser + X * d⁄dX ℚ A_ser)) = 8 * F_ser := by
    calc
      8 * ((1 - 4 * X - 12 * X ^ 2) * (A_ser + X * d⁄dX ℚ A_ser))
          = 4 * (1 + 2 * X) * (1 - 6 * X) * (2 * (A_ser + X * d⁄dX ℚ A_ser)) := by ring
      _ = 4 * (1 + 2 * X) * (1 - 6 * X) * d⁄dX ℚ F_ser := by rw [← hFd]
      _ = 8 * F_ser := hode1
  have hode : (1 - 4 * X - 12 * X ^ 2) * (A_ser + X * d⁄dX ℚ A_ser) = 1 + 2 * X * A_ser := by
    have h8 := congrArg ((1 / 8 : ℚ) • ·) hode2
    have h8' : ∀ p : ℚ⟦X⟧, (1 / 8 : ℚ) • ((8 : ℚ⟦X⟧) * p) = p := by
      intro p
      rw [show (8 : ℚ⟦X⟧) * p = (8 : ℚ) • p by
        rw [Algebra.smul_def]; simp only [map_ofNat], ← mul_smul]
      norm_num
    rw [h8', h8'] at h8
    simpa [F_ser] using h8
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2 m]
  have hcoeff := congrArg (coeff (m + 2)) hode
  have hA_d : ∀ k : ℕ, coeff k (A_ser + X * d⁄dX ℚ A_ser) =
      ((k : ℚ) + 1) * (OMA.S_oeis_a151323.a k : ℚ) := by
    intro k
    cases k with
    | zero => simp [A_ser]
    | succ k =>
      simp only [map_add, coeff_succ_X_mul, coeff_derivative, A_ser, coeff_mk, Nat.cast_add,
        Nat.cast_one]
      ring
  have hL : coeff (m + 2) ((1 - 4 * X - 12 * X ^ 2) * (A_ser + X * d⁄dX ℚ A_ser)) =
      (((m : ℚ) + 3) * (OMA.S_oeis_a151323.a (m + 2) : ℚ) -
        4 * ((m : ℚ) + 2) * (OMA.S_oeis_a151323.a (m + 1) : ℚ) -
        12 * ((m : ℚ) + 1) * (OMA.S_oeis_a151323.a m : ℚ)) := by
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub,
      show (4 : ℚ⟦X⟧) * X * (A_ser + X * d⁄dX ℚ A_ser) =
        PowerSeries.C 4 * (X * (A_ser + X * d⁄dX ℚ A_ser)) by rw [map_ofNat]; ring,
      show (12 : ℚ⟦X⟧) * X ^ 2 * (A_ser + X * d⁄dX ℚ A_ser) =
        PowerSeries.C 12 * (X ^ 2 * (A_ser + X * d⁄dX ℚ A_ser)) by rw [map_ofNat]; ring,
      coeff_C_mul, coeff_C_mul, show m + 2 = m + 1 + 1 by ring, coeff_succ_X_mul,
      show m + 1 + 1 = m + 2 by ring, coeff_X_pow_mul, hA_d, hA_d, hA_d]
    push_cast
    ring
  have hR : coeff (m + 2) (1 + 2 * X * A_ser) =
      2 * (OMA.S_oeis_a151323.a (m + 1) : ℚ) := by
    rw [map_add, coeff_one, if_neg (by omega), zero_add,
      show (2 : ℚ⟦X⟧) * X * A_ser = PowerSeries.C 2 * (X * A_ser) by rw [map_ofNat]; ring, coeff_C_mul, coeff_succ_X_mul]
    simp [A_ser]
  rw [hL, hR] at hcoeff
  have hq : (((m + 2 : ℕ) : ℚ) + 1) * (OMA.S_oeis_a151323.a (m + 2) : ℚ) -
      2 * (2 * ((m + 2 : ℕ) : ℚ) + 1) * (OMA.S_oeis_a151323.a (m + 1) : ℚ) -
      12 * (((m + 2 : ℕ) : ℚ) - 1) * (OMA.S_oeis_a151323.a m : ℚ) = 0 := by
    push_cast
    linarith
  exact_mod_cast hq

private lemma solution_proof :
    (1 + 2 * X * PowerSeries.mk (fun n => (OMA.S_oeis_a151323.a n : ℚ))) ^ 4 * (1 - 6 * X) =
      1 + 2 * X ∧
    (∀ n : ℕ, 2 ≤ n →
      ((n : ℤ) + 1) * OMA.S_oeis_a151323.a n -
        2 * (2 * n + 1) * OMA.S_oeis_a151323.a (n - 1) -
        12 * ((n : ℤ) - 1) * OMA.S_oeis_a151323.a (n - 2) = 0) :=
  ⟨gf_eq, recurrence_of_gf⟩

end

end OMA.OeisA151323Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a151323.main :=
  OMA.OeisA151323Proof.solution_proof



