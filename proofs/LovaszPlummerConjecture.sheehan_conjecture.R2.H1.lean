import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2

-- Credit: @carterleffen

/-!
Proof of `OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2.H1` (Thomason 1978, Theorem 2.1
for two edge-disjoint Hamiltonian paths): if a finite simple graph `G` on `n ≥ 3` vertices
contains two edge-disjoint Hamiltonian paths `p` (from `a` to `b`) and `q` (from `x` to `y`),
then `G` contains a second Hamiltonian path `p'` from `a` to `b` with a different edge set.

Let `E = p.edges.toFinset ∪ q.edges.toFinset` (`|E| = 2n - 2`). For each edge assignment
`t : E → ZMod 2`, let `A(t)` be the alternating `V × V` adjacency matrix over `ZMod 2`.
Summing `A(t).adjugate a b * A(t).adjugate x y` over all `t : E → ZMod 2` counts, modulo 2,
the partitions of `E` into an `a`-`b` Hamiltonian path and an `x`-`y` Hamiltonian path (after
canceling non-Hamiltonian cycle pairs via cycle reversal). On the other hand, using the
Pfaffian-determinant identity `det = Pf` over `ZMod 2` and the even-rank property of
alternating matrices:
- For even `n`, `A.adjugate a b * A.adjugate x y = det(A) * det(A^{a,b}) * det(A^{x,y})`,
  which expands as a sum of edge-product monomials of degree at most `(3n - 4) / 2 < 2n - 2`.
- For odd `n`, `A.adjugate a b * A.adjugate x y` equals the sum over vectors `u : V → ZMod 2`
  with `u a = u b = u x = u y = 1` of `det(A^{a}) * ∏_{j ≠ a} (1 + (A u)_j)`, which expands
  as a sum of edge-product monomials of degree at most `(3n - 3) / 2 < 2n - 2`.
In both cases the Boolean cube sum vanishes in `ZMod 2`, so the number of Hamiltonian
decompositions of `E` is even, yielding a second `a`-`b` Hamiltonian path `p'` in `G`.
-/

namespace OMA.SheehanR2H1
open SimpleGraph Finset Matrix

-- === Section 1: Elementary ZMod 2 and Boolean cube lemmas ===

private lemma zmod2_sq (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact absurd rfl hx
  · rfl

private lemma det_eq_sum_perm_zmod2 {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α (ZMod 2)) :
    M.det = ∑ σ : Equiv.Perm α, ∏ i : α, M i (σ i) := by
  rw [Matrix.det_apply]
  have h1 : (∑ σ : Equiv.Perm α, Equiv.Perm.sign σ • ∏ i : α, M (σ i) i) =
      ∑ σ : Equiv.Perm α, ∏ i : α, M (σ i) i := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
      rcases zmod2_eq_zero_or_one (∏ i : α, M (σ i) i) with hy | hy <;> rw [hy] <;> rfl
  rw [h1]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm α)) _ _ fun σ => ?_
  change (∏ i : α, M (σ i) i) = ∏ i : α, M i (σ⁻¹ i)
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp

private lemma sum_eq_zero_of_fpf_invol {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ZMod 2) (φ : α → α)
    (hmem : ∀ a ∈ S, φ a ∈ S)
    (hinvol : ∀ a ∈ S, φ (φ a) = a)
    (hfpf : ∀ a ∈ S, φ a ≠ a)
    (hpres : ∀ a ∈ S, f (φ a) = f a) :
    ∑ a ∈ S, f a = 0 := by
  suffices h : ∀ n : ℕ, ∀ T : Finset α, T.card ≤ n →
      (∀ a ∈ T, φ a ∈ T) → (∀ a ∈ T, φ (φ a) = a) →
      (∀ a ∈ T, φ a ≠ a) → (∀ a ∈ T, f (φ a) = f a) → ∑ a ∈ T, f a = 0 from
    h S.card S le_rfl hmem hinvol hfpf hpres
  intro n
  induction n with
  | zero =>
    intro T hT _ _ _ _
    have hE : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    simp [hE]
  | succ n ih =>
    intro T hT hTm hTi hTf hTp
    by_cases hne : T.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hφa : φ a ∈ T := hTm a ha
      have hne_a : φ a ≠ a := hTf a ha
      have hφa_er : φ a ∈ T.erase a := Finset.mem_erase.mpr ⟨hne_a, hφa⟩
      let T' := (T.erase a).erase (φ a)
      have hcard' : T'.card ≤ n := by
        have hc1 : (T.erase a).card = T.card - 1 := Finset.card_erase_of_mem ha
        have hc2 : T'.card = (T.erase a).card - 1 := Finset.card_erase_of_mem hφa_er
        have hpos : 2 ≤ T.card := by
          have : ({a, φ a} : Finset α) ⊆ T := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have := Finset.card_le_card this
          rw [Finset.card_pair hne_a.symm] at this
          exact this
        omega
      have hT'_sub : ∀ x ∈ T', x ∈ T := fun x hx =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
      have hT'm : ∀ x ∈ T', φ x ∈ T' := by
        intro x hx
        have hx1 : x ≠ φ a := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxT : x ∈ T := hT'_sub x hx
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hTm x hxT⟩⟩
        · intro heq
          apply hx2
          have := congrArg φ heq
          rwa [hTi x hxT, hTi a ha] at this
        · intro heq
          apply hx1
          have := congrArg φ heq
          rwa [hTi x hxT] at this
      have hsum' : ∑ x ∈ T', f x = 0 :=
        ih T' hcard' hT'm (fun x hx => hTi x (hT'_sub x hx))
          (fun x hx => hTf x (hT'_sub x hx)) (fun x hx => hTp x (hT'_sub x hx))
      rw [← Finset.add_sum_erase T f ha, ← Finset.add_sum_erase (T.erase a) f hφa_er]
      change f a + (f (φ a) + ∑ x ∈ T', f x) = 0
      rw [hsum', add_zero, hTp a ha, zmod2_add_self]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

private lemma sum_prod_bool_cube {E : Type*} [Fintype E] [DecidableEq E] (S : Finset E) :
    (∑ t : E → ZMod 2, ∏ e ∈ S, t e) = if S = Finset.univ then 1 else 0 := by
  split_ifs with hS
  · subst hS
    rw [Finset.sum_eq_single (fun _ : E => (1 : ZMod 2))]
    · simp
    · intro t _ ht
      have hex : ∃ e : E, t e ≠ 1 := by
        by_contra hall
        push Not at hall
        exact ht (funext hall)
      obtain ⟨e, he⟩ := hex
      have h0 : t e = 0 := by
        rcases zmod2_eq_zero_or_one (t e) with h | h
        · exact h
        · exact absurd h he
      exact Finset.prod_eq_zero (Finset.mem_univ e) h0
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hex : ∃ e₀ : E, e₀ ∉ S := by
      by_contra hall
      push Not at hall
      exact hS (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨e₀, he₀⟩ := hex
    refine sum_eq_zero_of_fpf_invol Finset.univ (fun t : E → ZMod 2 => ∏ e ∈ S, t e)
      (fun t => Function.update t e₀ (t e₀ + 1)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro t _
      ext e
      by_cases he : e = e₀
      · subst he
        simp only [Function.update_self]
        rw [add_assoc, zmod2_add_self, add_zero]
      · simp [Function.update_of_ne he]
    · intro t _ heq
      have hval := congrFun heq e₀
      simp only [Function.update_self] at hval
      have : t e₀ + 1 = t e₀ + 0 := by rw [hval, add_zero]
      have h10 : (1 : ZMod 2) = 0 := add_left_cancel this
      exact one_ne_zero h10
    · intro t _
      refine Finset.prod_congr rfl fun e he => ?_
      exact Function.update_of_ne (fun h => he₀ (by rwa [← h])) _ _

private def edgeVal {V : Type*} [DecidableEq V] (E : Finset (Sym2 V))
    (t : E → ZMod 2) (e : Sym2 V) : ZMod 2 :=
  if h : e ∈ E then t ⟨e, h⟩ else 0

private lemma prod_edgeVal_mul {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (t : E → ZMod 2) (M₁ M₂ : Finset (Sym2 V)) :
    (∏ e ∈ M₁, edgeVal E t e) * (∏ e ∈ M₂, edgeVal E t e) =
      ∏ e ∈ M₁ ∪ M₂, edgeVal E t e := by
  induction M₁ using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc, ih, Finset.insert_union]
    by_cases hmem : a ∈ s ∪ M₂
    · rw [Finset.insert_eq_of_mem hmem, ← Finset.mul_prod_erase (s ∪ M₂) _ hmem,
        ← mul_assoc, zmod2_sq, Finset.mul_prod_erase (s ∪ M₂) _ hmem]
    · rw [Finset.prod_insert hmem]

private lemma prod_edgeVal_image {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (E : Finset (Sym2 V)) (t : E → ZMod 2) (s : Finset ι) (g : ι → Sym2 V) :
    (∏ i ∈ s, edgeVal E t (g i)) = ∏ e ∈ s.image g, edgeVal E t e := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.image_insert]
    have hsing : edgeVal E t (g a) = ∏ e ∈ ({g a} : Finset (Sym2 V)), edgeVal E t e := by simp
    rw [hsing, prod_edgeVal_mul, Finset.singleton_union]

private lemma prod_edgeVal_biUnion {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (E : Finset (Sym2 V)) (t : E → ZMod 2) (s : Finset ι) (F : ι → Finset (Sym2 V)) :
    (∏ i ∈ s, ∏ e ∈ F i, edgeVal E t e) = ∏ e ∈ s.biUnion F, edgeVal E t e := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.biUnion_insert, prod_edgeVal_mul]

private lemma sum_prod_edgeVal {V : Type*} [DecidableEq V]
    (E M : Finset (Sym2 V)) :
    (∑ t : E → ZMod 2, ∏ e ∈ M, edgeVal E t e) = if M = E then 1 else 0 := by
  by_cases hsub : M ⊆ E
  · let S : Finset E := Finset.univ.filter (fun x : E => x.1 ∈ M)
    have hprod : ∀ t : E → ZMod 2, (∏ e ∈ M, edgeVal E t e) = ∏ x ∈ S, t x := by
      intro t
      refine Finset.prod_bij (fun e he => (⟨e, hsub he⟩ : E)) ?_ ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
      · intro x hx; exact ⟨x.1, (Finset.mem_filter.mp hx).2, Subtype.ext rfl⟩
      · intro e he; simp [edgeVal, hsub he]
    simp_rw [hprod]
    rw [sum_prod_bool_cube]
    have hiff : S = Finset.univ ↔ M = E := by
      constructor
      · intro h
        ext e
        constructor
        · exact fun he => hsub he
        · intro he
          have : (⟨e, he⟩ : E) ∈ S := by rw [h]; exact Finset.mem_univ _
          exact (Finset.mem_filter.mp this).2
      · intro h
        subst h
        ext x
        simp [S]
    by_cases hME : M = E
    · rw [if_pos (hiff.mpr hME), if_pos hME]
    · rw [if_neg (mt hiff.mp hME), if_neg hME]
  · have hne : M ≠ E := fun h => hsub (h ▸ Finset.Subset.rfl)
    rw [if_neg hne]
    rw [Finset.not_subset] at hsub
    obtain ⟨e₀, he₀M, he₀E⟩ := hsub
    refine Finset.sum_eq_zero fun t _ => ?_
    refine Finset.prod_eq_zero he₀M ?_
    simp [edgeVal, he₀E]

private lemma sum_prod_edgeVal_eq_zero {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {M : Finset (Sym2 V)} (hM : M.card < E.card) :
    (∑ t : E → ZMod 2, ∏ e ∈ M, edgeVal E t e) = 0 := by
  rw [sum_prod_edgeVal, if_neg]
  intro heq
  subst heq
  exact lt_irrefl _ hM

-- === Section 2: Alternating matrices over ZMod 2, Pfaffian identity, and even rank ===

private def IsAlt {W : Type*} (A : Matrix W W (ZMod 2)) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0)

private lemma isAlt_transpose {W : Type*} {A : Matrix W W (ZMod 2)} (hA : IsAlt A) :
    Aᵀ = A := by
  ext i j
  exact hA.1 j i

private lemma isAlt_quad_form {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix W W (ZMod 2)} (hA : IsAlt A) (u : W → ZMod 2) :
    ∑ i : W, ∑ j : W, u i * A i j * u j = 0 := by
  rw [← Fintype.sum_prod_type']
  let offDiag : Finset (W × W) := Finset.univ.filter (fun p : W × W => p.1 ≠ p.2)
  have hsplit : (∑ p : W × W, u p.1 * A p.1 p.2 * u p.2) =
      ∑ p ∈ offDiag, u p.1 * A p.1 p.2 * u p.2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    have heq : p.1 = p.2 := by
      by_contra hne
      exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [heq, hA.2, mul_zero, zero_mul]
  rw [hsplit]
  refine sum_eq_zero_of_fpf_invol offDiag (fun p => u p.1 * A p.1 p.2 * u p.2)
    Prod.swap ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩
  · intro p _; exact Prod.swap_swap p
  · intro p hp heq
    exact (Finset.mem_filter.mp hp).2 (congrArg Prod.fst heq).symm
  · intro p _
    simp only [Prod.fst_swap, Prod.snd_swap, hA.1 p.2 p.1]
    ring

private lemma isAlt_inv {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix W W (ZMod 2)} (hA : IsAlt A) (hu : IsUnit A.det) :
    IsAlt A⁻¹ := by
  have hsymm : A⁻¹ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, isAlt_transpose hA]
  refine ⟨fun i j => by simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm j) i, ?_⟩
  intro i
  have hmul : A⁻¹ᵀ * A * A⁻¹ = A⁻¹ := by
    rw [hsymm, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hu, Matrix.mul_one]
  have hdiag := congrFun (congrFun hmul i) i
  rw [← hdiag]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ k : W, (∑ j : W, A⁻¹ j i * A j k) * A⁻¹ k i
      = ∑ k : W, ∑ j : W, A⁻¹ j i * A j k * A⁻¹ k i := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ j : W, ∑ k : W, A⁻¹ j i * A j k * A⁻¹ k i := Finset.sum_comm
    _ = 0 := isAlt_quad_form hA (fun j => A⁻¹ j i)

private def FPFInvol (W : Type*) [Fintype W] [DecidableEq W] : Finset (Equiv.Perm W) :=
  Finset.univ.filter (fun σ : Equiv.Perm W => σ * σ = 1 ∧ ∀ w : W, σ w ≠ w)

private def involEdges {W : Type*} [Fintype W] [DecidableEq W]
    (σ : Equiv.Perm W) : Finset (Sym2 W) :=
  Finset.univ.image (fun w : W => s(w, σ w))

private lemma card_involEdges {W : Type*} [Fintype W] [DecidableEq W]
    {σ : Equiv.Perm W} (hσ : σ ∈ FPFInvol W) :
    2 * (involEdges σ).card = Fintype.card W := by
  have hsq : ∀ w, σ (σ w) = w := by
    intro w
    have h1 := (Finset.mem_filter.mp hσ).2.1
    exact congrArg (fun f : Equiv.Perm W => f w) h1
  have hne : ∀ w, σ w ≠ w := (Finset.mem_filter.mp hσ).2.2
  have hfiber : ∀ e ∈ involEdges σ,
      (Finset.univ.filter (fun w : W => s(w, σ w) = e)).card = 2 := by
    intro e he
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
    have hset : Finset.univ.filter (fun u : W => s(u, σ u) = s(w, σ w)) = {w, σ w} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, hsq w⟩
    rw [hset, Finset.card_pair (hne w).symm]
  have hcard : Fintype.card W = ∑ e ∈ involEdges σ,
      (Finset.univ.filter (fun w : W => s(w, σ w) = e)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image (fun w : W => s(w, σ w)) Finset.univ]
    rfl
  rw [hcard, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma det_eq_pfaffian {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix W W (ZMod 2)} (hA : IsAlt A) :
    A.det = ∑ σ ∈ FPFInvol W,
      ∏ e ∈ involEdges σ, Sym2.lift ⟨fun i j => A i j, fun i j => hA.1 i j⟩ e := by
  rw [det_eq_sum_perm_zmod2]
  let noFix : Finset (Equiv.Perm W) := Finset.univ.filter (fun σ : Equiv.Perm W => ∀ w, σ w ≠ w)
  have hdrop : (∑ σ : Equiv.Perm W, ∏ i : W, A i (σ i)) =
      ∑ σ ∈ noFix, ∏ i : W, A i (σ i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_
    have hex : ∃ w, σ w = w := by
      by_contra hall
      push Not at hall
      exact hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    obtain ⟨w, hw⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hw, hA.2])
  rw [hdrop]
  let nonInvol : Finset (Equiv.Perm W) := noFix.filter (fun σ => σ * σ ≠ 1)
  have hpart : (∑ σ ∈ noFix, ∏ i : W, A i (σ i)) =
      (∑ σ ∈ FPFInvol W, ∏ i : W, A i (σ i)) + ∑ σ ∈ nonInvol, ∏ i : W, A i (σ i) := by
    have heq : FPFInvol W = noFix.filter (fun σ => σ * σ = 1) := by
      ext σ
      simp only [FPFInvol, noFix, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [heq]
    exact (Finset.sum_filter_add_sum_filter_not noFix (fun σ => σ * σ = 1) _).symm
  rw [hpart]
  have hnonInvol : ∑ σ ∈ nonInvol, ∏ i : W, A i (σ i) = 0 := by
    refine sum_eq_zero_of_fpf_invol nonInvol (fun σ => ∏ i : W, A i (σ i)) Inv.inv ?_ ?_ ?_ ?_
    · intro σ hσ
      have h1 := (Finset.mem_filter.mp hσ).1
      have h2 := (Finset.mem_filter.mp hσ).2
      have hnf : ∀ w, σ w ≠ w := (Finset.mem_filter.mp h1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro w hw
        apply hnf w
        have := congrArg σ hw
        simpa using this.symm
      · intro hinv
        apply h2
        have hmul : (σ * σ) * (σ⁻¹ * σ⁻¹) = (σ * σ) * 1 := congrArg (fun x => (σ * σ) * x) hinv
        simpa [mul_assoc] using hmul.symm
    · intro σ _; exact inv_inv σ
    · intro σ hσ heq
      apply (Finset.mem_filter.mp hσ).2
      calc σ * σ = σ * σ⁻¹ := by rw [heq]
        _ = 1 := mul_inv_cancel σ
    · intro σ _
      refine Fintype.prod_equiv σ⁻¹ _ _ fun i => ?_
      simp [hA.1]
  rw [hnonInvol, add_zero]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hsq : ∀ w, σ (σ w) = w := fun w =>
    congrArg (fun f : Equiv.Perm W => f w) (Finset.mem_filter.mp hσ).2.1
  have hne : ∀ w, σ w ≠ w := (Finset.mem_filter.mp hσ).2.2
  let eval : Sym2 W → ZMod 2 := Sym2.lift ⟨fun i j => A i j, fun i j => hA.1 i j⟩
  have hfiber : ∀ e ∈ involEdges σ,
      (∏ w ∈ Finset.univ.filter (fun u : W => s(u, σ u) = e), A w (σ w)) = eval e := by
    intro e he
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
    have hset : Finset.univ.filter (fun u : W => s(u, σ u) = s(w, σ w)) = {w, σ w} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, hsq w⟩
    rw [hset, Finset.prod_pair (hne w).symm, hsq w, hA.1 (σ w) w, zmod2_sq]
    rfl
  calc
    ∏ w : W, A w (σ w)
      = ∏ e ∈ involEdges σ, ∏ w ∈ Finset.univ.filter (fun u : W => s(u, σ u) = e), A w (σ w) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun u : W => s(u, σ u))
          (fun u _ => Finset.mem_image_of_mem (fun v : W => s(v, σ v)) (Finset.mem_univ u))]
        rfl
    _ = ∏ e ∈ involEdges σ, eval e := Finset.prod_congr rfl hfiber

private lemma det_eq_zero_of_isAlt_odd {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix W W (ZMod 2)} (hA : IsAlt A) (hodd : Odd (Fintype.card W)) :
    A.det = 0 := by
  rw [det_eq_pfaffian hA]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have hc := card_involEdges hσ
  rcases hodd with ⟨k, hk⟩
  omega

private lemma finrank_ker_eq_submatrix_of_pivot {W : Type} [Fintype W] [DecidableEq W]
    (B : Matrix W W (ZMod 2)) (i₀ j₀ : W)
    (hB_row_i : ∀ c : W, B i₀ c = if c = j₀ then 1 else 0)
    (hB_row_j : ∀ c : W, B j₀ c = if c = i₀ then 1 else 0) :
    Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) =
    Module.finrank (ZMod 2)
      (LinearMap.ker (Matrix.mulVecLin (fun r c : {k : W // k ≠ i₀ ∧ k ≠ j₀} => B r.1 c.1))) := by
  let W' := {k : W // k ≠ i₀ ∧ k ≠ j₀}
  let B' : Matrix W' W' (ZMod 2) := fun r c => B r.1 c.1
  have hkerB_ij : ∀ w : W → ZMod 2, B.mulVec w = 0 → w i₀ = 0 ∧ w j₀ = 0 := by
    intro w hw
    have hi : (B.mulVec w) i₀ = 0 := congrFun hw i₀
    have hj : (B.mulVec w) j₀ = 0 := congrFun hw j₀
    simp only [Matrix.mulVec, dotProduct, hB_row_i, hB_row_j, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi hj
    exact ⟨hj, hi⟩
  let toF : LinearMap.ker B.mulVecLin → LinearMap.ker B'.mulVecLin := fun w =>
    ⟨fun k => w.1 k.1, by
      rw [LinearMap.mem_ker]
      change B'.mulVec (fun k => w.1 k.1) = 0
      have hw : B.mulVec w.1 = 0 := w.2
      have ⟨hwi, hwj⟩ := hkerB_ij w.1 hw
      ext r
      have hr := congrFun hw r.1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr ⊢
      rw [← hr]
      symm
      calc
        ∑ c : W, B r.1 c * w.1 c
          = ∑ c ∈ Finset.univ.filter (fun c : W => c ≠ i₀ ∧ c ≠ j₀), B r.1 c * w.1 c := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
              not_not] at hc
            rcases hc with rfl | rfl
            · rw [hwi, mul_zero]
            · rw [hwj, mul_zero]
        _ = ∑ c : W', B' r c * w.1 c.1 := by
            refine Finset.sum_bij (fun c hc => (⟨c, (Finset.mem_filter.mp hc).2⟩ : W'))
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, Subtype.ext rfl⟩)
              (fun _ _ => rfl)⟩
  let invF : LinearMap.ker B'.mulVecLin → LinearMap.ker B.mulVecLin := fun u =>
    ⟨fun k => if h : k ≠ i₀ ∧ k ≠ j₀ then u.1 ⟨k, h⟩ else 0, by
      rw [LinearMap.mem_ker]
      change B.mulVec _ = 0
      ext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hri : r = i₀
      · subst hri
        simp only [hB_row_i, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, ne_eq, not_true_eq_false, and_false, ↓reduceDIte]
      · by_cases hrj : r = j₀
        · subst hrj
          simp only [hB_row_j, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, ne_eq, not_true_eq_false, false_and, ↓reduceDIte]
        · have hu : B'.mulVec u.1 ⟨r, hri, hrj⟩ = 0 := congrFun u.2 ⟨r, hri, hrj⟩
          simp only [Matrix.mulVec, dotProduct] at hu
          calc
            ∑ c : W, B r c * (if h : c ≠ i₀ ∧ c ≠ j₀ then u.1 ⟨c, h⟩ else 0)
              = ∑ c ∈ Finset.univ.filter (fun c : W => c ≠ i₀ ∧ c ≠ j₀),
                  B r c * (if h : c ≠ i₀ ∧ c ≠ j₀ then u.1 ⟨c, h⟩ else 0) := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
                have hnot : ¬ (c ≠ i₀ ∧ c ≠ j₀) := by
                  simpa [Finset.mem_filter] using hc
                rw [dif_neg hnot, mul_zero]
            _ = ∑ c : W', B' ⟨r, hri, hrj⟩ c * u.1 c := by
                refine Finset.sum_bij (fun c hc => (⟨c, (Finset.mem_filter.mp hc).2⟩ : W'))
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, Subtype.ext rfl⟩)
                  (fun c hc => by rw [dif_pos (Finset.mem_filter.mp hc).2])
            _ = 0 := hu⟩
  let eBB' : LinearMap.ker B.mulVecLin ≃ₗ[ZMod 2] LinearMap.ker B'.mulVecLin :=
    { toFun := toF
      invFun := invF
      left_inv := fun w => Subtype.ext (funext fun k => by
        change (if h : k ≠ i₀ ∧ k ≠ j₀ then w.1 k else 0) = w.1 k
        by_cases h : k ≠ i₀ ∧ k ≠ j₀
        · exact dif_pos h
        · rw [dif_neg h]
          have ⟨hwi, hwj⟩ := hkerB_ij w.1 w.2
          by_cases hki : k = i₀
          · rw [hki, hwi]
          · have hkj : k = j₀ := by tauto
            rw [hkj, hwj])
      right_inv := fun u => Subtype.ext (funext fun k => by
        change (if h : k.1 ≠ i₀ ∧ k.1 ≠ j₀ then u.1 ⟨k.1, h⟩ else 0) = u.1 k
        exact dif_pos k.2)
      map_add' := fun u v => Subtype.ext rfl
      map_smul' := fun c u => Subtype.ext rfl }
  exact eBB'.finrank_eq

private lemma even_card_add_finrank_ker_of_isAlt :
    ∀ n : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W], Fintype.card W = n →
      ∀ (A : Matrix W W (ZMod 2)), IsAlt A →
      Even (Fintype.card W + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ hcard A hA
    by_cases hzero : ∀ i j, A i j = 0
    · have hA0 : A = 0 := by ext i j; exact hzero i j
      subst hA0
      have hker : LinearMap.ker (0 : Matrix W W (ZMod 2)).mulVecLin = ⊤ := by
        ext x; simp
      rw [hker, finrank_top, Module.finrank_pi_fintype, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      exact ⟨Fintype.card W, by ring⟩
    · push Not at hzero
      obtain ⟨i₀, j₀, hij_ne0⟩ := hzero
      have hij : A i₀ j₀ = 1 := zmod2_eq_one_of_ne_zero hij_ne0
      have hji : A j₀ i₀ = 1 := by rw [hA.1, hij]
      have hne_ij : i₀ ≠ j₀ := by
        intro heq; subst heq; exact hij_ne0 (hA.2 i₀)
      let P : Matrix W W (ZMod 2) := fun r c =>
        (if r = c then 1 else 0) +
        (if r ≠ i₀ ∧ r ≠ j₀ ∧ c = i₀ then A r j₀ else 0) +
        (if r ≠ i₀ ∧ r ≠ j₀ ∧ c = j₀ then A r i₀ else 0)
      have hP_row_i : ∀ c, P i₀ c = if i₀ = c then 1 else 0 := by
        intro c; simp [P]
      have hP_row_j : ∀ c, P j₀ c = if j₀ = c then 1 else 0 := by
        intro c; simp [P]
      have hP_invol : P * P = 1 := by
        ext r c
        rw [Matrix.mul_apply, Matrix.one_apply]
        by_cases hri : r = i₀
        · subst hri
          simp only [hP_row_i, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
        · by_cases hrj : r = j₀
          · subst hrj
            simp only [hP_row_j, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]
          · have hP_r : ∀ k, P r k = (if r = k then 1 else 0) +
                (if k = i₀ then A r j₀ else 0) + (if k = j₀ then A r i₀ else 0) := by
              intro k; simp [P, hri, hrj]
            simp only [hP_r, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
              Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hP_row_i c, hP_row_j c]
            by_cases hci : c = i₀
            · subst hci
              simp only [hri, hne_ij, hne_ij.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
              rw [zmod2_add_self]
            · by_cases hcj : c = j₀
              · subst hcj
                simp only [hrj, hne_ij, hne_ij.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
                rw [zmod2_add_self]
              · simp [hci, hcj, Ne.symm hci, Ne.symm hcj]
      let B : Matrix W W (ZMod 2) := P * A * Pᵀ
      have hB_alt : IsAlt B := by
        refine ⟨fun r c => ?_, fun r => ?_⟩
        · have ht : Bᵀ = B := by
            simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, isAlt_transpose hA,
              Matrix.mul_assoc]
          exact congrFun (congrFun ht c) r
        · simp only [B, Matrix.mul_apply, Matrix.transpose_apply]
          calc
            ∑ k : W, (∑ l : W, P r l * A l k) * P r k
              = ∑ k : W, ∑ l : W, P r l * A l k * P r k := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_mul ..
            _ = ∑ l : W, ∑ k : W, P r l * A l k * P r k := Finset.sum_comm
            _ = 0 := isAlt_quad_form hA (fun l => P r l)
      have hPA_i : ∀ r, (P * A) r i₀ = if r = j₀ then 1 else 0 := by
        intro r
        rw [Matrix.mul_apply]
        by_cases hri : r = i₀
        · subst hri
          simp [hP_row_i, hA.2, hne_ij]
        · by_cases hrj : r = j₀
          · subst hrj
            simp [hP_row_j, hji]
          · have hP_r : ∀ k, P r k = (if r = k then 1 else 0) +
                (if k = i₀ then A r j₀ else 0) + (if k = j₀ then A r i₀ else 0) := by
              intro k; simp [P, hri, hrj]
            simp only [hP_r, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
              Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hA.2, mul_zero,
              hji, mul_one, add_zero, hrj]
            exact zmod2_add_self (A r i₀)
      have hPA_j : ∀ r, (P * A) r j₀ = if r = i₀ then 1 else 0 := by
        intro r
        rw [Matrix.mul_apply]
        by_cases hri : r = i₀
        · subst hri
          simp [hP_row_i, hij]
        · by_cases hrj : r = j₀
          · subst hrj
            simp [hP_row_j, hA.2, hne_ij.symm]
          · have hP_r : ∀ k, P r k = (if r = k then 1 else 0) +
                (if k = i₀ then A r j₀ else 0) + (if k = j₀ then A r i₀ else 0) := by
              intro k; simp [P, hri, hrj]
            simp only [hP_r, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
              Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hA.2, mul_zero,
              hij, mul_one, add_zero, hri]
            exact zmod2_add_self (A r j₀)
      have hB_col_i : ∀ r, B r i₀ = if r = j₀ then 1 else 0 := by
        intro r
        change ((P * A) * Pᵀ) r i₀ = _
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, hP_row_i, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hPA_i r]
      have hB_col_j : ∀ r, B r j₀ = if r = i₀ then 1 else 0 := by
        intro r
        change ((P * A) * Pᵀ) r j₀ = _
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, hP_row_j, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hPA_j r]
      have hB_row_i : ∀ c, B i₀ c = if c = j₀ then 1 else 0 := fun c => by
        rw [hB_alt.1, hB_col_i c]
      have hB_row_j : ∀ c, B j₀ c = if c = i₀ then 1 else 0 := fun c => by
        rw [hB_alt.1, hB_col_j c]
      have hPt_invol : Pᵀ * Pᵀ = 1 := by
        rw [← Matrix.transpose_mul, hP_invol, Matrix.transpose_one]
      let eAB : LinearMap.ker B.mulVecLin ≃ₗ[ZMod 2] LinearMap.ker A.mulVecLin :=
        { toFun := fun w => ⟨Pᵀ.mulVec w.1, by
            rw [LinearMap.mem_ker]
            change A.mulVec (Pᵀ.mulVec w.1) = 0
            have hw : B.mulVec w.1 = 0 := w.2
            have h1 : P.mulVec (B.mulVec w.1) = 0 := by rw [hw, Matrix.mulVec_zero]
            calc
              A.mulVec (Pᵀ.mulVec w.1)
                = (A * Pᵀ).mulVec w.1 := Matrix.mulVec_mulVec w.1 A Pᵀ
              _ = ((P * P) * (A * Pᵀ)).mulVec w.1 := by rw [hP_invol, Matrix.one_mul]
              _ = (P * (P * A * Pᵀ)).mulVec w.1 := by rw [Matrix.mul_assoc, Matrix.mul_assoc]
              _ = P.mulVec (B.mulVec w.1) := (Matrix.mulVec_mulVec w.1 P B).symm
              _ = 0 := h1⟩
          invFun := fun w => ⟨Pᵀ.mulVec w.1, by
            rw [LinearMap.mem_ker]
            change B.mulVec (Pᵀ.mulVec w.1) = 0
            have hw : A.mulVec w.1 = 0 := w.2
            calc
              (P * A * Pᵀ).mulVec (Pᵀ.mulVec w.1)
                = ((P * A * Pᵀ) * Pᵀ).mulVec w.1 := Matrix.mulVec_mulVec w.1 B Pᵀ
              _ = (P * A * (Pᵀ * Pᵀ)).mulVec w.1 := by rw [Matrix.mul_assoc (P * A)]
              _ = (P * A).mulVec w.1 := by rw [hPt_invol, Matrix.mul_one]
              _ = P.mulVec (A.mulVec w.1) := (Matrix.mulVec_mulVec w.1 P A).symm
              _ = 0 := by rw [hw, Matrix.mulVec_zero]⟩
          left_inv := fun w => Subtype.ext (by
            change Pᵀ.mulVec (Pᵀ.mulVec w.1) = w.1
            rw [Matrix.mulVec_mulVec, hPt_invol, Matrix.one_mulVec])
          right_inv := fun w => Subtype.ext (by
            change Pᵀ.mulVec (Pᵀ.mulVec w.1) = w.1
            rw [Matrix.mulVec_mulVec, hPt_invol, Matrix.one_mulVec])
          map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ _ _)
          map_smul' := fun c u => Subtype.ext (Matrix.mulVec_smul _ _ _) }
      let W' := {k : W // k ≠ i₀ ∧ k ≠ j₀}
      let B' : Matrix W' W' (ZMod 2) := fun r c => B r.1 c.1
      have hB'_alt : IsAlt B' := ⟨fun r c => hB_alt.1 r.1 c.1, fun r => hB_alt.2 r.1⟩
      have hfinBB' : Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) =
          Module.finrank (ZMod 2) (LinearMap.ker B'.mulVecLin) :=
        finrank_ker_eq_submatrix_of_pivot B i₀ j₀ hB_row_i hB_row_j
      have hcard_W' : Fintype.card W' + 2 = Fintype.card W := by
        have h1 : Fintype.card W' =
            (Finset.univ.filter (fun k : W => k ≠ i₀ ∧ k ≠ j₀)).card := Fintype.card_subtype _
        have h2 : Finset.univ.filter (fun k : W => k ≠ i₀ ∧ k ≠ j₀) =
            (Finset.univ.erase i₀).erase j₀ := by
          ext k
          simp [and_comm]
        rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        have hge2 : 2 ≤ Fintype.card W := by
          have : ({i₀, j₀} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.card_le_card this
          rw [Finset.card_pair hne_ij, Finset.card_univ] at this
          exact this
        omega
      have hih := ih (Fintype.card W') (by omega) W' rfl B' hB'_alt
      have hfin : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) =
          Module.finrank (ZMod 2) (LinearMap.ker B'.mulVecLin) := by
        rw [← eAB.finrank_eq, hfinBB']
      rw [hfin, ← hcard_W']
      rcases hih with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩

-- === Section 3: The even-n and odd-n adjugate identities over ZMod 2 ===

private lemma det_ne_zero_of_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V (ZMod 2)) (hker : ∀ w : V → ZMod 2, M.mulVec w = 0 → w = 0) :
    M.det ≠ 0 := by
  intro h0
  have hinj : Function.Injective M.mulVecLin :=
    (injective_iff_map_eq_zero M.mulVecLin).mpr hker
  have hbij : Function.Bijective M.mulVecLin :=
    (Fintype.bijective_iff_injective_and_card M.mulVecLin).mpr ⟨hinj, rfl⟩
  let e := LinearEquiv.ofBijective M.mulVecLin hbij
  let N : Matrix V V (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    ext i j
    have hmul : (M * N).mulVec (Pi.single j 1) = (1 : Matrix V V (ZMod 2)).mulVec (Pi.single j 1) := by
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      have hN : N.mulVec (Pi.single j 1) = e.symm (Pi.single j 1) := by
        change (Matrix.toLin' N) (Pi.single j 1) = e.symm (Pi.single j 1)
        simp [N]
      rw [hN]
      exact e.apply_symm_apply (Pi.single j 1)
    have hi := congrFun hmul i
    simpa [Matrix.mulVec_single] using hi
  have hNM : N * M = 1 := by
    ext i j
    have hmul : (N * M).mulVec (Pi.single j 1) = (1 : Matrix V V (ZMod 2)).mulVec (Pi.single j 1) := by
      rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
      have hN : N.mulVec (M.mulVec (Pi.single j 1)) = e.symm (e (Pi.single j 1)) := by
        change (Matrix.toLin' N) (M.mulVec (Pi.single j 1)) = e.symm (e (Pi.single j 1))
        simp [N, e]
      rw [hN]
      exact e.symm_apply_apply (Pi.single j 1)
    have hi := congrFun hmul i
    simpa [Matrix.mulVec_single] using hi
  have hunit : IsUnit M := ⟨⟨M, N, hMN, hNM⟩, rfl⟩
  exact ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero h0

private lemma adjugate_eq_zero_of_two_le_finrank_ker {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V (ZMod 2)) (a b : V)
    (hker : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin)) :
    A.adjugate a b = 0 := by
  rw [Matrix.adjugate_apply]
  let M := A.updateRow b (Pi.single a 1)
  let φ : LinearMap.ker A.mulVecLin →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => w.1 a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnotinj : ¬ Function.Injective φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨w, hwa, hw_ne⟩ := hnotinj
  have hw_val_ne : w.1 ≠ 0 := fun h => hw_ne (Subtype.ext h)
  have hMw : M.mulVec w.1 = 0 := by
    ext r
    simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hr : r = b
    · subst hr
      simp only [Matrix.updateRow_self, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hwa
    · simp only [Matrix.updateRow_ne hr]
      exact congrFun w.2 r
  by_contra hdet
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hinv := Matrix.nonsing_inv_mul M hu
  have h0 : w.1 = 0 := by
    calc
      w.1 = (1 : Matrix V V (ZMod 2)).mulVec w.1 := (Matrix.one_mulVec w.1).symm
      _ = (M⁻¹ * M).mulVec w.1 := by rw [hinv]
      _ = M⁻¹.mulVec (M.mulVec w.1) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hMw, Matrix.mulVec_zero]
  exact hw_val_ne h0

private lemma adjugate_eq_det_mul_submatrix_of_even {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V (ZMod 2)} (hA : IsAlt A) (heven : Even (Fintype.card V))
    {a b : V} (hab : a ≠ b) :
    A.adjugate a b =
      A.det * (A.submatrix (Subtype.val : {v : V // v ≠ a ∧ v ≠ b} → V) Subtype.val).det := by
  by_cases hdet : A.det = 0
  · rw [hdet, zero_mul]
    have hker_ne0 : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) ≠ 0 := by
      intro h0
      have hbot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hker0 : ∀ w : V → ZMod 2, A.mulVec w = 0 → w = 0 := fun w hw => by
        have : w ∈ LinearMap.ker A.mulVecLin := hw
        rw [hbot] at this
        exact this
      exact det_ne_zero_of_mulVec_eq_zero A hker0 hdet
    have hsum_even := even_card_add_finrank_ker_of_isAlt (Fintype.card V) V rfl A hA
    rcases heven with ⟨k, hk⟩
    rcases hsum_even with ⟨m, hm⟩
    have hge2 : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by omega
    exact adjugate_eq_zero_of_two_le_finrank_ker A a b hge2
  · have hdet1 : A.det = 1 := zmod2_eq_one_of_ne_zero hdet
    have hu : IsUnit A.det := by rw [hdet1]; exact isUnit_one
    rw [hdet1, one_mul]
    have hB_eq : A⁻¹ = A.adjugate := by
      rw [Matrix.inv_def, hdet1]
      simp
    have hB_alt : IsAlt A⁻¹ := isAlt_inv hA hu
    let S := {v : V // v = a ∨ v = b}
    let T := {v : V // v ≠ a ∧ v ≠ b}
    let eST : S ⊕ T ≃ V :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun v => if h : v = a ∨ v = b then Sum.inl ⟨v, h⟩
          else Sum.inr ⟨v, by push Not at h; exact h⟩
        left_inv := fun x => by
          cases x with
          | inl s => simp [s.2]
          | inr t =>
            have hnot : ¬ (t.1 = a ∨ t.1 = b) := by
              push Not; exact t.2
            simp [hnot]
        right_inv := fun v => by
          by_cases h : v = a ∨ v = b <;> simp [h] }
    let A11 : Matrix S S (ZMod 2) := A.submatrix Subtype.val Subtype.val
    let A12 : Matrix S T (ZMod 2) := A.submatrix Subtype.val Subtype.val
    let A21 : Matrix T S (ZMod 2) := A.submatrix Subtype.val Subtype.val
    let A22 : Matrix T T (ZMod 2) := A.submatrix Subtype.val Subtype.val
    let B11 : Matrix S S (ZMod 2) := A⁻¹.submatrix Subtype.val Subtype.val
    let B21 : Matrix T S (ZMod 2) := A⁻¹.submatrix Subtype.val Subtype.val
    have hA_blk : A.submatrix eST eST = Matrix.fromBlocks A11 A12 A21 A22 := by
      ext x y
      cases x <;> cases y <;> rfl
    have hAB_11 : A11 * B11 + A12 * B21 = 1 := by
      ext r c
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, A11, A12, B11, B21,
        Matrix.submatrix_apply]
      have hsum : (∑ k : S, A r.1 k.1 * A⁻¹ k.1 c.1) + ∑ k : T, A r.1 k.1 * A⁻¹ k.1 c.1 =
          ∑ k : V, A r.1 k * A⁻¹ k c.1 := by
        have hst : (∑ x : S ⊕ T, A r.1 (eST x) * A⁻¹ (eST x) c.1) =
            (∑ k : S, A r.1 k.1 * A⁻¹ k.1 c.1) + ∑ k : T, A r.1 k.1 * A⁻¹ k.1 c.1 :=
          Fintype.sum_sum_type _
        rw [← hst]
        exact Fintype.sum_equiv eST _ _ fun _ => rfl
      rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv A hu, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : r.1 ≠ c.1 := fun h => hrc (Subtype.ext h)
        simp [hrc, hne]
    have hAB_21 : A21 * B11 + A22 * B21 = 0 := by
      ext r c
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, A21, A22, B11, B21,
        Matrix.submatrix_apply]
      have hsum : (∑ k : S, A r.1 k.1 * A⁻¹ k.1 c.1) + ∑ k : T, A r.1 k.1 * A⁻¹ k.1 c.1 =
          ∑ k : V, A r.1 k * A⁻¹ k c.1 := by
        have hst : (∑ x : S ⊕ T, A r.1 (eST x) * A⁻¹ (eST x) c.1) =
            (∑ k : S, A r.1 k.1 * A⁻¹ k.1 c.1) + ∑ k : T, A r.1 k.1 * A⁻¹ k.1 c.1 :=
          Fintype.sum_sum_type _
        rw [← hst]
        exact Fintype.sum_equiv eST _ _ fun _ => rfl
      rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv A hu, Matrix.one_apply]
      have hne : r.1 ≠ c.1 := by
        intro heq
        rcases c.2 with hc | hc
        · exact r.2.1 (heq.trans hc)
        · exact r.2.2 (heq.trans hc)
      simp [hne]
    have hprod_blk : Matrix.fromBlocks A11 A12 A21 A22 *
        Matrix.fromBlocks B11 (0 : Matrix S T (ZMod 2)) B21 (1 : Matrix T T (ZMod 2)) =
        Matrix.fromBlocks (1 : Matrix S S (ZMod 2)) A12 (0 : Matrix T S (ZMod 2)) A22 := by
      rw [Matrix.fromBlocks_multiply, hAB_11, hAB_21, Matrix.mul_zero, Matrix.mul_one,
        Matrix.mul_zero, Matrix.mul_one, zero_add, zero_add]
    have hdet_eq := congrArg Matrix.det hprod_blk
    rw [Matrix.det_mul, ← hA_blk, Matrix.det_submatrix_equiv_self eST A, hdet1, one_mul,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hdet_eq
    have hB11_det : B11.det = A⁻¹ a b := by
      let e2 : Fin 2 ≃ S :=
        { toFun := fun i => if i = 0 then ⟨a, Or.inl rfl⟩ else ⟨b, Or.inr rfl⟩
          invFun := fun s => if s.1 = a then 0 else 1
          left_inv := fun i => by fin_cases i <;> simp [hab.symm]
          right_inv := fun s => by
            rcases s.2 with h | h
            · ext; simp [h]
            · ext; simp [h, hab.symm] }
      rw [← Matrix.det_submatrix_equiv_self e2 B11, Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, B11, e2, Equiv.coe_fn_mk, ↓reduceIte,
        Fin.one_eq_zero_iff]
      change A⁻¹ a a * A⁻¹ b b - A⁻¹ a b * A⁻¹ b a = A⁻¹ a b
      rw [hB_alt.2 a, hB_alt.2 b, zero_mul, zero_sub, hB_alt.1 b a, zmod2_sq]
      rcases zmod2_eq_zero_or_one (A⁻¹ a b) with h | h <;> rw [h] <;> rfl
    rw [← hB_eq, ← hB11_det]
    exact hdet_eq

private lemma adjugate_diag_eq_submatrix_det {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V (ZMod 2)) (a : V) :
    A.adjugate a a = (A.submatrix (Subtype.val : {v : V // v ≠ a} → V) Subtype.val).det := by
  let Va := {v : V // v ≠ a}
  let e : Unit ⊕ Va ≃ V :=
    { toFun := Sum.elim (fun _ => a) Subtype.val
      invFun := fun v => if h : v = a then Sum.inl () else Sum.inr ⟨v, h⟩
      left_inv := fun x => by cases x with | inl u => simp | inr y => simp [y.2]
      right_inv := fun v => by by_cases h : v = a <;> simp [h] }
  rw [Matrix.adjugate_apply, ← Matrix.det_submatrix_equiv_self e]
  let C : Matrix Va Unit (ZMod 2) := fun i _ => A i.1 a
  let D : Matrix Va Va (ZMod 2) := A.submatrix Subtype.val Subtype.val
  have hblk : (A.updateRow a (Pi.single a 1)).submatrix e e =
      Matrix.fromBlocks (1 : Matrix Unit Unit (ZMod 2))
        (0 : Matrix Unit Va (ZMod 2)) C D := by
    ext x y
    cases x with
    | inl u =>
      cases y with
      | inl u' => simp [e, Matrix.fromBlocks]
      | inr v => simp [e, Matrix.fromBlocks, v.2]
    | inr u =>
      cases y with
      | inl u' => simp [e, C, Matrix.fromBlocks, u.2]
      | inr v => simp [e, D, Matrix.fromBlocks, u.2]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private lemma adjugate_mul_eq_sum_of_odd {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V (ZMod 2)} (hA : IsAlt A) (hodd : Odd (Fintype.card V))
    (a b x y : V) :
    A.adjugate a b * A.adjugate x y =
      ∑ u ∈ Finset.univ.filter (fun u : V → ZMod 2 => u a = 1 ∧ u b = 1 ∧ u x = 1 ∧ u y = 1),
        (A.submatrix (Subtype.val : {v : V // v ≠ a} → V) Subtype.val).det *
          ∏ j ∈ Finset.univ.erase a, (1 + (A.mulVec u) j) := by
  have hsum_even := even_card_add_finrank_ker_of_isAlt (Fintype.card V) V rfl A hA
  have hker_odd : Odd (Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin)) := by
    rcases hodd with ⟨k, hk⟩
    rcases hsum_even with ⟨m, hm⟩
    exact ⟨m - k - 1, by omega⟩
  by_cases hker1 : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = 1
  · have hker_ne_bot : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker1; omega
    obtain ⟨v, hv_mem, hv_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    have hker_eq : ∀ w : V → ZMod 2, A.mulVec w = 0 ↔ w = 0 ∨ w = v := by
      intro w
      constructor
      · intro hw
        have hw_mem : w ∈ LinearMap.ker A.mulVecLin := hw
        have hspan : Submodule.span (ZMod 2) {v} = LinearMap.ker A.mulVecLin := by
          apply Submodule.eq_of_le_of_finrank_eq
          · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
          · rw [finrank_span_singleton hv_ne0, hker1]
        rw [← hspan, Submodule.mem_span_singleton] at hw_mem
        obtain ⟨c, hc⟩ := hw_mem
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · left; simpa using hc.symm
        · right; simpa using hc.symm
      · rintro (rfl | rfl)
        · exact Matrix.mulVec_zero A
        · exact hv_mem
    have hdet0 : A.det = 0 := det_eq_zero_of_isAlt_odd hA hodd
    have hmul0 : A * A.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet0, zero_smul]
    have hcol : ∀ j : V, ∃ c : ZMod 2, ∀ i : V, A.adjugate i j = c * v i := by
      intro j
      have hj : A.mulVec (fun i => A.adjugate i j) = 0 := by
        ext r
        have h := congrFun (congrFun hmul0 r) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
      rcases (hker_eq _).mp hj with h0 | hv_eq
      · exact ⟨0, fun i => by simpa using congrFun h0 i⟩
      · exact ⟨1, fun i => by simpa using congrFun hv_eq i⟩
    choose c hc using hcol
    have hadj_symm : ∀ i j, A.adjugate i j = A.adjugate j i := by
      have ht : A.adjugateᵀ = A.adjugate := by
        rw [Matrix.adjugate_transpose, isAlt_transpose hA]
      intro i j
      exact congrFun (congrFun ht j) i
    have hv_exists : ∃ k : V, v k = 1 := by
      have hex : ∃ k : V, v k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hv_ne0 (funext hall)
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, zmod2_eq_one_of_ne_zero hk⟩
    obtain ⟨k₀, hk₀⟩ := hv_exists
    have hadj_k₀ : A.adjugate k₀ k₀ = 1 := by
      rw [Matrix.adjugate_apply]
      let M := A.updateRow k₀ (Pi.single k₀ 1)
      have hkerM : ∀ w : V → ZMod 2, M.mulVec w = 0 → w = 0 := by
        intro w hMw
        have hwk : w k₀ = 0 := by
          have h := congrFun hMw k₀
          simpa [M, Matrix.mulVec, dotProduct, Matrix.updateRow_self, Pi.single_apply] using h
        have hwo : ∀ j, j ≠ k₀ → (A.mulVec w) j = 0 := by
          intro j hj
          have h := congrFun hMw j
          simpa [M, Matrix.mulVec, dotProduct, Matrix.updateRow_ne hj] using h
        have hAk : (A.mulVec w) k₀ = 0 := by
          have hdot : ∑ j : V, v j * (A.mulVec w) j = 0 := by
            calc
              ∑ j : V, v j * (A.mulVec w) j
                = ∑ j : V, ∑ l : V, v j * (A j l * w l) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              _ = ∑ l : V, (∑ j : V, A l j * v j) * w l := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [hA.1 j l]; ring
              _ = ∑ l : V, (A.mulVec v) l * w l := rfl
              _ = 0 := by
                  refine Finset.sum_eq_zero fun l _ => ?_
                  have : (A.mulVec v) l = 0 := congrFun hv_mem l
                  rw [this, zero_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀, one_mul] at hdot
          have hrest : ∑ j ∈ Finset.univ.erase k₀, v j * (A.mulVec w) j = 0 :=
            Finset.sum_eq_zero fun j hj => by rw [hwo j (Finset.ne_of_mem_erase hj), mul_zero]
          simpa [hrest] using hdot
        have hAw : A.mulVec w = 0 := by
          ext j
          by_cases hj : j = k₀
          · subst hj; exact hAk
          · exact hwo j hj
        rcases (hker_eq w).mp hAw with rfl | rfl
        · rfl
        · exfalso; rw [hk₀] at hwk; exact one_ne_zero hwk
      have hdetM : M.det ≠ 0 := det_ne_zero_of_mulVec_eq_zero M hkerM
      exact zmod2_eq_one_of_ne_zero hdetM
    have hck₀ : c k₀ = 1 := by
      have h := hc k₀ k₀
      rw [hadj_k₀, hk₀, mul_one] at h
      exact h.symm
    have hadj_eq : ∀ i j : V, A.adjugate i j = v i * v j := by
      intro i j
      have h1 : c j = v j := by
        have := hadj_symm k₀ j
        rw [hc j k₀, hc k₀ j, hk₀, hck₀, mul_one, one_mul] at this
        exact this
      rw [hc j i, h1, mul_comm]
    rw [hadj_eq a b, hadj_eq x y, ← adjugate_diag_eq_submatrix_det A a, hadj_eq a a, zmod2_sq]
    by_cases hva : v a = 1
    · rw [hva, one_mul]
      have hprod_eval : ∀ u : V → ZMod 2, u a = 1 →
          (∏ j ∈ Finset.univ.erase a, (1 + (A.mulVec u) j)) = if u = v then 1 else 0 := by
        intro u hua
        split_ifs with huv
        · rw [huv]
          refine Finset.prod_eq_one fun j _ => ?_
          have hj : (A.mulVec v) j = 0 := congrFun hv_mem j
          rw [hj, add_zero]
        · have hAu_ne : A.mulVec u ≠ 0 := by
            intro h0
            rcases (hker_eq u).mp h0 with rfl | rfl
            · exact zero_ne_one hua
            · exact huv rfl
          have hex : ∃ j ∈ Finset.univ.erase a, (A.mulVec u) j ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hAu_ne
            ext j
            by_cases hj : j = a
            · rw [hj]
              have hquad : ∑ k : V, u k * (A.mulVec u) k = 0 := by
                have := isAlt_quad_form hA u
                convert this using 1
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => by ring
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hua, one_mul] at hquad
              have hrest : ∑ k ∈ Finset.univ.erase a, u k * (A.mulVec u) k = 0 :=
                Finset.sum_eq_zero fun k hk => by rw [hall k hk, mul_zero]
              simpa [hrest] using hquad
            · exact hall j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          obtain ⟨j, hj_mem, hj_ne⟩ := hex
          have hj1 : (A.mulVec u) j = 1 := zmod2_eq_one_of_ne_zero hj_ne
          exact Finset.prod_eq_zero hj_mem (by rw [hj1, zmod2_add_self])
      let U := Finset.univ.filter (fun u : V → ZMod 2 => u a = 1 ∧ u b = 1 ∧ u x = 1 ∧ u y = 1)
      have hsum_eq : (∑ u ∈ U, 1 * ∏ j ∈ Finset.univ.erase a, (1 + (A.mulVec u) j)) =
          ∑ u ∈ U, if u = v then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [one_mul, hprod_eval u (Finset.mem_filter.mp hu).2.1]
      rw [hsum_eq, Finset.sum_ite_eq']
      by_cases hvU : v ∈ U
      · simp only [hvU, ↓reduceIte]
        have hmem := (Finset.mem_filter.mp hvU).2
        rw [hmem.2.1, hmem.2.2.1, hmem.2.2.2]; decide
      · simp only [hvU, ↓reduceIte]
        have hnot : ¬ (v b = 1 ∧ v x = 1 ∧ v y = 1) := by
          intro h
          exact hvU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, h⟩)
        rcases zmod2_eq_zero_or_one (v b) with hb0 | hb1
        · simp [hb0]
        · rcases zmod2_eq_zero_or_one (v x) with hx0 | hx1
          · simp [hx0]
          · rcases zmod2_eq_zero_or_one (v y) with hy0 | hy1
            · simp [hy0]
            · exact absurd ⟨hb1, hx1, hy1⟩ hnot
    · have hva0 : v a = 0 := by
        rcases zmod2_eq_zero_or_one (v a) with h | h
        · exact h
        · exact absurd h hva
      simp [hva0]
  · have hge2 : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by
      rcases hker_odd with ⟨k, hk⟩
      omega
    rw [adjugate_eq_zero_of_two_le_finrank_ker A a b hge2, zero_mul,
      ← adjugate_diag_eq_submatrix_det A a, adjugate_eq_zero_of_two_le_finrank_ker A a a hge2]
    simp

-- === Section 4: Vanishing of the Boolean cube sum of adjugate products ===

private def adjMat {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (t : E → ZMod 2) :
    Matrix V V (ZMod 2) :=
  fun u v => edgeVal E t s(u, v)

private lemma adjMat_isAlt {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (t : E → ZMod 2) :
    IsAlt (adjMat E t) := by
  refine ⟨fun u v => by simp [adjMat, Sym2.eq_swap], fun u => ?_⟩
  simp only [adjMat, edgeVal]
  split_ifs with h
  · exact absurd (Sym2.mk_isDiag_iff.mpr rfl) (hE _ h)
  · rfl

private lemma submatrix_det_pfaffian_edgeVal {V : Type*} [Fintype V] [DecidableEq V]
    {W : Type*} [Fintype W] [DecidableEq W] (f : W → V)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (t : E → ZMod 2) :
    ((adjMat E t).submatrix f f).det =
      ∑ σ ∈ FPFInvol W, ∏ e ∈ (involEdges σ).image (Sym2.map f), edgeVal E t e := by
  have hAlt : IsAlt ((adjMat E t).submatrix f f) := by
    have hA := adjMat_isAlt hE t
    exact ⟨fun i j => hA.1 (f i) (f j), fun i => hA.2 (f i)⟩
  rw [det_eq_pfaffian hAlt]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← prod_edgeVal_image]
  refine Finset.prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u w => rfl

private lemma sum_adjugate_mul_eq_zero_of_even {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hE_card : E.card = 2 * Fintype.card V - 2)
    (hn : 3 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y) :
    (∑ t : E → ZMod 2, (adjMat E t).adjugate a b * (adjMat E t).adjugate x y) = 0 := by
  let Vab := {v : V // v ≠ a ∧ v ≠ b}
  let Vxy := {v : V // v ≠ x ∧ v ≠ y}
  have hcard_ab : Fintype.card Vab = Fintype.card V - 2 := by
    have h1 : Fintype.card Vab = (Finset.univ.filter (fun v : V => v ≠ a ∧ v ≠ b)).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun v : V => v ≠ a ∧ v ≠ b) =
        (Finset.univ.erase a).erase b := by ext v; simp [and_comm]
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hcard_xy : Fintype.card Vxy = Fintype.card V - 2 := by
    have h1 : Fintype.card Vxy = (Finset.univ.filter (fun v : V => v ≠ x ∧ v ≠ y)).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun v : V => v ≠ x ∧ v ≠ y) =
        (Finset.univ.erase x).erase y := by ext v; simp [and_comm]
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hrew : ∀ t : E → ZMod 2,
      (adjMat E t).adjugate a b * (adjMat E t).adjugate x y =
        ∑ σ₁ ∈ FPFInvol V, ∑ σ₂ ∈ FPFInvol Vab, ∑ σ₃ ∈ FPFInvol Vxy,
          ∏ e ∈ involEdges σ₁ ∪ (involEdges σ₂).image (Sym2.map Subtype.val) ∪
            (involEdges σ₃).image (Sym2.map Subtype.val), edgeVal E t e := by
    intro t
    have hA := adjMat_isAlt hE_nodiag t
    rw [adjugate_eq_det_mul_submatrix_of_even hA heven hab,
      adjugate_eq_det_mul_submatrix_of_even hA heven hxy]
    have hsq : (adjMat E t).det * ((adjMat E t).submatrix (Subtype.val : Vab → V) Subtype.val).det *
        ((adjMat E t).det * ((adjMat E t).submatrix (Subtype.val : Vxy → V) Subtype.val).det) =
        (adjMat E t).det * ((adjMat E t).submatrix (Subtype.val : Vab → V) Subtype.val).det *
          ((adjMat E t).submatrix (Subtype.val : Vxy → V) Subtype.val).det := by
      have h1 : (adjMat E t).det * (adjMat E t).det = (adjMat E t).det := zmod2_sq _
      calc
        _ = ((adjMat E t).det * (adjMat E t).det) *
              ((adjMat E t).submatrix (Subtype.val : Vab → V) Subtype.val).det *
              ((adjMat E t).submatrix (Subtype.val : Vxy → V) Subtype.val).det := by ring
        _ = _ := by rw [h1]
    rw [hsq]
    have hdet1 : (adjMat E t).det =
        ∑ σ₁ ∈ FPFInvol V, ∏ e ∈ involEdges σ₁, edgeVal E t e := by
      simpa [Sym2.map_id] using submatrix_det_pfaffian_edgeVal (id : V → V) hE_nodiag t
    rw [hdet1, submatrix_det_pfaffian_edgeVal (Subtype.val : Vab → V) hE_nodiag t,
      submatrix_det_pfaffian_edgeVal (Subtype.val : Vxy → V) hE_nodiag t]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, prod_edgeVal_mul]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    exact Finset.sum_comm
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ₁ hσ₁ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ₂ hσ₂ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ₃ hσ₃ => ?_
  refine sum_prod_edgeVal_eq_zero E ?_
  have hc1 := card_involEdges hσ₁
  have hc2 := card_involEdges hσ₂
  have hc3 := card_involEdges hσ₃
  have hle1 : ((involEdges σ₁ ∪ (involEdges σ₂).image (Sym2.map Subtype.val)) ∪
      (involEdges σ₃).image (Sym2.map Subtype.val)).card ≤
      (involEdges σ₁).card + ((involEdges σ₂).image (Sym2.map Subtype.val)).card +
      ((involEdges σ₃).image (Sym2.map Subtype.val)).card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have him2 : ((involEdges σ₂).image (Sym2.map Subtype.val)).card ≤ (involEdges σ₂).card :=
    Finset.card_image_le
  have him3 : ((involEdges σ₃).image (Sym2.map Subtype.val)).card ≤ (involEdges σ₃).card :=
    Finset.card_image_le
  omega

private lemma sum_adjugate_mul_eq_zero_of_odd {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hE_card : E.card = 2 * Fintype.card V - 2)
    (hn : 3 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (a b x y : V) :
    (∑ t : E → ZMod 2, (adjMat E t).adjugate a b * (adjMat E t).adjugate x y) = 0 := by
  let Va := {v : V // v ≠ a}
  have hcard_a : Fintype.card Va = Fintype.card V - 1 := by
    have h1 : Fintype.card Va = (Finset.univ.filter (fun v : V => v ≠ a)).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun v : V => v ≠ a) = Finset.univ.erase a := by
      ext v; simp
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let U := Finset.univ.filter (fun u : V → ZMod 2 => u a = 1 ∧ u b = 1 ∧ u x = 1 ∧ u y = 1)
  have hrew : ∀ t : E → ZMod 2,
      (adjMat E t).adjugate a b * (adjMat E t).adjugate x y =
        ∑ u ∈ U, ((adjMat E t).submatrix (Subtype.val : Va → V) Subtype.val).det *
          ∏ j ∈ Finset.univ.erase a, (1 + ((adjMat E t).mulVec u) j) := fun t =>
    adjugate_mul_eq_sum_of_odd (adjMat_isAlt hE_nodiag t) hodd a b x y
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  let opts : Finset (Option V) := insert none ((Finset.univ.filter (fun k : V => u k = 1)).image some)
  let optSet (j : V) : Option V → Finset (Sym2 V)
    | none => ∅
    | some k => {s(j, k)}
  have hlin : ∀ (t : E → ZMod 2) (j : V),
      1 + ((adjMat E t).mulVec u) j = ∑ o ∈ opts, ∏ e ∈ optSet j o, edgeVal E t e := by
    intro t j
    have hnone : none ∉ (Finset.univ.filter (fun k : V => u k = 1)).image some := by
      simp
    rw [Finset.sum_insert hnone, Finset.prod_empty]
    congr 1
    rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    simp only [Matrix.mulVec, dotProduct, optSet, Finset.prod_singleton, adjMat]
    symm
    calc
      ∑ k ∈ Finset.univ.filter (fun k : V => u k = 1), edgeVal E t s(j, k)
        = ∑ k ∈ Finset.univ.filter (fun k : V => u k = 1), edgeVal E t s(j, k) * u k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [(Finset.mem_filter.mp hk).2, mul_one]
      _ = ∑ k : V, edgeVal E t s(j, k) * u k := by
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          have hne1 : u k ≠ 1 := by simpa [Finset.mem_filter] using hk
          rcases zmod2_eq_zero_or_one (u k) with h0 | h1
          · rw [h0, mul_zero]
          · exact absurd h1 hne1
  have hprod_lin : ∀ t : E → ZMod 2,
      (∏ j ∈ Finset.univ.erase a, (1 + ((adjMat E t).mulVec u) j)) =
        ∑ f ∈ (Finset.univ.erase a).pi (fun _ => opts),
          ∏ e ∈ (Finset.univ.erase a).attach.biUnion (fun j => optSet j.1 (f j.1 j.2)),
            edgeVal E t e := by
    intro t
    calc
      ∏ j ∈ Finset.univ.erase a, (1 + ((adjMat E t).mulVec u) j)
        = ∏ j ∈ Finset.univ.erase a, ∑ o ∈ opts, ∏ e ∈ optSet j o, edgeVal E t e :=
          Finset.prod_congr rfl fun j _ => hlin t j
      _ = ∑ f ∈ (Finset.univ.erase a).pi (fun _ => opts),
            ∏ j ∈ (Finset.univ.erase a).attach, ∏ e ∈ optSet j.1 (f j.1 j.2), edgeVal E t e :=
          Finset.prod_sum _ _ _
      _ = ∑ f ∈ (Finset.univ.erase a).pi (fun _ => opts),
            ∏ e ∈ (Finset.univ.erase a).attach.biUnion (fun j => optSet j.1 (f j.1 j.2)),
              edgeVal E t e := by
          refine Finset.sum_congr rfl fun f _ => prod_edgeVal_biUnion E t _ _
  have hterm : ∀ t : E → ZMod 2,
      ((adjMat E t).submatrix (Subtype.val : Va → V) Subtype.val).det *
        (∏ j ∈ Finset.univ.erase a, (1 + ((adjMat E t).mulVec u) j)) =
        ∑ σ ∈ FPFInvol Va, ∑ f ∈ (Finset.univ.erase a).pi (fun _ => opts),
          ∏ e ∈ (involEdges σ).image (Sym2.map Subtype.val) ∪
            (Finset.univ.erase a).attach.biUnion (fun j => optSet j.1 (f j.1 j.2)),
            edgeVal E t e := by
    intro t
    rw [submatrix_det_pfaffian_edgeVal (Subtype.val : Va → V) hE_nodiag t, hprod_lin t]
    simp_rw [Finset.sum_mul, Finset.mul_sum, prod_edgeVal_mul]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  refine sum_prod_edgeVal_eq_zero E ?_
  have hcσ := card_involEdges hσ
  have hbi : ((Finset.univ.erase a).attach.biUnion (fun j => optSet j.1 (f j.1 j.2))).card ≤
      Fintype.card V - 1 := by
    calc
      ((Finset.univ.erase a).attach.biUnion (fun j => optSet j.1 (f j.1 j.2))).card
        ≤ ∑ j ∈ (Finset.univ.erase a).attach, (optSet j.1 (f j.1 j.2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ (Finset.univ.erase a).attach, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          cases f j.1 j.2 <;> simp [optSet]
      _ = Fintype.card V - 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
  have hle : ((involEdges σ).image (Sym2.map Subtype.val) ∪
      (Finset.univ.erase a).attach.biUnion (fun j => optSet j.1 (f j.1 j.2))).card ≤
      ((involEdges σ).image (Sym2.map Subtype.val)).card +
      ((Finset.univ.erase a).attach.biUnion (fun j => optSet j.1 (f j.1 j.2))).card :=
    Finset.card_union_le _ _
  have him : ((involEdges σ).image (Sym2.map Subtype.val)).card ≤ (involEdges σ).card :=
    Finset.card_image_le
  omega

private lemma sum_adjugate_mul_eq_zero {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hE_card : E.card = 2 * Fintype.card V - 2)
    (hn : 3 ≤ Fintype.card V) {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y) :
    (∑ t : E → ZMod 2, (adjMat E t).adjugate a b * (adjMat E t).adjugate x y) = 0 := by
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · exact sum_adjugate_mul_eq_zero_of_even hE_nodiag hE_card hn heven hab hxy
  · exact sum_adjugate_mul_eq_zero_of_odd hE_nodiag hE_card hn hodd a b x y

-- === Section 5: Combinatorial expansion and cycle-reversal cancellation ===

private def permEdges {V : Type*} [Fintype V] [DecidableEq V]
    (b : V) (σ : Equiv.Perm V) : Finset (Sym2 V) :=
  (Finset.univ.erase b).image (fun u : V => s(u, σ u))

private lemma adjugate_adjMat_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (t : E → ZMod 2) (a b : V) :
    (adjMat E t).adjugate a b =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V => σ b = a),
        ∏ e ∈ permEdges b σ, edgeVal E t e := by
  rw [Matrix.adjugate_apply, det_eq_sum_perm_zmod2]
  have hsplit : ∀ σ : Equiv.Perm V,
      (∏ u : V, (adjMat E t).updateRow b (Pi.single a 1) u (σ u)) =
        if σ b = a then ∏ e ∈ permEdges b σ, edgeVal E t e else 0 := by
    intro σ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs with hba
    · rw [one_mul]
      have hrest : (∏ u ∈ Finset.univ.erase b,
          (adjMat E t).updateRow b (Pi.single a 1) u (σ u)) =
          ∏ u ∈ Finset.univ.erase b, edgeVal E t s(u, σ u) := by
        refine Finset.prod_congr rfl fun u hu => ?_
        rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hu)]
        rfl
      rw [hrest, prod_edgeVal_image]
      rfl
    · rw [zero_mul]
  simp_rw [hsplit]
  rw [← Finset.sum_filter]

private lemma perm_apply_inv {V : Type*} (σ : Equiv.Perm V) (u : V) : σ (σ⁻¹ u) = u := by simp

private lemma perm_inv_apply {V : Type*} (σ : Equiv.Perm V) (u : V) : σ⁻¹ (σ u) = u := by simp

private lemma sameCycle_inv_right {V : Type*} (σ : Equiv.Perm V) (v₀ u : V) :
    σ.SameCycle v₀ (σ⁻¹ u) ↔ σ.SameCycle v₀ u := by
  have h := Equiv.Perm.sameCycle_apply_right (f := σ) (x := v₀) (y := σ⁻¹ u)
  rw [perm_apply_inv] at h
  exact h.symm

open scoped Classical in
private noncomputable def revCycle {V : Type*} (σ : Equiv.Perm V) (v₀ : V) : Equiv.Perm V :=
  { toFun := fun u => if σ.SameCycle v₀ u then σ⁻¹ u else σ u
    invFun := fun u => if σ.SameCycle v₀ u then σ u else σ⁻¹ u
    left_inv := fun u => by
      dsimp only
      by_cases h : σ.SameCycle v₀ u
      · have h' : σ.SameCycle v₀ (σ⁻¹ u) := (sameCycle_inv_right σ v₀ u).mpr h
        rw [if_pos h, if_pos h', perm_apply_inv]
      · have h' : ¬ σ.SameCycle v₀ (σ u) := by rwa [Equiv.Perm.sameCycle_apply_right]
        rw [if_neg h, if_neg h', perm_inv_apply]
    right_inv := fun u => by
      dsimp only
      by_cases h : σ.SameCycle v₀ u
      · have h' : σ.SameCycle v₀ (σ u) := by rwa [Equiv.Perm.sameCycle_apply_right]
        rw [if_pos h, if_pos h', perm_inv_apply]
      · have h' : ¬ σ.SameCycle v₀ (σ⁻¹ u) := by rwa [sameCycle_inv_right]
        rw [if_neg h, if_neg h', perm_apply_inv] }

private lemma revCycle_apply {V : Type*} (σ : Equiv.Perm V) (v₀ u : V) :
    revCycle σ v₀ u = @ite _ (σ.SameCycle v₀ u) (Classical.propDecidable _) (σ⁻¹ u) (σ u) := rfl

private lemma revCycle_symm_apply {V : Type*} (σ : Equiv.Perm V) (v₀ u : V) :
    (revCycle σ v₀)⁻¹ u = @ite _ (σ.SameCycle v₀ u) (Classical.propDecidable _) (σ u) (σ⁻¹ u) := rfl

private lemma revCycle_sameCycle_iff {V : Type*}
    (σ : Equiv.Perm V) (v₀ u w : V) :
    (revCycle σ v₀).SameCycle u w ↔ σ.SameCycle u w := by
  classical
  have hstep : ∀ z : V, σ.SameCycle z ((revCycle σ v₀) z) := by
    intro z
    rw [revCycle_apply]
    split_ifs
    · exact (sameCycle_inv_right σ z z).mpr (Equiv.Perm.SameCycle.refl σ z)
    · exact (Equiv.Perm.sameCycle_apply_right (f := σ)).mpr (Equiv.Perm.SameCycle.refl σ z)
  have hstep_inv : ∀ z : V, σ.SameCycle z ((revCycle σ v₀)⁻¹ z) := by
    intro z
    rw [revCycle_symm_apply]
    split_ifs
    · exact (Equiv.Perm.sameCycle_apply_right (f := σ)).mpr (Equiv.Perm.SameCycle.refl σ z)
    · exact (sameCycle_inv_right σ z z).mpr (Equiv.Perm.SameCycle.refl σ z)
  have hpow_same : ∀ (k : ℤ) (z : V), σ.SameCycle z (((revCycle σ v₀) ^ k) z) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro z; simpa using Equiv.Perm.SameCycle.refl σ z
    | succ n ih =>
      intro z
      rw [_root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact (hstep z).trans (ih ((revCycle σ v₀) z))
    | pred n ih =>
      intro z
      rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
      exact (hstep_inv z).trans (ih ((revCycle σ v₀)⁻¹ z))
  constructor
  · rintro ⟨k, rfl⟩
    exact hpow_same k u
  · rintro ⟨k, rfl⟩
    by_cases hv : σ.SameCycle v₀ u
    · refine ⟨-k, ?_⟩
      have hact : ∀ m : ℤ, ∀ z : V, σ.SameCycle v₀ z → ((revCycle σ v₀) ^ m) z = (σ ^ (-m)) z := by
        intro m
        induction m using Int.induction_on with
        | zero => intro z _; simp
        | succ n ih =>
          intro z hz
          have hz1 : σ.SameCycle v₀ (σ⁻¹ z) := (sameCycle_inv_right σ v₀ z).mpr hz
          rw [_root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]
          have hr : revCycle σ v₀ z = σ⁻¹ z := by rw [revCycle_apply, if_pos hz]
          rw [hr, ih _ hz1]
          have : -(↑n + 1 : ℤ) = -↑n + (-1) := by ring
          rw [this, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
        | pred n ih =>
          intro z hz
          have hz1 : σ.SameCycle v₀ (σ z) := by rwa [Equiv.Perm.sameCycle_apply_right]
          rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
          have hr : (revCycle σ v₀)⁻¹ z = σ z := by rw [revCycle_symm_apply, if_pos hz]
          rw [hr, ih _ hz1]
          have : -((-↑n : ℤ) + (-1)) = -(-↑n) + 1 := by ring
          rw [this, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rw [hact (-k) u hv, neg_neg]
    · refine ⟨k, ?_⟩
      have hact : ∀ m : ℤ, ∀ z : V, ¬ σ.SameCycle v₀ z → ((revCycle σ v₀) ^ m) z = (σ ^ m) z := by
        intro m
        induction m using Int.induction_on with
        | zero => intro z _; simp
        | succ n ih =>
          intro z hz
          have hz1 : ¬ σ.SameCycle v₀ (σ z) := by rwa [Equiv.Perm.sameCycle_apply_right]
          rw [_root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]
          have hr : revCycle σ v₀ z = σ z := by rw [revCycle_apply, if_neg hz]
          rw [hr, ih _ hz1, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]
        | pred n ih =>
          intro z hz
          have hz1 : ¬ σ.SameCycle v₀ (σ⁻¹ z) := by rwa [sameCycle_inv_right]
          rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
          have hr : (revCycle σ v₀)⁻¹ z = σ⁻¹ z := by rw [revCycle_symm_apply, if_neg hz]
          rw [hr, ih _ hz1, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
      exact hact k u hv

private lemma revCycle_invol {V : Type*} (σ : Equiv.Perm V) (v₀ : V) :
    revCycle (revCycle σ v₀) v₀ = σ := by
  ext u
  rw [revCycle_apply]
  by_cases h : σ.SameCycle v₀ u
  · have h' : (revCycle σ v₀).SameCycle v₀ u := (revCycle_sameCycle_iff σ v₀ v₀ u).mpr h
    rw [if_pos h', revCycle_symm_apply, if_pos h]
  · have h' : ¬ (revCycle σ v₀).SameCycle v₀ u := fun hc =>
      h ((revCycle_sameCycle_iff σ v₀ v₀ u).mp hc)
    rw [if_neg h', revCycle_apply, if_neg h]

private lemma revCycle_edges {V : Type*} [Fintype V] [DecidableEq V]
    {b v₀ : V} {σ : Equiv.Perm V} (hb : ¬ σ.SameCycle v₀ b) :
    permEdges b (revCycle σ v₀) = permEdges b σ := by
  ext e
  simp only [permEdges, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨u, hub, rfl⟩
    by_cases hu : σ.SameCycle v₀ u
    · refine ⟨σ⁻¹ u, ?_, ?_⟩
      · intro hinv
        apply hb
        rw [← hinv]
        exact (sameCycle_inv_right σ v₀ u).mpr hu
      · rw [revCycle_apply, if_pos hu, perm_apply_inv, Sym2.eq_swap]
    · exact ⟨u, hub, by rw [revCycle_apply, if_neg hu]⟩
  · rintro ⟨u, hub, rfl⟩
    by_cases hu : σ.SameCycle v₀ u
    · refine ⟨σ u, ?_, ?_⟩
      · intro hsu
        apply hb
        rw [← hsu]
        rwa [Equiv.Perm.sameCycle_apply_right]
      · have hsu : σ.SameCycle v₀ (σ u) := by rwa [Equiv.Perm.sameCycle_apply_right]
        rw [revCycle_apply, if_pos hsu, perm_inv_apply, Sym2.eq_swap]
    · exact ⟨u, hub, by rw [revCycle_apply, if_neg hu]⟩

private lemma valid_pair_no_two_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag)
    {b : V} {σ : Equiv.Perm V}
    (hcard : (permEdges b σ).card = Fintype.card V - 1)
    (hsub : permEdges b σ ⊆ E)
    {v₀ : V} (hv₀ : v₀ ≠ b) (hσv₀ : σ v₀ ≠ b) :
    σ (σ v₀) ≠ v₀ := by
  have hinj : Set.InjOn (fun u : V => s(u, σ u)) (Finset.univ.erase b : Set V) := by
    apply Finset.injOn_of_card_image_eq
    change (permEdges b σ).card = (Finset.univ.erase b).card
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
  intro h2
  have heq : s(v₀, σ v₀) = s(σ v₀, σ (σ v₀)) := by rw [h2, Sym2.eq_swap]
  have hsame : v₀ = σ v₀ :=
    hinj (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hv₀, Finset.mem_univ _⟩))
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hσv₀, Finset.mem_univ _⟩)) heq
  have hmem : s(v₀, σ v₀) ∈ E :=
    hsub (Finset.mem_image.mpr ⟨v₀, Finset.mem_erase.mpr ⟨hv₀, Finset.mem_univ _⟩, rfl⟩)
  exact hE_nodiag _ hmem (by rw [← hsame]; exact Sym2.mk_isDiag_iff.mpr rfl)

private lemma even_hamPairs {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hE_card : E.card = 2 * Fintype.card V - 2)
    (hn : 3 ≤ Fintype.card V) {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y) :
    ((Finset.univ.filter (fun sr : Equiv.Perm V × Equiv.Perm V =>
        sr.1 b = a ∧ sr.2 y = x ∧ permEdges b sr.1 ∪ permEdges y sr.2 = E ∧
        (∀ v : V, sr.1.SameCycle a v) ∧ (∀ v : V, sr.2.SameCycle x v))).card : ZMod 2) = 0 := by
  classical
  let PermPair := Finset.univ.filter (fun sr : Equiv.Perm V × Equiv.Perm V =>
    sr.1 b = a ∧ sr.2 y = x)
  let ValidPairs := PermPair.filter (fun sr => permEdges b sr.1 ∪ permEdges y sr.2 = E)
  have hvalid_zero : (ValidPairs.card : ZMod 2) = 0 := by
    have hsum0 := sum_adjugate_mul_eq_zero hE_nodiag hE_card hn hab hxy
    have hcalc : (∑ t : E → ZMod 2, (adjMat E t).adjugate a b * (adjMat E t).adjugate x y) =
        (ValidPairs.card : ZMod 2) := by
      simp_rw [adjugate_adjMat_eq_sum]
      have hexp : ∀ t : E → ZMod 2,
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V => σ b = a),
              ∏ e ∈ permEdges b σ, edgeVal E t e) *
            (∑ ρ ∈ Finset.univ.filter (fun ρ : Equiv.Perm V => ρ y = x),
              ∏ e ∈ permEdges y ρ, edgeVal E t e) =
            ∑ sr ∈ PermPair, ∏ e ∈ permEdges b sr.1 ∪ permEdges y sr.2, edgeVal E t e := by
        intro t
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hprod : Finset.univ.filter (fun σ : Equiv.Perm V => σ b = a) ×ˢ
            Finset.univ.filter (fun ρ : Equiv.Perm V => ρ y = x) = PermPair := by
          ext ⟨σ, ρ⟩; simp [PermPair]
        rw [hprod]
        refine Finset.sum_congr rfl fun sr _ => prod_edgeVal_mul E t _ _
      simp_rw [hexp]
      rw [Finset.sum_comm]
      simp_rw [sum_prod_edgeVal]
      rw [Finset.sum_boole]
    rw [← hcalc, hsum0]
  let HamPairs := ValidPairs.filter (fun sr =>
    (∀ v : V, sr.1.SameCycle a v) ∧ (∀ v : V, sr.2.SameCycle x v))
  let NonHamPairs := ValidPairs.filter (fun sr =>
    ¬ ((∀ v : V, sr.1.SameCycle a v) ∧ (∀ v : V, sr.2.SameCycle x v)))
  have hcard_split : (ValidPairs.card : ZMod 2) = (HamPairs.card : ZMod 2) + (NonHamPairs.card : ZMod 2) := by
    have hnat : ValidPairs.card = HamPairs.card + NonHamPairs.card := by
      have hsum := Finset.sum_filter_add_sum_filter_not ValidPairs
        (fun sr => (∀ v : V, sr.1.SameCycle a v) ∧ (∀ v : V, sr.2.SameCycle x v)) (fun _ => (1 : ℕ))
      simpa [HamPairs, NonHamPairs] using hsum.symm
    rw [hnat, Nat.cast_add]
  let ord : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let pickMin (σ : Equiv.Perm V) (s : V) : V :=
    if h : (Finset.univ.filter (fun v : V => ¬ σ.SameCycle s v)).Nonempty then
      ord.symm (((Finset.univ.filter (fun v : V => ¬ σ.SameCycle s v)).image ord).min'
        (h.image ord))
    else s
  have hpick_spec : ∀ (σ : Equiv.Perm V) (s : V), (¬ ∀ v : V, σ.SameCycle s v) →
      ¬ σ.SameCycle s (pickMin σ s) ∧
      ∀ τ : Equiv.Perm V, (∀ v, τ.SameCycle s v ↔ σ.SameCycle s v) →
        pickMin τ s = pickMin σ s := by
    intro σ s hnot
    have hne : (Finset.univ.filter (fun v : V => ¬ σ.SameCycle s v)).Nonempty := by
      push Not at hnot
      obtain ⟨v, hv⟩ := hnot
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    refine ⟨?_, ?_⟩
    · simp only [pickMin, hne, ↓reduceDIte]
      have hmem := Finset.min'_mem ((Finset.univ.filter (fun v : V => ¬ σ.SameCycle s v)).image ord)
        (hne.image ord)
      obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hmem
      rw [← hweq, Equiv.symm_apply_apply]
      exact (Finset.mem_filter.mp hw).2
    · intro τ hτ
      have hset : Finset.univ.filter (fun v : V => ¬ τ.SameCycle s v) =
          Finset.univ.filter (fun v : V => ¬ σ.SameCycle s v) := by
        ext v; simp [hτ v]
      simp only [pickMin, hset]
  let φ : Equiv.Perm V × Equiv.Perm V → Equiv.Perm V × Equiv.Perm V := fun sr =>
    if ¬ ∀ v : V, sr.1.SameCycle a v then
      (revCycle sr.1 (pickMin sr.1 a), sr.2)
    else
      (sr.1, revCycle sr.2 (pickMin sr.2 x))
  have hvalid_cards : ∀ sr ∈ ValidPairs,
      (permEdges b sr.1).card = Fintype.card V - 1 ∧
      (permEdges y sr.2).card = Fintype.card V - 1 ∧
      permEdges b sr.1 ⊆ E ∧ permEdges y sr.2 ⊆ E := by
    intro sr hsr
    have hu : permEdges b sr.1 ∪ permEdges y sr.2 = E := (Finset.mem_filter.mp hsr).2
    have hle1 : (permEdges b sr.1).card ≤ Fintype.card V - 1 := by
      calc (permEdges b sr.1).card ≤ (Finset.univ.erase b).card := Finset.card_image_le
        _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hle2 : (permEdges y sr.2).card ≤ Fintype.card V - 1 := by
      calc (permEdges y sr.2).card ≤ (Finset.univ.erase y).card := Finset.card_image_le
        _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hunion := Finset.card_union_le (permEdges b sr.1) (permEdges y sr.2)
    rw [hu, hE_card] at hunion
    refine ⟨by omega, by omega, hu ▸ Finset.subset_union_left, hu ▸ Finset.subset_union_right⟩
  have hnonHam_zero : (NonHamPairs.card : ZMod 2) = 0 := by
    have : (NonHamPairs.card : ZMod 2) = ∑ _sr ∈ NonHamPairs, (1 : ZMod 2) := by simp
    rw [this]
    refine sum_eq_zero_of_fpf_invol NonHamPairs (fun _ => (1 : ZMod 2)) φ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro sr hsr
      have hval : sr ∈ ValidPairs := (Finset.mem_filter.mp hsr).1
      have hba : sr.1 b = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hval).1).2.1
      have hyx : sr.2 y = x := (Finset.mem_filter.mp (Finset.mem_filter.mp hval).1).2.2
      have hunion : permEdges b sr.1 ∪ permEdges y sr.2 = E := (Finset.mem_filter.mp hval).2
      have hnot : ¬ ((∀ v, sr.1.SameCycle a v) ∧ (∀ v, sr.2.SameCycle x v)) :=
        (Finset.mem_filter.mp hsr).2
      by_cases h1 : ∀ v, sr.1.SameCycle a v
      · have h2 : ¬ ∀ v, sr.2.SameCycle x v := fun h => hnot ⟨h1, h⟩
        have hφ : φ sr = (sr.1, revCycle sr.2 (pickMin sr.2 x)) := by
          dsimp only [φ]; rw [if_neg (not_not.mpr h1)]
        rw [hφ]
        have hv₀ := (hpick_spec sr.2 x h2).1
        have hny : ¬ sr.2.SameCycle (pickMin sr.2 x) y := by
          intro hc
          apply hv₀
          have hxyc : sr.2.SameCycle x y :=
            (Equiv.Perm.sameCycle_apply_right (f := sr.2) (x := x) (y := y)).mp (by rw [hyx])
          exact hxyc.trans hc.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hba, ?_⟩, ?_⟩, ?_⟩
        · rw [revCycle_apply, if_neg hny, hyx]
        · dsimp only; rw [revCycle_edges hny, hunion]
        · intro h
          exact h2 fun v => (revCycle_sameCycle_iff sr.2 (pickMin sr.2 x) x v).mp (h.2 v)
      · have hφ : φ sr = (revCycle sr.1 (pickMin sr.1 a), sr.2) := by
          dsimp only [φ]; rw [if_pos h1]
        rw [hφ]
        have hv₀ := (hpick_spec sr.1 a h1).1
        have hnb : ¬ sr.1.SameCycle (pickMin sr.1 a) b := by
          intro hc
          apply hv₀
          have habc : sr.1.SameCycle a b :=
            (Equiv.Perm.sameCycle_apply_right (f := sr.1) (x := a) (y := b)).mp (by rw [hba])
          exact habc.trans hc.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_, hyx⟩, ?_⟩, ?_⟩
        · rw [revCycle_apply, if_neg hnb, hba]
        · dsimp only; rw [revCycle_edges hnb, hunion]
        · intro h
          exact h1 fun v => (revCycle_sameCycle_iff sr.1 (pickMin sr.1 a) a v).mp (h.1 v)
    · intro sr hsr
      by_cases h1 : ∀ v, sr.1.SameCycle a v
      · have hnot := (Finset.mem_filter.mp hsr).2
        have h2 : ¬ ∀ v, sr.2.SameCycle x v := fun h => hnot ⟨h1, h⟩
        have hφ1 : φ sr = (sr.1, revCycle sr.2 (pickMin sr.2 x)) := by
          dsimp only [φ]; rw [if_neg (not_not.mpr h1)]
        rw [hφ1]
        have hφ2 : φ (sr.1, revCycle sr.2 (pickMin sr.2 x)) =
            (sr.1, revCycle (revCycle sr.2 (pickMin sr.2 x))
              (pickMin (revCycle sr.2 (pickMin sr.2 x)) x)) := by
          dsimp only [φ]; rw [if_neg (not_not.mpr h1)]
        rw [hφ2]
        have hpick := (hpick_spec sr.2 x h2).2 (revCycle sr.2 (pickMin sr.2 x))
          (fun v => revCycle_sameCycle_iff sr.2 (pickMin sr.2 x) x v)
        rw [hpick, revCycle_invol]
      · have hφ1 : φ sr = (revCycle sr.1 (pickMin sr.1 a), sr.2) := by
          dsimp only [φ]; rw [if_pos h1]
        rw [hφ1]
        have h1' : ¬ ∀ v, (revCycle sr.1 (pickMin sr.1 a)).SameCycle a v := fun h =>
          h1 fun v => (revCycle_sameCycle_iff sr.1 (pickMin sr.1 a) a v).mp (h v)
        have hφ2 : φ (revCycle sr.1 (pickMin sr.1 a), sr.2) =
            (revCycle (revCycle sr.1 (pickMin sr.1 a))
              (pickMin (revCycle sr.1 (pickMin sr.1 a)) a), sr.2) := by
          dsimp only [φ]; rw [if_pos h1']
        rw [hφ2]
        have hpick := (hpick_spec sr.1 a h1).2 (revCycle sr.1 (pickMin sr.1 a))
          (fun v => revCycle_sameCycle_iff sr.1 (pickMin sr.1 a) a v)
        rw [hpick, revCycle_invol]
    · intro sr hsr heq
      have hval : sr ∈ ValidPairs := (Finset.mem_filter.mp hsr).1
      have hba : sr.1 b = a := (Finset.mem_filter.mp (Finset.mem_filter.mp hval).1).2.1
      have hyx : sr.2 y = x := (Finset.mem_filter.mp (Finset.mem_filter.mp hval).1).2.2
      obtain ⟨hc1, hc2, hs1, hs2⟩ := hvalid_cards sr hval
      by_cases h1 : ∀ v, sr.1.SameCycle a v
      · have h2 : ¬ ∀ v, sr.2.SameCycle x v := fun h => (Finset.mem_filter.mp hsr).2 ⟨h1, h⟩
        have hφ : φ sr = (sr.1, revCycle sr.2 (pickMin sr.2 x)) := by
          dsimp only [φ]; rw [if_neg (not_not.mpr h1)]
        rw [hφ] at heq
        have hr := congrArg Prod.snd heq
        let v₀ := pickMin sr.2 x
        have hv₀ : ¬ sr.2.SameCycle x v₀ := (hpick_spec sr.2 x h2).1
        have hne_y : v₀ ≠ y := by
          intro h
          apply hv₀
          rw [h]
          exact (Equiv.Perm.sameCycle_apply_right (f := sr.2)).mp (by rw [hyx])
        have hne_sy : sr.2 v₀ ≠ y := by
          intro h
          have hxyc : sr.2.SameCycle x y :=
            (Equiv.Perm.sameCycle_apply_right (f := sr.2)).mp (by rw [hyx])
          apply hv₀
          exact (Equiv.Perm.sameCycle_apply_right (f := sr.2)).mp (by rw [h]; exact hxyc)
        have hno2 := valid_pair_no_two_cycle hE_nodiag hc2 hs2 hne_y hne_sy
        have hv : revCycle sr.2 v₀ v₀ = sr.2 v₀ := congrArg (fun f : Equiv.Perm V => f v₀) hr
        rw [revCycle_apply, if_pos (Equiv.Perm.SameCycle.refl sr.2 v₀)] at hv
        apply hno2
        have := congrArg sr.2 hv
        simpa using this.symm
      · have hφ : φ sr = (revCycle sr.1 (pickMin sr.1 a), sr.2) := by
          dsimp only [φ]; rw [if_pos h1]
        rw [hφ] at heq
        have hl := congrArg Prod.fst heq
        let v₀ := pickMin sr.1 a
        have hv₀ : ¬ sr.1.SameCycle a v₀ := (hpick_spec sr.1 a h1).1
        have hne_b : v₀ ≠ b := by
          intro h
          apply hv₀
          rw [h]
          exact (Equiv.Perm.sameCycle_apply_right (f := sr.1)).mp (by rw [hba])
        have hne_sb : sr.1 v₀ ≠ b := by
          intro h
          have habc : sr.1.SameCycle a b :=
            (Equiv.Perm.sameCycle_apply_right (f := sr.1)).mp (by rw [hba])
          apply hv₀
          exact (Equiv.Perm.sameCycle_apply_right (f := sr.1)).mp (by rw [h]; exact habc)
        have hno2 := valid_pair_no_two_cycle hE_nodiag hc1 hs1 hne_b hne_sb
        have hv : revCycle sr.1 v₀ v₀ = sr.1 v₀ := congrArg (fun f : Equiv.Perm V => f v₀) hl
        rw [revCycle_apply, if_pos (Equiv.Perm.SameCycle.refl sr.1 v₀)] at hv
        apply hno2
        have := congrArg sr.1 hv
        simpa using this.symm
  rw [hvalid_zero, hnonHam_zero, add_zero] at hcard_split
  have hham_eq : HamPairs = Finset.univ.filter (fun sr : Equiv.Perm V × Equiv.Perm V =>
      sr.1 b = a ∧ sr.2 y = x ∧ permEdges b sr.1 ∪ permEdges y sr.2 = E ∧
      (∀ v : V, sr.1.SameCycle a v) ∧ (∀ v : V, sr.2.SameCycle x v)) := by
    ext ⟨σ, ρ⟩
    simp only [HamPairs, ValidPairs, PermPair, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [← hham_eq]
  exact hcard_split.symm

-- === Section 6: Converting between Hamiltonian paths and single-cycle permutations ===

private lemma walkOfChain_exists {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    ∃ p : G.Walk (l.head hl) (l.getLast hl),
      p.support = l ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : ℕ, ∃ (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨Walk.nil, by simp, ?_⟩
      intro e; simp
    | cons b t' =>
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hadj_t : ∀ i : ℕ, (hi : i + 1 < (b :: t').length) →
          G.Adj (b :: t')[i] (b :: t')[i + 1] := by
        intro i hi
        have h1 := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1
      obtain ⟨q, hq_sup, hq_edges⟩ := ih ht_ne hadj_t
      have hab : G.Adj a ((b :: t').head ht_ne) := hadj 0 (by simp)
      refine ⟨(Walk.cons hab q).copy (List.head_cons (a := a) (l := b :: t') (h := hl)).symm
          (List.getLast_cons ht_ne).symm, ?_, ?_⟩
      · simp only [Walk.support_copy, Walk.support_cons, hq_sup]
      · intro e
        simp only [Walk.edges_copy, Walk.edges_cons, List.mem_cons, hq_edges]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; rfl
          | succ i' =>
            right
            exact ⟨i', by simp only [List.length_cons] at hi ⊢; omega, by simp⟩

private lemma perm_of_hamPath {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp_path : p.IsPath) (hp_ham : ∀ w : V, w ∈ p.support)
    (hn : 3 ≤ Fintype.card V) :
    a ≠ b ∧ p.edges.toFinset.card = Fintype.card V - 1 ∧
    ∃ σ : Equiv.Perm V, σ b = a ∧ (∀ v : V, σ.SameCycle a v) ∧
      permEdges b σ = p.edges.toFinset := by
  let n := Fintype.card V
  have hnodup : p.support.Nodup := hp_path.support_nodup
  have hlen_sup : p.support.length = n := by
    have h1 : p.support.toFinset = Finset.univ := by
      ext w; simp [hp_ham w]
    have h2 := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ] at h2
    exact h2
  have hlen_p : p.length = n - 1 := by
    have := Walk.length_support p
    omega
  have hcard_edges : p.edges.toFinset.card = n - 1 := by
    rw [List.toFinset_card_of_nodup hp_path.edges_nodup, Walk.length_edges, hlen_p]
  have hne : p.support ≠ [] := Walk.support_ne_nil p
  have hget0 : p.support[0]'(by omega) = a := by
    rw [← List.head_eq_getElem_zero hne, Walk.head_support]
  have hget_last : p.support[n - 1]'(by omega) = b := by
    have := Walk.getLast_support p
    rw [List.getLast_eq_getElem] at this
    simpa [hlen_sup] using this
  have hab : a ≠ b := by
    intro heq
    have hidx := hnodup.getElem_inj_iff.mp (hget0.trans (heq.trans hget_last.symm))
    omega
  have hbij : Function.Bijective (fun i : Fin n => p.support[i.val]'(by omega)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => Fin.ext (hnodup.getElem_inj_iff.mp hij), by simp [n]⟩
  let e : Fin n ≃ V := Equiv.ofBijective _ hbij
  have he_def : ∀ i : Fin n, e i = p.support[i.val]'(by omega) := fun _ => rfl
  let : NeZero n := ⟨by omega⟩
  let σ : Equiv.Perm V := (e.symm.trans (Equiv.addRight (1 : Fin n))).trans e
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  have hσ_step : ∀ i : Fin n, σ (e i) = e (i + 1) := fun i => by
    simp [σ]
  have he0 : e ⟨0, by omega⟩ = a := hget0
  have helast : e ⟨n - 1, by omega⟩ = b := hget_last
  have hσb : σ b = a := by
    rw [← helast, hσ_step]
    have hwrap : (⟨n - 1, by omega⟩ : Fin n) + 1 = ⟨0, by omega⟩ := by
      ext
      simp only [Fin.val_add, h1val]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    rw [hwrap, he0]
  have hσ_pow : ∀ k : ℕ, (hk : k < n) → (σ ^ k) a = e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; simpa using he0.symm
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hσ_step]
      have hsucc : (⟨k, by omega⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
        ext
        simp only [Fin.val_add, h1val]
        exact Nat.mod_eq_of_lt hk
      rw [hsucc]
  have hcycle : ∀ v : V, σ.SameCycle a v := by
    intro v
    obtain ⟨i, rfl⟩ := e.surjective v
    exact ⟨(i.val : ℤ), by simpa [zpow_natCast] using hσ_pow i.val i.isLt⟩
  have hedges : permEdges b σ = p.edges.toFinset := by
    ext f
    simp only [permEdges, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      List.mem_toFinset]
    induction f using Sym2.ind with
    | _ u w =>
      rw [Walk.mk_mem_edges_iff_exists]
      constructor
      · rintro ⟨z, hzb, hs⟩
        obtain ⟨i, rfl⟩ := e.surjective z
        have hi_lt : i.val < n - 1 := by
          have : i ≠ ⟨n - 1, by omega⟩ := fun h => hzb (by rw [h, helast])
          have hval : i.val ≠ n - 1 := fun h => this (Fin.ext h)
          omega
        refine ⟨i.val, by omega, ?_⟩
        have hsucc : i + 1 = ⟨i.val + 1, by omega⟩ := by
          ext; simp only [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt (by omega)
        rw [hσ_step, hsucc, he_def, he_def] at hs
        rw [Walk.getVert_eq_support_getElem p (by omega),
          Walk.getVert_eq_support_getElem p (by omega)]
        exact hs
      · rintro ⟨i, hi, hs⟩
        have hi_lt : i < n - 1 := by omega
        refine ⟨e ⟨i, by omega⟩, ?_, ?_⟩
        · intro heq
          have := e.injective (heq.trans helast.symm)
          have hval := congrArg Fin.val this
          dsimp at hval; omega
        · have hsucc : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, by omega⟩ := by
            ext; simp only [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt (by omega)
          rw [hσ_step, hsucc, he_def, he_def]
          rw [Walk.getVert_eq_support_getElem p (by omega),
            Walk.getVert_eq_support_getElem p (by omega)] at hs
          exact hs
  exact ⟨hab, hcard_edges, σ, hσb, hcycle, hedges⟩

private lemma singleCycle_pow_bij {V : Type*} [Fintype V] [DecidableEq V]
    {a b : V} {σ : Equiv.Perm V} (hba : σ b = a) (hcyc : ∀ v : V, σ.SameCycle a v) :
    Function.Bijective (fun i : Fin (Fintype.card V) => (σ ^ i.val) a) ∧
    (0 < Fintype.card V → (σ ^ (Fintype.card V - 1)) a = b) := by
  let n := Fintype.card V
  have hord_ge : ∀ v : V, ∃ k : ℕ, k < n ∧ (σ ^ k) a = v := by
    intro v
    obtain ⟨m, rfl⟩ := hcyc v
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have hmod : (σ ^ m) a = (σ ^ (m % (orderOf σ : ℤ)).toNat) a := by
      have h1 : σ ^ m = σ ^ (m % (orderOf σ : ℤ)) := by
        have hdiv : (orderOf σ : ℤ) * (m / (orderOf σ : ℤ)) + m % (orderOf σ : ℤ) = m :=
          Int.mul_ediv_add_emod m (orderOf σ : ℤ)
        conv_lhs => rw [← hdiv, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, pow_orderOf_eq_one,
          _root_.one_zpow, one_mul]
      rw [h1]
      have hnn : 0 ≤ m % (orderOf σ : ℤ) := Int.emod_nonneg m (by omega)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    let k := (m % (orderOf σ : ℤ)).toNat
    have hk_ord : k < orderOf σ := by
      have hlt : m % (orderOf σ : ℤ) < (orderOf σ : ℤ) := Int.emod_lt_of_pos m (by omega)
      omega
    have hk_le_n : ∀ r : ℕ, ∃ j < n, (σ ^ j) a = (σ ^ r) a := by
      intro r
      let s := (Finset.range (r + 1)).image (fun j => (σ ^ j) a)
      by_cases hr : r < n
      · exact ⟨r, hr, rfl⟩
      · have hnotinj : ¬ Set.InjOn (fun j => (σ ^ j) a) (Finset.range (n + 1) : Set ℕ) := by
          intro hinj
          have hc := Finset.card_image_of_injOn hinj
          rw [Finset.card_range] at hc
          have hle : ((Finset.range (n + 1)).image (fun j => (σ ^ j) a)).card ≤ n :=
            Finset.card_le_univ _
          omega
        simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall] at hnotinj
        obtain ⟨i₁, hi₁, i₂, hi₂, heq, hne⟩ := hnotinj
        have hex_per : ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (σ ^ d) a = a := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨i₂ - i₁, by omega, by omega, ?_⟩
            have h1 : (σ ^ i₁) ((σ ^ (i₂ - i₁)) a) = (σ ^ i₁) a := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heq]
            exact (σ ^ i₁).injective h1
          · refine ⟨i₁ - i₂, by omega, by omega, ?_⟩
            have h1 : (σ ^ i₂) ((σ ^ (i₁ - i₂)) a) = (σ ^ i₂) a := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), heq.symm]
            exact (σ ^ i₂).injective h1
        obtain ⟨d, hd_pos, hd_le, hd_eq⟩ := hex_per
        refine ⟨r % d, lt_of_lt_of_le (Nat.mod_lt r hd_pos) hd_le, ?_⟩
        have hper : ∀ q : ℕ, (σ ^ (d * q + r % d)) a = (σ ^ (r % d)) a := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            have : d * (q + 1) + r % d = d + (d * q + r % d) := by ring
            rw [this, pow_add, Equiv.Perm.mul_apply]
            have hcomm : (σ ^ d) ((σ ^ (d * q + r % d)) a) =
                (σ ^ (d * q + r % d)) ((σ ^ d) a) := by
              rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
            rw [hcomm, hd_eq, ih]
        rw [← hper (r / d), Nat.div_add_mod]
    obtain ⟨j, hj, hjeq⟩ := hk_le_n k
    exact ⟨j, hj, hjeq.trans hmod.symm⟩
  have hsurj : Function.Surjective (fun i : Fin n => (σ ^ i.val) a) := by
    intro v
    obtain ⟨k, hk, hkv⟩ := hord_ge v
    exact ⟨⟨k, hk⟩, hkv⟩
  have hbij : Function.Bijective (fun i : Fin n => (σ ^ i.val) a) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by simp [n]⟩
  refine ⟨hbij, fun hn => ?_⟩
  obtain ⟨i, hi⟩ := hsurj b
  dsimp only at hi
  have hnext : (σ ^ (i.val + 1)) a = a := by
    rw [pow_succ', Equiv.Perm.mul_apply, hi, hba]
  have hlast : i.val = n - 1 := by
    by_contra hne
    have hlt : i.val + 1 < n := by omega
    have heq : (⟨i.val + 1, hlt⟩ : Fin n) = ⟨0, hn⟩ :=
      hbij.1 (by simpa using hnext)
    have := congrArg Fin.val heq
    simp at this
  change (σ ^ (n - 1)) a = b
  rw [← hlast, hi]

private lemma eq_of_singleCycle_eq_edges {V : Type*} [Fintype V] [DecidableEq V]
    {a b : V} (hn : 3 ≤ Fintype.card V) {σ₁ σ₂ : Equiv.Perm V}
    (h1 : σ₁ b = a) (h2 : σ₂ b = a)
    (hc1 : ∀ v : V, σ₁.SameCycle a v) (hc2 : ∀ v : V, σ₂.SameCycle a v)
    (he : permEdges b σ₁ = permEdges b σ₂) : σ₁ = σ₂ := by
  let n := Fintype.card V
  obtain ⟨hbij1, hlast1_raw⟩ := singleCycle_pow_bij h1 hc1
  obtain ⟨hbij2, hlast2_raw⟩ := singleCycle_pow_bij h2 hc2
  have hlast1 : (σ₁ ^ (n - 1)) a = b := hlast1_raw (by omega)
  have hlast2 : (σ₂ ^ (n - 1)) a = b := hlast2_raw (by omega)
  have hpow_eq : ∀ k : ℕ, (hk : k < n) → (σ₁ ^ k) a = (σ₂ ^ k) a := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rcases k with _ | k
      · simp
      · rcases k with _ | k
        · have hab : a ≠ b := by
            intro h
            have h0 : (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              hbij1.1 (by dsimp only; rw [pow_zero, Equiv.Perm.coe_one, id_eq, hlast1]; exact h)
            have := congrArg Fin.val h0
            dsimp at this; omega
          have hmem1 : s(a, σ₁ a) ∈ permEdges b σ₁ :=
            Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩, rfl⟩
          rw [he] at hmem1
          obtain ⟨u, hub, hu⟩ := Finset.mem_image.mp hmem1
          have hub' : u ≠ b := Finset.ne_of_mem_erase hub
          rw [Sym2.eq_iff] at hu
          rcases hu with ⟨rfl, hσ⟩ | ⟨hu1, hu2⟩
          · simpa using hσ.symm
          · exfalso
            have : u = b := σ₂.injective (hu2.trans h2.symm)
            exact hub' this
        · have hcur := ih (k + 1) (by omega) (by omega)
          have hprev := ih k (by omega) (by omega)
          set v := (σ₁ ^ (k + 1)) a
          set prev := (σ₁ ^ k) a
          have hv_ne_b : v ≠ b := by
            intro h
            have h0 : (⟨k + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              hbij1.1 (by dsimp only; rw [hlast1]; exact h)
            have := congrArg Fin.val h0
            dsimp at this; omega
          have hmem1 : s(v, σ₁ v) ∈ permEdges b σ₁ :=
            Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv_ne_b, Finset.mem_univ _⟩, rfl⟩
          rw [he] at hmem1
          obtain ⟨u, hub, hu⟩ := Finset.mem_image.mp hmem1
          rw [Sym2.eq_iff] at hu
          rcases hu with ⟨rfl, hσ⟩ | ⟨hu1, hu2⟩
          · calc
              (σ₁ ^ (k + 2)) a = σ₁ v := by
                simp only [pow_succ', Equiv.Perm.mul_apply, v]
              _ = σ₂ v := hσ.symm
              _ = σ₂ ((σ₂ ^ (k + 1)) a) := by rw [hcur]
              _ = (σ₂ ^ (k + 2)) a := by
                simp only [pow_succ', Equiv.Perm.mul_apply]
          · exfalso
            have hσ2_prev : σ₂ prev = v := by
              rw [hprev, hcur, pow_succ', Equiv.Perm.mul_apply]
            have hu_eq : u = prev := σ₂.injective (hu2.trans hσ2_prev.symm)
            have hstep : (σ₁ ^ (k + 2)) a = (σ₁ ^ k) a := by
              rw [pow_succ', Equiv.Perm.mul_apply]
              exact hu1.symm.trans hu_eq
            have hidx : (⟨k + 2, hk⟩ : Fin n) = ⟨k, by omega⟩ := hbij1.1 hstep
            have := congrArg Fin.val hidx
            dsimp at this; omega
  ext v
  obtain ⟨i, rfl⟩ := hbij1.2 v
  dsimp only
  by_cases hlast : i.val = n - 1
  · have hv1 : (σ₁ ^ i.val) a = b := by rw [hlast]; exact hlast1
    have hv2 : (σ₂ ^ i.val) a = b := by rw [hlast]; exact hlast2
    rw [hv1, h1, h2]
  · have h1' : σ₁ ((σ₁ ^ i.val) a) = (σ₁ ^ (i.val + 1)) a := (pow_succ' σ₁ i.val ▸ rfl)
    have h2' : σ₂ ((σ₂ ^ i.val) a) = (σ₂ ^ (i.val + 1)) a := (pow_succ' σ₂ i.val ▸ rfl)
    rw [h1', hpow_eq (i.val + 1) (by omega), ← h2', ← hpow_eq i.val i.isLt]

private lemma walk_of_singleCycle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {a b : V} (hn : 3 ≤ Fintype.card V)
    {σ : Equiv.Perm V} (hba : σ b = a) (hcyc : ∀ v : V, σ.SameCycle a v)
    (hadjE : ∀ u : V, u ≠ b → G.Adj u (σ u)) :
    ∃ p' : G.Walk a b, p'.IsPath ∧ (∀ w : V, w ∈ p'.support) ∧
      p'.edges.toFinset = permEdges b σ := by
  let n := Fintype.card V
  obtain ⟨hbij, hlast_raw⟩ := singleCycle_pow_bij hba hcyc
  have hlast : (σ ^ (n - 1)) a = b := hlast_raw (by omega)
  let l : List V := List.ofFn (fun i : Fin n => (σ ^ i.val) a)
  have hl_len : l.length = n := by simp [l]
  have hl_ne : l ≠ [] := by intro h; rw [h] at hl_len; simp at hl_len; omega
  have hl_nodup : l.Nodup := by rw [List.nodup_ofFn]; exact hbij.1
  have hl_head : l.head hl_ne = a := by
    rw [List.head_eq_getElem_zero]; simp [l]
  have hl_last : l.getLast hl_ne = b := by
    rw [List.getLast_eq_getElem]; simp only [l, hl_len, List.getElem_ofFn]; exact hlast
  have hl_adj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1] := by
    intro i hi
    rw [hl_len] at hi
    simp only [l, List.getElem_ofFn, pow_succ', Equiv.Perm.mul_apply]
    refine hadjE ((σ ^ i) a) ?_
    intro hb
    have heq : (⟨i, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      hbij.1 (by dsimp only; rw [hlast]; exact hb)
    have := congrArg Fin.val heq
    dsimp at this; omega
  obtain ⟨q, hq_sup, hq_edges⟩ := walkOfChain_exists G l hl_ne hl_adj
  let p' : G.Walk a b := q.copy hl_head hl_last
  refine ⟨p', Walk.IsPath.mk' (by rw [Walk.support_copy, hq_sup]; exact hl_nodup), ?_, ?_⟩
  · intro w
    rw [Walk.support_copy, hq_sup]
    obtain ⟨i, hi⟩ := hbij.2 w
    exact List.mem_ofFn.mpr ⟨i, hi⟩
  · ext e
    rw [List.mem_toFinset, Walk.edges_copy, hq_edges]
    simp only [permEdges, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hl_len] at hi
      simp only [l, List.getElem_ofFn, pow_succ', Equiv.Perm.mul_apply]
      refine ⟨(σ ^ i) a, ?_, rfl⟩
      intro hb
      have heq : (⟨i, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        hbij.1 (by dsimp only; rw [hlast]; exact hb)
      have := congrArg Fin.val heq
      dsimp at this; omega
    · rintro ⟨u, hub, rfl⟩
      obtain ⟨i, rfl⟩ := hbij.2 u
      dsimp only at hub ⊢
      have hi_lt : i.val + 1 < l.length := by
        rw [hl_len]
        have hne : i.val ≠ n - 1 := fun h => hub (by rw [h]; exact hlast)
        omega
      refine ⟨i.val, hi_lt, ?_⟩
      simp only [l, List.getElem_ofFn, pow_succ', Equiv.Perm.mul_apply]

end OMA.SheehanR2H1

theorem OMA.solution : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2.H1 := by
  intro V _ _ G _ a b x y p q hn hp_path hp_ham hq_path hq_ham hdisj
  classical
  obtain ⟨hab, hp_card, σ₀, hσ₀_b, hσ₀_cyc, hσ₀_edges⟩ :=
    OMA.SheehanR2H1.perm_of_hamPath p hp_path hp_ham hn
  obtain ⟨hxy, hq_card, ρ₀, hρ₀_y, hρ₀_cyc, hρ₀_edges⟩ :=
    OMA.SheehanR2H1.perm_of_hamPath q hq_path hq_ham hn
  let E : Finset (Sym2 V) := p.edges.toFinset ∪ q.edges.toFinset
  have hE_card : E.card = 2 * Fintype.card V - 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hp_card, hq_card]
    omega
  have hE_adj : ∀ u w : V, s(u, w) ∈ E → G.Adj u w := by
    intro u w hmem
    rcases Finset.mem_union.mp hmem with hp_m | hq_m
    · exact p.adj_of_mem_edges (List.mem_toFinset.mp hp_m)
    · exact q.adj_of_mem_edges (List.mem_toFinset.mp hq_m)
  have hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      rw [Sym2.mk_isDiag_iff]
      rintro rfl
      exact G.loopless.irrefl u (hE_adj u u he)
  let HamPairs := Finset.univ.filter (fun sr : Equiv.Perm V × Equiv.Perm V =>
    sr.1 b = a ∧ sr.2 y = x ∧
    OMA.SheehanR2H1.permEdges b sr.1 ∪ OMA.SheehanR2H1.permEdges y sr.2 = E ∧
    (∀ v : V, sr.1.SameCycle a v) ∧ (∀ v : V, sr.2.SameCycle x v))
  have h0_mem : (σ₀, ρ₀) ∈ HamPairs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀_b, hρ₀_y, ?_, hσ₀_cyc, hρ₀_cyc⟩
    rw [hσ₀_edges, hρ₀_edges]
  have heven : (HamPairs.card : ZMod 2) = 0 :=
    OMA.SheehanR2H1.even_hamPairs hE_nodiag hE_card hn hab hxy
  have hne1 : HamPairs.card ≠ 1 := by
    intro h1
    rw [h1, Nat.cast_one] at heven
    exact one_ne_zero heven
  have hpos : 0 < HamPairs.card := Finset.card_pos.mpr ⟨(σ₀, ρ₀), h0_mem⟩
  have hge2 : 1 < HamPairs.card := by omega
  obtain ⟨sr₁, hsr₁_mem, hsr₁_ne⟩ := Finset.exists_mem_ne hge2 (σ₀, ρ₀)
  rcases sr₁ with ⟨σ₁, ρ₁⟩
  have h1_prop := (Finset.mem_filter.mp hsr₁_mem).2
  have hσ₁_b : σ₁ b = a := h1_prop.1
  have hρ₁_y : ρ₁ y = x := h1_prop.2.1
  have h1_union : OMA.SheehanR2H1.permEdges b σ₁ ∪ OMA.SheehanR2H1.permEdges y ρ₁ = E :=
    h1_prop.2.2.1
  have hσ₁_cyc : ∀ v : V, σ₁.SameCycle a v := h1_prop.2.2.2.1
  have hρ₁_cyc : ∀ v : V, ρ₁.SameCycle x v := h1_prop.2.2.2.2
  have hσ₁_adj : ∀ u : V, u ≠ b → G.Adj u (σ₁ u) := by
    intro u hub
    apply hE_adj u (σ₁ u)
    rw [← h1_union]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hub, Finset.mem_univ _⟩, rfl⟩)
  obtain ⟨p', hp'_path, hp'_ham, hp'_edges⟩ :=
    OMA.SheehanR2H1.walk_of_singleCycle G hn hσ₁_b hσ₁_cyc hσ₁_adj
  refine ⟨p', hp'_path, hp'_ham, ?_⟩
  intro heq_edges
  apply hsr₁_ne
  have hσ_eq_edges : OMA.SheehanR2H1.permEdges b σ₁ = OMA.SheehanR2H1.permEdges b σ₀ := by
    rw [← hp'_edges, heq_edges, hσ₀_edges]
  have hσ_eq : σ₁ = σ₀ :=
    OMA.SheehanR2H1.eq_of_singleCycle_eq_edges hn hσ₁_b hσ₀_b hσ₁_cyc hσ₀_cyc hσ_eq_edges
  have hdisj1 : Disjoint (OMA.SheehanR2H1.permEdges b σ₁) (OMA.SheehanR2H1.permEdges y ρ₁) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    have hle1 : (OMA.SheehanR2H1.permEdges b σ₁).card ≤ Fintype.card V - 1 := by
      calc _ ≤ (Finset.univ.erase b).card := Finset.card_image_le
        _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hle2 : (OMA.SheehanR2H1.permEdges y ρ₁).card ≤ Fintype.card V - 1 := by
      calc _ ≤ (Finset.univ.erase y).card := Finset.card_image_le
        _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hci := Finset.card_union_add_card_inter
      (OMA.SheehanR2H1.permEdges b σ₁) (OMA.SheehanR2H1.permEdges y ρ₁)
    rw [h1_union, hE_card] at hci
    exact Finset.card_eq_zero.mp (by omega)
  have hρ_eq_edges : OMA.SheehanR2H1.permEdges y ρ₁ = OMA.SheehanR2H1.permEdges y ρ₀ := by
    calc
      OMA.SheehanR2H1.permEdges y ρ₁
        = E \ OMA.SheehanR2H1.permEdges b σ₁ := by
          rw [← h1_union, Finset.union_sdiff_cancel_left hdisj1]
      _ = E \ p.edges.toFinset := by rw [hσ_eq_edges, hσ₀_edges]
      _ = q.edges.toFinset := Finset.union_sdiff_cancel_left hdisj
      _ = OMA.SheehanR2H1.permEdges y ρ₀ := hρ₀_edges.symm
  have hρ_eq : ρ₁ = ρ₀ :=
    OMA.SheehanR2H1.eq_of_singleCycle_eq_edges hn hρ₁_y hρ₀_y hρ₁_cyc hρ₀_cyc hρ_eq_edges
  exact Prod.ext hσ_eq hρ_eq
