import OMAStatements.S_mo_99407
import Mathlib


namespace Port99407
open Polynomial IntermediateField

section general
variable {F A : Type*} [Field F] [Field A] [Algebra F A] (p : ℕ) [hp : Fact p.Prime]
  [CharP F p] [CharP A p]

lemma nat_of_pow (e : A) (he : e ^ p = e) : ∃ k : ℕ, e = (k : A) := by
  have h1 : e ∈ (⊥ : Subfield A) := (Subfield.mem_bot_iff_pow_eq_self A p).2 he
  rw [← ZMod.fieldRange_castHom_eq_bot p] at h1
  obtain ⟨z, rfl⟩ := h1
  exact ⟨z.val, by simp⟩

lemma range_of_pow (e : A) (he : e ^ p = e) :
    ∃ c0 : F, algebraMap F A c0 = e ∧ c0 ^ p = c0 := by
  obtain ⟨k, rfl⟩ := nat_of_pow p e he
  refine ⟨(k : F), by simp, ?_⟩
  apply (algebraMap F A).injective
  simpa using he

lemma chi_pow (α : A) (a : F) (hα : α ^ p - α = algebraMap F A a) (σ : A ≃ₐ[F] A) :
    (σ α - α) ^ p = σ α - α := by
  rw [sub_pow_char]
  have h : σ (α ^ p - α) = α ^ p - α := by rw [hα, σ.commutes]
  rw [map_sub, map_pow] at h
  linear_combination h

lemma pow_apply (α : A) (σ : A ≃ₐ[F] A) (c : F) (hc : σ α = α + algebraMap F A c) (k : ℕ) :
    (σ ^ k) α = α + (k : A) * algebraMap F A c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hc, map_add, ih, AlgEquiv.commutes]
    push_cast
    ring

lemma exists_root [IsSepClosed A] (a : F) : ∃ α : A, α ^ p - α = algebraMap F A a := by
  let q : A[X] := X ^ p - (X + C (algebraMap F A a))
  have hdeg : q.degree ≠ 0 := by
    have h1 : (X + C (algebraMap F A a) : A[X]).degree < (X ^ p : A[X]).degree := by
      rw [degree_X_add_C, degree_X_pow]
      exact_mod_cast hp.out.one_lt
    rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
    exact_mod_cast hp.out.ne_zero
  have hsep : q.Separable := by
    have hd : derivative q = -1 := by
      simp only [q, derivative_sub, derivative_X_pow, derivative_add, derivative_X, derivative_C,
        CharP.cast_eq_zero A p]
      simp
    rw [separable_def, hd]
    exact isCoprime_one_right.neg_right
  obtain ⟨α, hα⟩ := IsSepClosed.exists_root q hdeg hsep
  refine ⟨α, ?_⟩
  simp only [q, IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hα
  linear_combination hα

lemma fix_iff (α : A) (σ : A ≃ₐ[F] A) : σ ∈ (F⟮α⟯).fixingSubgroup ↔ σ α = α := by
  constructor
  · intro h
    exact (IntermediateField.mem_fixingSubgroup_iff _ σ).1 h α (mem_adjoin_simple_self F α)
  · intro h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hle : F⟮α⟯ ≤ IntermediateField.fixedField (MulAction.stabilizer (A ≃ₐ[F] A) α) := by
      rw [adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
      intro f hf
      exact hf
    exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) σ h

variable [IsGalois F A]

lemma fixed_mem (γ : A) (h : ∀ σ : A ≃ₐ[F] A, σ γ = γ) : ∃ y : F, algebraMap F A y = γ :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed γ).2 h

lemma galois_adjoin (α : A) (a : F) (hα : α ^ p - α = algebraMap F A a) : IsGalois F F⟮α⟯ := by
  rw [← InfiniteGalois.normal_iff_isGalois]
  constructor
  intro σ hσ τ
  rw [fix_iff] at hσ ⊢
  obtain ⟨c, hc, -⟩ := range_of_pow (F := F) p _ (chi_pow p α a hα τ⁻¹)
  have h1 : τ⁻¹ α = α + algebraMap F A c := by rw [hc]; ring
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1, map_add, hσ, σ.commutes, ← h1,
    ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

lemma exists_move (α : A) (a : F) (hα : α ^ p - α = algebraMap F A a)
    (hna : ∀ y : F, y ^ p - y ≠ a) : ∃ σ : A ≃ₐ[F] A, σ α ≠ α := by
  by_contra h
  push Not at h
  obtain ⟨y, hy⟩ := fixed_mem α h
  apply hna y
  apply (algebraMap F A).injective
  rw [map_sub, map_pow, hy, hα]

lemma finrank_adjoin (α : A) (a : F) (hα : α ^ p - α = algebraMap F A a)
    (hna : ∀ y : F, y ^ p - y ≠ a) : Module.finrank F F⟮α⟯ = p := by
  classical
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  rw [IntermediateField.adjoin.finrank hint]
  apply le_antisymm
  · let q0 : F[X] := X ^ p - (X + C a)
    have hnd : q0.natDegree = p := by
      have h1 : (X + C a : F[X]).natDegree < (X ^ p : F[X]).natDegree := by
        rw [natDegree_X_add_C, natDegree_X_pow]
        exact hp.out.one_lt
      rw [natDegree_sub_eq_left_of_natDegree_lt h1, natDegree_X_pow]
    have hq0 : q0 ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hnd]; exact hp.out.pos)
    have hd : minpoly F α ∣ q0 := minpoly.dvd F α (by
      simp only [q0, map_sub, map_pow, aeval_X, map_add, aeval_C]
      linear_combination hα)
    have := natDegree_le_of_dvd hd hq0
    rwa [hnd] at this
  · obtain ⟨σ, hσ⟩ := exists_move p α a hα hna
    obtain ⟨c, hc, -⟩ := range_of_pow (F := F) p _ (chi_pow p α a hα σ)
    have hc0 : algebraMap F A c ≠ 0 := by rw [hc]; exact sub_ne_zero.2 hσ
    have h1 : σ α = α + algebraMap F A c := by rw [hc]; ring
    have hm : (minpoly F α).map (algebraMap F A) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap F A).injective).2 (minpoly.ne_zero hint)
    have hroot : ∀ k : ℕ, α + (k:A) * algebraMap F A c ∈
        ((minpoly F α).map (algebraMap F A)).roots := by
      intro k
      rw [mem_roots hm, IsRoot, eval_map_algebraMap, ← pow_apply α σ c h1 k,
        ← minpoly.algEquiv_eq (σ ^ k) α]
      exact minpoly.aeval F _
    have hinj : Set.InjOn (fun k : ℕ => α + (k:A) * algebraMap F A c) (Finset.range p) := by
      intro k hk l hl hkl
      have h2 : (k:A) = l := mul_right_cancel₀ hc0 (add_left_cancel hkl)
      exact CharP.natCast_injOn_Iio A p (Finset.mem_range.1 hk) (Finset.mem_range.1 hl) h2
    calc p = ((Finset.range p).image (fun k : ℕ => α + (k:A) * algebraMap F A c)).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ ((minpoly F α).map (algebraMap F A)).roots.toFinset.card :=
          Finset.card_le_card (fun x hx => by
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
            exact Multiset.mem_toFinset.2 (hroot k))
      _ ≤ Multiset.card ((minpoly F α).map (algebraMap F A)).roots := Multiset.toFinset_card_le _
      _ ≤ ((minpoly F α).map (algebraMap F A)).natDegree := card_roots' _
      _ = (minpoly F α).natDegree := natDegree_map _

lemma adjoin_ne (α β : A) (a b : F) (hα : α ^ p - α = algebraMap F A a)
    (hβ : β ^ p - β = algebraMap F A b) (hna : ∀ y : F, y ^ p - y ≠ a)
    (hab : ∀ c y : F, c ^ p = c → y ^ p - y ≠ b - c * a) : F⟮α⟯ ≠ F⟮β⟯ := by
  intro hE
  have hfix : ∀ σ : A ≃ₐ[F] A, σ α = α ↔ σ β = β := fun σ => by
    rw [← fix_iff, ← fix_iff, hE]
  obtain ⟨σ, hσ⟩ := exists_move p α a hα hna
  obtain ⟨ci, hci, hcip⟩ := range_of_pow (F := F) p _ (chi_pow p α a hα σ)
  obtain ⟨cj, hcj, hcjp⟩ := range_of_pow (F := F) p _ (chi_pow p β b hβ σ)
  have hci' : algebraMap F A ci ≠ 0 := by rw [hci]; exact sub_ne_zero.2 hσ
  have hci0 : ci ≠ 0 := by rintro rfl; exact hci' (map_zero _)
  have h1 : σ α = α + algebraMap F A ci := by rw [hci]; ring
  have h2 : σ β = β + algebraMap F A cj := by rw [hcj]; ring
  have hcp : (cj / ci) ^ p = cj / ci := by rw [div_pow, hcjp, hcip]
  have hγ : ∀ τ : A ≃ₐ[F] A, τ (β - algebraMap F A (cj / ci) * α) =
      β - algebraMap F A (cj / ci) * α := by
    intro τ
    obtain ⟨k, hk⟩ := nat_of_pow p ((τ α - α) / algebraMap F A ci) (by
      rw [div_pow, chi_pow p α a hα τ, ← map_pow, hcip])
    have h3 : τ α = α + (k:A) * algebraMap F A ci := by
      rw [← hk]; field_simp; ring
    have h4 : ((σ ^ k)⁻¹ * τ) α = α := by
      rw [AlgEquiv.mul_apply, h3, ← pow_apply α σ ci h1 k, ← AlgEquiv.mul_apply,
        inv_mul_cancel, AlgEquiv.one_apply]
    have h5 := (hfix _).1 h4
    have h7 : τ β = (σ ^ k) β := by
      have := congrArg (σ ^ k) h5
      rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
    rw [map_sub, map_mul, τ.commutes, h7, pow_apply β σ cj h2 k, h3]
    have h8 : algebraMap F A (cj / ci) * algebraMap F A ci = algebraMap F A cj := by
      rw [← map_mul, div_mul_cancel₀ _ hci0]
    linear_combination (-(k:A)) * h8
  obtain ⟨y, hy⟩ := fixed_mem _ hγ
  apply hab (cj / ci) y hcp
  apply (algebraMap F A).injective
  rw [map_sub, map_pow, hy, map_sub, map_mul, ← hα, ← hβ, sub_pow_char, mul_pow, ← map_pow, hcp]
  ring


lemma not_fg [IsSepClosed A] (a : ℕ → F) (ha : ∀ i j, i ≠ j → ∀ y : F, y ^ p - y ≠ a i - a j) :
    ¬ ∃ S : Finset (A ≃ₐ[F] A),
      Dense (Subgroup.closure (S : Set (A ≃ₐ[F] A)) : Set (A ≃ₐ[F] A)) := by
  classical
  rintro ⟨S, hS⟩
  choose α hα using fun i => exists_root (A := A) p (a i)
  have hfin : Finite {c : A // c ^ p = c} := by
    have hq : (X ^ p - X : A[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero A hp.out.one_lt
    apply Set.Finite.to_subtype
    apply Set.Finite.subset (X ^ p - X : A[X]).roots.toFinset.finite_toSet
    intro c hc
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot, eval_sub, eval_pow,
      eval_X]
    exact sub_eq_zero.2 hc
  let f : ℕ → (S → {c : A // c ^ p = c}) := fun i s =>
    ⟨s.1 (α i) - α i, chi_pow p (α i) (a i) (hα i) s.1⟩
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hs : ∀ s ∈ S, s (α i - α j) = α i - α j := by
    intro s hs
    have := congrArg Subtype.val (congrFun hf ⟨s, hs⟩)
    simp only [f] at this
    rw [map_sub]; linear_combination this
  let H : Subgroup (A ≃ₐ[F] A) := MulAction.stabilizer (A ≃ₐ[F] A) (α i - α j)
  have hle : (F⟮α i - α j⟯).fixingSubgroup ≤ H := fun σ hσ => (fix_iff _ σ).1 hσ
  have hfd : FiniteDimensional F F⟮α i - α j⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hopen : IsOpen (H : Set (A ≃ₐ[F] A)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _)
  have hclosed : IsClosed (H : Set (A ≃ₐ[F] A)) := Subgroup.isClosed_of_isOpen H hopen
  have hD : (Subgroup.closure (S : Set (A ≃ₐ[F] A)) : Set (A ≃ₐ[F] A)) ⊆ H := by
    have : Subgroup.closure (S : Set (A ≃ₐ[F] A)) ≤ H :=
      (Subgroup.closure_le H).2 fun s hs' => MulAction.mem_stabilizer_iff.2 (hs s hs')
    exact this
  have hall : ∀ σ : A ≃ₐ[F] A, σ (α i - α j) = α i - α j := by
    intro σ
    have : σ ∈ closure (Subgroup.closure (S : Set (A ≃ₐ[F] A)) : Set (A ≃ₐ[F] A)) := hS σ
    exact (hclosed.closure_subset_iff.2 hD) this
  obtain ⟨y, hy⟩ := fixed_mem _ hall
  apply ha i j hij y
  apply (algebraMap F A).injective
  rw [map_sub, map_pow, hy, map_sub, ← hα i, ← hα j, sub_pow_char]
  ring

lemma infinite_E [IsSepClosed A] (a : ℕ → F)
    (ha : ∀ i j, i ≠ j → ∀ c y : F, c ^ p = c → y ^ p - y ≠ a i - c * a j) :
    Infinite {E : IntermediateField F A // IsGalois F E ∧ Module.finrank F E = p} := by
  choose α hα using fun i => exists_root (A := A) p (a i)
  have ha0 : ∀ i, ∀ y : F, y ^ p - y ≠ a i := by
    intro i y h
    refine ha i (i + 1) (by omega) 0 y (zero_pow hp.out.ne_zero) ?_
    rw [h]; ring
  refine Infinite.of_injective (fun i : ℕ => (⟨F⟮α i⟯, galois_adjoin p (α i) (a i) (hα i),
    finrank_adjoin p (α i) (a i) (hα i) (ha0 i)⟩ :
      {E : IntermediateField F A // IsGalois F E ∧ Module.finrank F E = p})) ?_
  intro i j hij
  by_contra hne
  exact adjoin_ne p (α j) (α i) (a j) (a i) (hα j) (hα i) (ha0 j) (ha i j hne)
    (congrArg Subtype.val hij).symm

end general

section laurent
variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime]
open HahnSeries

lemma orderTop_pow' (y : LaurentSeries K) (n : ℤ) (hy : y.orderTop = (n : WithTop ℤ)) (k : ℕ) :
    (y ^ k).orderTop = ((k * n : ℤ) : WithTop ℤ) := by
  induction k with
  | zero => simp [orderTop_one]
  | succ k ih =>
    rw [pow_succ, orderTop_mul, ih, hy, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

lemma no_wp (y : LaurentSeries K) (M : ℤ) (hM : 0 < M) (hpM : ¬ (p:ℤ) ∣ M)
    (h : (y ^ p - y).orderTop = ((-M : ℤ) : WithTop ℤ)) : False := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero, sub_zero, orderTop_zero] at h
    exact WithTop.top_ne_coe h
  have hn : y.orderTop = (y.order : WithTop ℤ) := (order_eq_orderTop_of_ne_zero hy).symm
  have hpn := orderTop_pow' y y.order hn p
  have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  by_cases h0 : 0 ≤ y.order
  · have h1 := min_orderTop_le_orderTop_sub (x := y ^ p) (y := y)
    rw [h, hpn, hn, ← WithTop.coe_min, WithTop.coe_le_coe] at h1
    have h2 : 0 ≤ (p:ℤ) * y.order := by positivity
    have h3 := le_min h2 h0
    omega
  · push Not at h0
    have hlt : (y ^ p).orderTop < y.orderTop := by
      rw [hpn, hn, WithTop.coe_lt_coe]; nlinarith
    rw [orderTop_sub hlt, hpn, WithTop.coe_eq_coe] at h
    exact hpM ⟨-y.order, by linarith⟩

noncomputable def aL (i : ℕ) : LaurentSeries K := single (-((i * p + 1 : ℕ) : ℤ)) (1:K)

lemma aL_orderTop (i : ℕ) :
    (aL (K := K) p i).orderTop = ((-((i * p + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) :=
  orderTop_single one_ne_zero

lemma not_dvd (i : ℕ) : ¬ (p:ℤ) ∣ ((i * p + 1 : ℕ) : ℤ) := by
  intro hd
  have h2 : (p:ℤ) ∣ 1 := by
    have h3 : (p:ℤ) ∣ (i:ℤ) * p := dvd_mul_left _ _
    push_cast at hd
    exact (Int.dvd_add_right h3).1 hd
  have h4 := Int.eq_one_of_dvd_one (by positivity) h2
  have h5 := hp.out.one_lt
  omega

lemma laurent_family (i j : ℕ) (hij : i ≠ j) (c y : LaurentSeries K) (hc : c ^ p = c) :
    y ^ p - y ≠ aL p i - c * aL p j := by
  intro h
  have hmi : (0:ℤ) < ((i * p + 1 : ℕ) : ℤ) := by positivity
  have hmj : (0:ℤ) < ((j * p + 1 : ℕ) : ℤ) := by positivity
  by_cases hc0 : c = 0
  · rw [hc0, zero_mul, sub_zero] at h
    exact no_wp p y _ hmi (not_dvd p i) (by rw [h, aL_orderTop])
  · have hcn : c.orderTop = (c.order : WithTop ℤ) := (order_eq_orderTop_of_ne_zero hc0).symm
    have hcp := orderTop_pow' c c.order hcn p
    rw [hc, hcn, WithTop.coe_eq_coe] at hcp
    have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp.out.two_le
    have hc00 : c.order = 0 := by
      have h6 : ((p:ℤ) - 1) * c.order = 0 := by linarith
      rcases mul_eq_zero.1 h6 with h7 | h7
      · omega
      · exact h7
    have hca : (c * aL p j).orderTop = ((-((j * p + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
      rw [orderTop_mul, hcn, aL_orderTop, hc00, ← WithTop.coe_add, zero_add]
    have hne : ((i * p + 1 : ℕ) : ℤ) ≠ ((j * p + 1 : ℕ) : ℤ) := by
      intro he
      have h8 : i * p + 1 = j * p + 1 := by exact_mod_cast he
      have h9 : i * p = j * p := by omega
      exact hij (Nat.eq_of_mul_eq_mul_right hp.out.pos h9)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hl : (c * aL p j).orderTop < (aL (K := K) p i).orderTop := by
        rw [hca, aL_orderTop, WithTop.coe_lt_coe]; omega
      have h2 : (aL p i - c * aL p j).orderTop = (c * aL p j).orderTop := by
        rw [← neg_sub, orderTop_neg, orderTop_sub hl]
      exact no_wp p y _ hmj (not_dvd p j) (by rw [h, h2, hca])
    · have hl : (aL (K := K) p i).orderTop < (c * aL p j).orderTop := by
        rw [hca, aL_orderTop, WithTop.coe_lt_coe]; omega
      exact no_wp p y _ hmi (not_dvd p i) (by rw [h, orderTop_sub hl, aL_orderTop])

end laurent

end Port99407

open Port99407

theorem OMA.solution : type_of% @OMA.S_mo_99407.main := by
  intro K _ p _ _ F A
  have hch1 : CharP (LaurentSeries K) p :=
    charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := K)) p
  have hch2 : CharP (SeparableClosure (LaurentSeries K)) p :=
    charP_of_injective_algebraMap (algebraMap (LaurentSeries K) _).injective p
  have key := laurent_family (K := K) p
  exact ⟨infinite_E p _ key, not_fg p _ (fun i j hij y h =>
    key i j hij 1 y (one_pow p) (by rw [h]; ring))⟩
