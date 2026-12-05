import OMAStatements.S_mo_227394

open OMA.S_mo_227394

namespace MO227394

abbrev G := DihedralGroup 0

noncomputable abbrev H := lp (fun _ : G => ℂ) 2

noncomputable def δ (x : G) : H := lp.single 2 x (1 : ℂ)

lemma inner_δ (x y : G) : inner ℂ (δ x) (δ y) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    simp [δ]
  · simp [δ, lp.inner_single_left, lp.single_apply, h]

private lemma two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

noncomputable def permIso (e : G ≃ G) : H →ₗᵢ[ℂ] H where
  toFun f := ⟨fun x => f (e x),
    (memℓp_gen_iff two_toReal_pos).mpr
      (e.summable_iff.mpr ((memℓp_gen_iff two_toReal_pos).mp f.2))⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
    congr 1
    exact e.tsum_eq (fun x => ‖(f : G → ℂ) x‖ ^ (2 : ENNReal).toReal)

noncomputable def permOp (e : G ≃ G) : H →L[ℂ] H :=
  (permIso e).toContinuousLinearMap

lemma permOp_apply (e : G ≃ G) (f : H) (x : G) : (permOp e f : G → ℂ) x = f (e x) := rfl

lemma permOp_inner (e : G ≃ G) (f g : H) : inner ℂ (permOp e f) (permOp e g) = inner ℂ f g :=
  (permIso e).inner_map_map f g

lemma permOp_star (e : G ≃ G) : star (permOp e) = permOp e.symm := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left, ← permOp_inner e.symm f (permOp e g)]
  have h : permOp e.symm (permOp e g) = g := by
    ext x
    simp [permOp_apply]
  rw [h]

lemma permOp_δ (e : G ≃ G) (x : G) : permOp e (δ x) = δ (e.symm x) := by
  ext y
  simp only [permOp_apply, δ, lp.single_apply, Pi.single_apply, ← Equiv.eq_symm_apply]

noncomputable def leftOp (g : G) : H →L[ℂ] H := permOp (Equiv.mulLeft g⁻¹)

noncomputable def rightOp (h : G) : H →L[ℂ] H := permOp (Equiv.mulRight h)

lemma leftOp_one : leftOp 1 = 1 := by
  ext f x
  simp [leftOp, permOp_apply]

lemma leftOp_mul (g₁ g₂ : G) : leftOp (g₁ * g₂) = leftOp g₁ * leftOp g₂ := by
  ext f x
  simp [leftOp, permOp_apply]

lemma leftOp_star (g : G) : star (leftOp g) = leftOp g⁻¹ := by
  rw [leftOp, permOp_star]
  ext f x
  simp [leftOp, permOp_apply]

lemma leftOp_δ (g x : G) : leftOp g (δ x) = δ (g * x) := by
  rw [leftOp, permOp_δ]
  simp

lemma rightOp_δ_one (h : G) : rightOp h⁻¹ (δ 1) = δ h := by
  rw [rightOp, permOp_δ]
  simp

lemma leftOp_comm_rightOp (g h : G) : leftOp g * rightOp h = rightOp h * leftOp g := by
  ext f x
  simp [leftOp, rightOp, permOp_apply, mul_assoc]

lemma rightOp_star (h : G) : star (rightOp h) = rightOp h⁻¹ := by
  rw [rightOp, permOp_star]
  ext f x
  simp [rightOp, permOp_apply]

noncomputable def A : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ (Set.range leftOp)).topologicalClosure

lemma A_isClosed : IsClosed (A : Set (H →L[ℂ] H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

noncomputable def leftA (g : G) : A :=
  ⟨leftOp g, StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)⟩

lemma leftA_one : leftA 1 = 1 := Subtype.ext leftOp_one

lemma leftA_mul (g₁ g₂ : G) : leftA (g₁ * g₂) = leftA g₁ * leftA g₂ := Subtype.ext (leftOp_mul g₁ g₂)

lemma leftA_star (g : G) : star (leftA g) = leftA g⁻¹ := Subtype.ext (leftOp_star g)

noncomputable def rightComm : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | ∀ h : G, T * rightOp h = rightOp h * T}
  mul_mem' {T₁ T₂} h₁ h₂ h := by
    rw [mul_assoc, h₂ h, ← mul_assoc, h₁ h, mul_assoc]
  one_mem' h := by simp
  add_mem' {T₁ T₂} h₁ h₂ h := by
    rw [add_mul, mul_add, h₁ h, h₂ h]
  zero_mem' h := by simp
  algebraMap_mem' c h := by
    ext f x
    simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {T} hT h := by
    have h1 := congrArg star (hT h⁻¹)
    simp only [star_mul, rightOp_star, inv_inv] at h1
    exact h1.symm

lemma A_comm_rightOp (a : A) (h : G) : a.1 * rightOp h = rightOp h * a.1 := by
  have hcar : (rightComm : Set (H →L[ℂ] H)) =
      ⋂ k : G, {T : H →L[ℂ] H | T * rightOp k = rightOp k * T} := by
    ext T
    simp [rightComm]
  have hcl : IsClosed (rightComm : Set (H →L[ℂ] H)) := by
    rw [hcar]
    exact isClosed_iInter fun k => isClosed_eq (continuous_mul_const _) (continuous_const_mul _)
  have hle : A ≤ rightComm :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le (by rintro _ ⟨g, rfl⟩; exact leftOp_comm_rightOp g))
      hcl
  exact hle a.2 h

lemma diag_eq_one (a : A) (g : G) : inner ℂ (δ g) (a.1 (δ g)) = inner ℂ (δ 1) (a.1 (δ 1)) := by
  rw [← rightOp_δ_one g]
  have hcomm : a.1 (rightOp g⁻¹ (δ 1)) = rightOp g⁻¹ (a.1 (δ 1)) :=
    congrArg (fun T : H →L[ℂ] H => T (δ 1)) (A_comm_rightOp a g⁻¹)
  rw [hcomm, rightOp, permOp_inner]

noncomputable def vecState (ξ : H) : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => inner ℂ ξ (a.1 ξ)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
    (‖ξ‖ * ‖ξ‖)
    (fun a => by
      have hn : ‖a.1‖ = ‖a‖ := rfl
      calc ‖inner ℂ ξ (a.1 ξ)‖ ≤ ‖ξ‖ * ‖a.1 ξ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖a.1‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (a.1.le_opNorm ξ) (norm_nonneg ξ)
        _ = ‖ξ‖ * ‖ξ‖ * ‖a‖ := by rw [hn]; ring)

noncomputable def ψ : A →L[ℂ] ℂ := vecState (δ 1)

lemma ψ_apply (a : A) : ψ a = inner ℂ (δ 1) (a.1 (δ 1)) := rfl

lemma ψ_leftA (g : G) : ψ (leftA g) = if g = 1 then 1 else 0 := by
  rw [ψ_apply, leftA, leftOp_δ, mul_one, inner_δ]
  by_cases h : g = 1 <;> simp [h, eq_comm]

lemma ψ_isFaithfulState : IsFaithfulState ψ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [ψ_apply] using inner_δ 1 1
  · intro a
    have h : ψ (star a * a) = inner ℂ (a.1 (δ 1)) (a.1 (δ 1)) := by
      rw [ψ_apply]
      change inner ℂ (δ 1) ((star a.1) (a.1 (δ 1))) = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [h, inner_self_eq_norm_sq_to_K]
    norm_cast
    exact ⟨rfl, sq_nonneg _⟩
  · intro a ha
    have h1 : a.1 (δ 1) = 0 := by
      rw [ψ_apply] at ha
      change inner ℂ (δ 1) ((star a.1) (a.1 (δ 1))) = 0 at ha
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at ha
      exact inner_self_eq_zero.mp ha
    have hδ : ∀ x : G, a.1 (δ x) = 0 := by
      intro x
      rw [← rightOp_δ_one x]
      have hcomm : a.1 (rightOp x⁻¹ (δ 1)) = rightOp x⁻¹ (a.1 (δ 1)) :=
        congrArg (fun T : H →L[ℂ] H => T (δ 1)) (A_comm_rightOp a x⁻¹)
      rw [hcomm, h1, map_zero]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro f
    have hsum : HasSum (fun x : G => a.1 (lp.single 2 x ((f : G → ℂ) x))) (a.1 f) :=
      a.1.hasSum (lp.hasSum_single (by norm_num) f)
    have hzero : (fun x : G => a.1 (lp.single 2 x ((f : G → ℂ) x))) = fun _ => 0 := by
      funext x
      have hs : lp.single 2 x ((f : G → ℂ) x) = ((f : G → ℂ) x) • δ x := by
        ext y
        simp [δ, lp.coeFn_smul, lp.single_apply, Pi.single_apply]
      rw [hs, map_smul, hδ x, smul_zero]
    rw [hzero] at hsum
    exact hsum.unique hasSum_zero

def u₁ : G := DihedralGroup.sr (n := 0) 0

def u₂ : G := DihedralGroup.sr (n := 0) 1

def g₀ : G := u₁ * u₂

lemma u₁_mul_u₁ : u₁ * u₁ = 1 := by
  simp [u₁, DihedralGroup.sr_mul_sr]

lemma u₂_mul_u₂ : u₂ * u₂ = 1 := by
  simp [u₂, DihedralGroup.sr_mul_sr]

lemma g₀_eq : g₀ = DihedralGroup.r (n := 0) 1 := by
  simp [g₀, u₁, u₂, DihedralGroup.sr_mul_sr]

noncomputable def A₁ : StarSubalgebra ℂ A := StarAlgebra.adjoin ℂ {leftA u₁}

noncomputable def A₂ : StarSubalgebra ℂ A := StarAlgebra.adjoin ℂ {leftA u₂}

lemma mem_adjoin_inv (u : G) (hu : u * u = 1) (x : A) :
    x ∈ StarAlgebra.adjoin ℂ {leftA u} ↔ ∃ c d : ℂ, x = c • (1 : A) + d • leftA u := by
  have huinv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have hsq : leftA u * leftA u = 1 := by rw [← leftA_mul, hu, leftA_one]
  have hst : star (leftA u) = leftA u := by rw [leftA_star, huinv]
  constructor
  · intro hx
    let S : StarSubalgebra ℂ A :=
      { carrier := {y : A | ∃ c d : ℂ, y = c • (1 : A) + d • leftA u}
        mul_mem' := by
          rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
          refine ⟨c₁ * c₂ + d₁ * d₂, c₁ * d₂ + d₁ * c₂, ?_⟩
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
          module
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
          refine ⟨c₁ + c₂, d₁ + d₂, ?_⟩
          module
        zero_mem' := ⟨0, 0, by simp⟩
        algebraMap_mem' := fun c => ⟨c, 0, by simp [Algebra.algebraMap_eq_smul_one]⟩
        star_mem' := by
          rintro _ ⟨c, d, rfl⟩
          exact ⟨star c, star d, by simp [hst]⟩ }
    have hle : StarAlgebra.adjoin ℂ {leftA u} ≤ S :=
      StarAlgebra.adjoin_le (by rintro _ rfl; exact ⟨0, 1, by simp⟩)
    exact hle hx
  · rintro ⟨c, d, rfl⟩
    have h1 : (1 : A) ∈ StarAlgebra.adjoin ℂ {leftA u} := one_mem _
    have h2 : leftA u ∈ StarAlgebra.adjoin ℂ {leftA u} := StarAlgebra.subset_adjoin ℂ _ rfl
    exact add_mem (SMulMemClass.smul_mem c h1) (SMulMemClass.smul_mem d h2)

lemma isClosed_adjoin_inv (u : G) (hu : u * u = 1) :
    IsClosed (StarAlgebra.adjoin ℂ {leftA u} : Set A) := by
  have heq : (StarAlgebra.adjoin ℂ {leftA u} : Set A) =
      (Submodule.span ℂ ({(1 : A), leftA u} : Set A) : Set A) := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_adjoin_inv u hu, Submodule.mem_span_pair]
    simp [eq_comm]
  rw [heq]
  have : FiniteDimensional ℂ (Submodule.span ℂ ({(1 : A), leftA u} : Set A)) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  exact Submodule.closed_of_finiteDimensional _

lemma A₁_isClosed : IsClosed (A₁ : Set A) := isClosed_adjoin_inv u₁ u₁_mul_u₁

lemma A₂_isClosed : IsClosed (A₂ : Set A) := isClosed_adjoin_inv u₂ u₂_mul_u₂

lemma sup_topologicalClosure_eq_top : (A₁ ⊔ A₂).topologicalClosure = ⊤ := by
  have hu₁ : leftA u₁ ∈ A₁ ⊔ A₂ :=
    (le_sup_left : A₁ ≤ A₁ ⊔ A₂) (StarAlgebra.subset_adjoin ℂ _ rfl)
  have hu₂ : leftA u₂ ∈ A₁ ⊔ A₂ :=
    (le_sup_right : A₂ ≤ A₁ ⊔ A₂) (StarAlgebra.subset_adjoin ℂ _ rfl)
  have hr1 : leftA (DihedralGroup.r (n := 0) 1) ∈ A₁ ⊔ A₂ := by
    rw [← g₀_eq, g₀, leftA_mul]
    exact mul_mem hu₁ hu₂
  have hrnat : ∀ n : ℕ, leftA (DihedralGroup.r (n := 0) (n : ZMod 0)) ∈ A₁ ⊔ A₂ := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, DihedralGroup.r_zero, leftA_one]
      exact one_mem (A₁ ⊔ A₂)
    | succ k ih =>
      have hmul : DihedralGroup.r (n := 0) ((k + 1 : ℕ) : ZMod 0) =
          DihedralGroup.r (n := 0) (k : ZMod 0) * DihedralGroup.r (n := 0) 1 := by
        rw [DihedralGroup.r_mul_r]
        push_cast
        rfl
      rw [hmul, leftA_mul]
      exact mul_mem ih hr1
  have hr : ∀ k : ZMod 0, leftA (DihedralGroup.r (n := 0) k) ∈ A₁ ⊔ A₂ := by
    intro k
    rcases Int.eq_nat_or_neg (k : ℤ) with ⟨n, hn | hn⟩
    · exact hn ▸ hrnat n
    · have h := star_mem (hrnat n)
      rw [leftA_star, DihedralGroup.inv_r] at h
      exact hn ▸ h
  have hall : ∀ x : G, leftA x ∈ (A₁ ⊔ A₂).topologicalClosure := by
    intro x
    apply StarSubalgebra.le_topologicalClosure
    cases x with
    | r k => exact hr k
    | sr k =>
      have hmul : DihedralGroup.sr (n := 0) k = u₁ * DihedralGroup.r (n := 0) k := by
        simp [u₁, DihedralGroup.sr_mul_r]
      rw [hmul, leftA_mul]
      exact mul_mem hu₁ (hr k)
  let T : StarSubalgebra ℂ (H →L[ℂ] H) :=
    (A₁ ⊔ A₂).topologicalClosure.map A.subtype
  have hT_closed : IsClosed (T : Set (H →L[ℂ] H)) := by
    have hmap : (T : Set (H →L[ℂ] H)) =
        Subtype.val '' ((A₁ ⊔ A₂).topologicalClosure : Set A) := rfl
    rw [hmap]
    exact A_isClosed.isClosedMap_subtype_val _
      (StarSubalgebra.isClosed_topologicalClosure (A₁ ⊔ A₂))
  have hA_le_T : A ≤ T :=
    StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact ⟨leftA x, hall x, rfl⟩))
      hT_closed
  rw [eq_top_iff]
  intro a _
  rcases hA_le_T a.2 with ⟨b, hb, hba⟩
  have : b = a := Subtype.ext hba
  rwa [← this]

def gen (i : Fin 2) : G := if i = 0 then u₁ else u₂

private def r0 (k : ℤ) : G := DihedralGroup.r (n := 0) k

private def sr0 (k : ℤ) : G := DihedralGroup.sr (n := 0) k

private lemma sr0_mul_r0 (i j : ℤ) : sr0 i * r0 j = sr0 (i + j) :=
  DihedralGroup.sr_mul_r (n := 0) i j

private lemma sr0_mul_sr0 (i j : ℤ) : sr0 i * sr0 j = r0 (j - i) :=
  DihedralGroup.sr_mul_sr (n := 0) i j

private def P0 (x : G) : Prop :=
  (∃ k : ℤ, 0 < k ∧ x = r0 k) ∨ (∃ k : ℤ, k ≤ 0 ∧ x = sr0 k)

private def P1 (x : G) : Prop :=
  (∃ k : ℤ, k < 0 ∧ x = r0 k) ∨ (∃ k : ℤ, 0 < k ∧ x = sr0 k)

private lemma ping_pong : ∀ l : List (Fin 2), ∀ a : Fin 2,
    (a :: l).IsChain (· ≠ ·) →
    if a = 0 then P0 ((a :: l).map gen).prod else P1 ((a :: l).map gen).prod
  | [], a, _ => by
    match a with
    | ⟨0, _⟩ =>
      change P0 (sr0 0 * 1)
      rw [mul_one]
      exact Or.inr ⟨0, le_rfl, rfl⟩
    | ⟨1, _⟩ =>
      change P1 (sr0 1 * 1)
      rw [mul_one]
      exact Or.inr ⟨1, by norm_num, rfl⟩
  | b :: tl, a, hch => by
    have hab : a ≠ b := List.IsChain.rel hch
    have htl : (b :: tl).IsChain (· ≠ ·) := List.IsChain.tail hch
    have ih := ping_pong tl b htl
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hab
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change P1 ((⟨1, by omega⟩ :: tl).map gen).prod at ih
      change P0 (sr0 0 * ((⟨1, by omega⟩ :: tl).map gen).prod)
      rcases ih with ⟨k, hk, hEq⟩ | ⟨k, hk, hEq⟩
      · rw [hEq, sr0_mul_r0, zero_add]
        exact Or.inr ⟨k, by omega, rfl⟩
      · rw [hEq, sr0_mul_sr0, sub_zero]
        exact Or.inl ⟨k, hk, rfl⟩
    | ⟨1, _⟩, ⟨0, _⟩ =>
      change P0 ((⟨0, by omega⟩ :: tl).map gen).prod at ih
      change P1 (sr0 1 * ((⟨0, by omega⟩ :: tl).map gen).prod)
      rcases ih with ⟨k, hk, hEq⟩ | ⟨k, hk, hEq⟩
      · rw [hEq, sr0_mul_r0]
        exact Or.inr ⟨1 + k, by omega, rfl⟩
      · rw [hEq, sr0_mul_sr0]
        exact Or.inl ⟨k - 1, by omega, rfl⟩
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hab

private lemma alt_prod_ne_one (l : List (Fin 2)) (hne : l ≠ []) (hch : l.IsChain (· ≠ ·)) :
    (l.map gen).prod ≠ 1 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a tl =>
    have h := ping_pong tl a hch
    rw [DihedralGroup.one_def]
    match a with
    | ⟨0, _⟩ =>
      change P0 _ at h
      rcases h with ⟨k, hk, hEq⟩ | ⟨k, _, hEq⟩
      · rw [hEq, r0]
        intro hc
        have : k = 0 := DihedralGroup.r.inj hc
        omega
      · rw [hEq, sr0]
        exact fun hc => nomatch hc
    | ⟨1, _⟩ =>
      change P1 _ at h
      rcases h with ⟨k, hk, hEq⟩ | ⟨k, _, hEq⟩
      · rw [hEq, r0]
        intro hc
        have : k = 0 := DihedralGroup.r.inj hc
        omega
      · rw [hEq, sr0]
        exact fun hc => nomatch hc

private lemma isChain_map_fst : ∀ l : List (Fin 2 × A),
    l.IsChain (fun x y => x.1 ≠ y.1) → (l.map Prod.fst).IsChain (· ≠ ·)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | _ :: y :: tl, h => by
    cases h with
    | cons_cons hxy htl =>
      exact List.IsChain.cons_cons hxy (isChain_map_fst (y :: tl) htl)

lemma centered_eq_smul (i : Fin 2) (a : A)
    (hmem : a ∈ (if i = 0 then A₁ else A₂)) (hψ : ψ a = 0) :
    ∃ d : ℂ, a = d • leftA (gen i) := by
  match i with
  | ⟨0, _⟩ =>
    change a ∈ A₁ at hmem
    rcases (mem_adjoin_inv u₁ u₁_mul_u₁ a).mp hmem with ⟨c, d, rfl⟩
    have hu1_ne : u₁ ≠ 1 := by
      rw [u₁, DihedralGroup.one_def]
      exact fun hc => nomatch hc
    have hc : c = 0 := by
      have h := hψ
      simp only [map_add, map_smul, smul_eq_mul, ← leftA_one, ψ_leftA, ↓reduceIte, hu1_ne, mul_one,
        mul_zero, add_zero] at h
      exact h
    exact ⟨d, by simp [hc, gen]⟩
  | ⟨1, _⟩ =>
    change a ∈ A₂ at hmem
    rcases (mem_adjoin_inv u₂ u₂_mul_u₂ a).mp hmem with ⟨c, d, rfl⟩
    have hu2_ne : u₂ ≠ 1 := by
      rw [u₂, DihedralGroup.one_def]
      exact fun hc => nomatch hc
    have hc : c = 0 := by
      have h := hψ
      simp only [map_add, map_smul, smul_eq_mul, ← leftA_one, ψ_leftA, ↓reduceIte, hu2_ne, mul_one,
        mul_zero, add_zero] at h
      exact h
    exact ⟨d, by simp [hc, gen]⟩

lemma areFree_A₁_A₂ : AreFree A₁ A₂ ψ := by
  intro l hne hch hmem
  have hprod : ∀ m : List (Fin 2 × A),
      (∀ p ∈ m, p.2 ∈ (if p.1 = 0 then A₁ else A₂) ∧ ψ p.2 = 0) →
      ∃ C : ℂ, (m.map Prod.snd).prod = C • leftA ((m.map (gen ∘ Prod.fst)).prod) := by
    intro m
    induction m with
    | nil =>
      intro _
      exact ⟨1, by simp [leftA_one]⟩
    | cons p tl ih =>
      intro hm
      rcases centered_eq_smul p.1 p.2 (hm p (by simp)).1 (hm p (by simp)).2 with ⟨d, hd⟩
      rcases ih (fun q hq => hm q (by simp [hq])) with ⟨C, hC⟩
      refine ⟨d * C, ?_⟩
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, hd, hC, smul_mul_assoc,
        mul_smul_comm, smul_smul, leftA_mul, mul_comm C d]
  rcases hprod l hmem with ⟨C, hC⟩
  rw [hC, map_smul, smul_eq_mul]
  have hne' : l.map Prod.fst ≠ [] := by simpa using hne
  have hch' : (l.map Prod.fst).IsChain (· ≠ ·) := isChain_map_fst l hch
  have hgne : ((l.map Prod.fst).map gen).prod ≠ 1 := alt_prod_ne_one _ hne' hch'
  rw [List.map_map] at hgne
  rw [ψ_leftA, if_neg hgne, mul_zero]

noncomputable def rankOneMap (ξ : H) (b : A) : A →L[ℂ] A :=
  (vecState ξ).smulRight b

lemma isCP_rankOne_star_mul (ξ : H) (t : A) :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) A),
      IsPosMatrix (M.map Subtype.val) →
      IsPosMatrix (M.map fun a => (rankOneMap ξ (star t * t) a).1) := by
  intro k M hM v
  simp only [Matrix.map_apply]
  set S : ℂ := ∑ i : Fin k, ∑ j : Fin k,
    inner ℂ (v i) ((rankOneMap ξ (star t * t) (M i j)).1 (v j))
  let w : G → Fin k → H := fun y i => ((t.1 (v i) : G → ℂ) y) • ξ
  let F : G → ℂ := fun y => ∑ i : Fin k, ∑ j : Fin k, inner ℂ (w y i) ((M i j).1 (w y j))
  have hterm : ∀ i j : Fin k,
      HasSum (fun y : G => inner ℂ (w y i) ((M i j).1 (w y j)))
        (inner ℂ (v i) ((rankOneMap ξ (star t * t) (M i j)).1 (v j))) := by
    intro i j
    have hhs := (lp.hasSum_inner (𝕜 := ℂ) (t.1 (v i)) (t.1 (v j))).mul_right
      (inner ℂ ξ ((M i j).1 ξ))
    have hfun : (fun y : G => inner ℂ ((t.1 (v i) : G → ℂ) y) ((t.1 (v j) : G → ℂ) y) *
        inner ℂ ξ ((M i j).1 ξ)) =
        (fun y : G => inner ℂ (w y i) ((M i j).1 (w y j))) := by
      funext y
      simp only [w, map_smul, inner_smul_left, inner_smul_right, RCLike.inner_apply]
      ring
    have hval : inner ℂ (t.1 (v i)) (t.1 (v j)) * inner ℂ ξ ((M i j).1 ξ) =
        inner ℂ (v i) ((rankOneMap ξ (star t * t) (M i j)).1 (v j)) := by
      change _ = inner ℂ (v i) (inner ℂ ξ ((M i j).1 ξ) • ((star t.1) (t.1 (v j))))
      simp only [inner_smul_right, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      ring
    rwa [hfun, hval] at hhs
  have hsum : HasSum F S :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => hterm i j
  have hF : ∀ y : G, (F y).im = 0 ∧ 0 ≤ (F y).re := fun y => by
    simpa [F, Matrix.map_apply] using hM (w y)
  have him : HasSum (fun y : G => (F y).im) S.im := Complex.imCLM.hasSum hsum
  have hre : HasSum (fun y : G => (F y).re) S.re := Complex.reCLM.hasSum hsum
  refine ⟨?_, ?_⟩
  · have hz : (fun y : G => (F y).im) = fun _ => 0 := funext fun y => (hF y).1
    rw [hz] at him
    exact him.unique hasSum_zero
  · exact hre.nonneg fun y => (hF y).2

lemma isCP_add {Φ₁ Φ₂ : A →L[ℂ] A}
    (h₁ : ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) A),
      IsPosMatrix (M.map Subtype.val) → IsPosMatrix (M.map fun a => (Φ₁ a).1))
    (h₂ : ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) A),
      IsPosMatrix (M.map Subtype.val) → IsPosMatrix (M.map fun a => (Φ₂ a).1)) :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) A),
      IsPosMatrix (M.map Subtype.val) → IsPosMatrix (M.map fun a => ((Φ₁ + Φ₂) a).1) := by
  intro k M hM v
  simp only [Matrix.map_apply]
  have hsplit : (∑ i : Fin k, ∑ j : Fin k, inner ℂ (v i) (((Φ₁ + Φ₂) (M i j)).1 (v j))) =
      (∑ i : Fin k, ∑ j : Fin k, inner ℂ (v i) ((Φ₁ (M i j)).1 (v j))) +
      (∑ i : Fin k, ∑ j : Fin k, inner ℂ (v i) ((Φ₂ (M i j)).1 (v j))) := by
    have hpt : ∀ i j : Fin k, inner ℂ (v i) (((Φ₁ + Φ₂) (M i j)).1 (v j)) =
        inner ℂ (v i) ((Φ₁ (M i j)).1 (v j)) + inner ℂ (v i) ((Φ₂ (M i j)).1 (v j)) := by
      intro i j
      change inner ℂ (v i) (((Φ₁ (M i j)).1 + (Φ₂ (M i j)).1) (v j)) = _
      rw [add_apply, inner_add_right]
    simp only [hpt, Finset.sum_add_distrib]
  rw [hsplit, Complex.add_im, Complex.add_re]
  have hv1 := h₁ k M hM v
  have hv2 := h₂ k M hM v
  simp only [Matrix.map_apply] at hv1 hv2
  exact ⟨by rw [hv1.1, hv2.1, add_zero], add_nonneg hv1.2 hv2.2⟩

noncomputable def θ : A →L[ℂ] A := rankOneMap (δ 1) 1

noncomputable def ξp : H := ((Real.sqrt 2 : ℂ)⁻¹) • (δ 1 + δ g₀)

noncomputable def ξm : H := ((Real.sqrt 2 : ℂ)⁻¹) • (δ 1 - δ g₀)

noncomputable def pProj : A := (1 / 2 : ℂ) • ((1 : A) + leftA u₁)

noncomputable def qProj : A := (1 / 2 : ℂ) • ((1 : A) - leftA u₁)

noncomputable def φ : A →L[ℂ] A := rankOneMap ξp pProj + rankOneMap ξm qProj

lemma sqrt2_inv_mul_conj :
    (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hreal : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  rw [hreal, ← mul_inv]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  rw [hsq]
  ring

lemma vecState_ξp (a : A) :
    vecState ξp a = (1 / 2 : ℂ) * (inner ℂ (δ 1) (a.1 (δ 1)) + inner ℂ (δ 1) (a.1 (δ g₀)) +
      inner ℂ (δ g₀) (a.1 (δ 1)) + inner ℂ (δ g₀) (a.1 (δ g₀))) := by
  change inner ℂ ξp (a.1 ξp) = _
  simp only [ξp, map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right]
  linear_combination
    (inner ℂ (δ 1) (a.1 (δ 1)) + inner ℂ (δ 1) (a.1 (δ g₀)) +
      inner ℂ (δ g₀) (a.1 (δ 1)) + inner ℂ (δ g₀) (a.1 (δ g₀))) * sqrt2_inv_mul_conj

lemma vecState_ξm (a : A) :
    vecState ξm a = (1 / 2 : ℂ) * (inner ℂ (δ 1) (a.1 (δ 1)) - inner ℂ (δ 1) (a.1 (δ g₀)) -
      inner ℂ (δ g₀) (a.1 (δ 1)) + inner ℂ (δ g₀) (a.1 (δ g₀))) := by
  change inner ℂ ξm (a.1 ξm) = _
  simp only [ξm, map_smul, map_sub, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right]
  linear_combination
    (inner ℂ (δ 1) (a.1 (δ 1)) - inner ℂ (δ 1) (a.1 (δ g₀)) -
      inner ℂ (δ g₀) (a.1 (δ 1)) + inner ℂ (δ g₀) (a.1 (δ g₀))) * sqrt2_inv_mul_conj

lemma pProj_star_mul : star pProj * pProj = pProj := by
  have huinv : u₁⁻¹ = u₁ := inv_eq_of_mul_eq_one_right u₁_mul_u₁
  have hst : star (leftA u₁) = leftA u₁ := by rw [leftA_star, huinv]
  have hsq : leftA u₁ * leftA u₁ = 1 := by rw [← leftA_mul, u₁_mul_u₁, leftA_one]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  simp only [pProj, star_smul, star_add, star_one, hst, hhalf, smul_mul_assoc, mul_smul_comm,
    add_mul, mul_add, one_mul, mul_one, hsq]
  module

lemma qProj_star_mul : star qProj * qProj = qProj := by
  have huinv : u₁⁻¹ = u₁ := inv_eq_of_mul_eq_one_right u₁_mul_u₁
  have hst : star (leftA u₁) = leftA u₁ := by rw [leftA_star, huinv]
  have hsq : leftA u₁ * leftA u₁ = 1 := by rw [← leftA_mul, u₁_mul_u₁, leftA_one]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  simp only [qProj, star_smul, star_sub, star_one, hst, hhalf, smul_mul_assoc, mul_smul_comm,
    sub_mul, mul_sub, one_mul, mul_one, hsq]
  module

lemma pProj_add_qProj : pProj + qProj = 1 := by
  simp only [pProj, qProj]
  module

lemma ψ_pProj : ψ pProj = 1 / 2 := by
  have hu1_ne : u₁ ≠ 1 := by
    rw [u₁, DihedralGroup.one_def]; exact fun hc => nomatch hc
  simp [pProj, map_smul, map_add, ← leftA_one, ψ_leftA, hu1_ne]

lemma ψ_qProj : ψ qProj = 1 / 2 := by
  have hu1_ne : u₁ ≠ 1 := by
    rw [u₁, DihedralGroup.one_def]; exact fun hc => nomatch hc
  simp [qProj, map_smul, map_sub, ← leftA_one, ψ_leftA, hu1_ne]

lemma g₀_ne_one : g₀ ≠ 1 := by
  rw [g₀_eq, DihedralGroup.one_def]
  intro hc
  have h := DihedralGroup.r.inj hc
  norm_num at h

lemma vecState_ξp_one : vecState ξp 1 = 1 := by
  rw [vecState_ξp]
  change (1 / 2 : ℂ) * (inner ℂ (δ 1) (δ 1) + inner ℂ (δ 1) (δ g₀) +
    inner ℂ (δ g₀) (δ 1) + inner ℂ (δ g₀) (δ g₀)) = 1
  simp only [inner_δ, ↓reduceIte, g₀_ne_one, g₀_ne_one.symm]
  norm_num

lemma vecState_ξm_one : vecState ξm 1 = 1 := by
  rw [vecState_ξm]
  change (1 / 2 : ℂ) * (inner ℂ (δ 1) (δ 1) - inner ℂ (δ 1) (δ g₀) -
    inner ℂ (δ g₀) (δ 1) + inner ℂ (δ g₀) (δ g₀)) = 1
  simp only [inner_δ, ↓reduceIte, g₀_ne_one, g₀_ne_one.symm]
  norm_num

lemma θ_isUCP : IsUCP θ := by
  refine ⟨?_, ?_⟩
  · change ψ 1 • (1 : A) = 1
    rw [ψ_isFaithfulState.1, one_smul]
  · simpa [θ] using isCP_rankOne_star_mul (δ 1) 1

lemma φ_isUCP : IsUCP φ := by
  refine ⟨?_, ?_⟩
  · change vecState ξp 1 • pProj + vecState ξm 1 • qProj = 1
    rw [vecState_ξp_one, vecState_ξm_one, one_smul, one_smul, pProj_add_qProj]
  · exact isCP_add
      (by simpa [pProj_star_mul] using isCP_rankOne_star_mul ξp pProj)
      (by simpa [qProj_star_mul] using isCP_rankOne_star_mul ξm qProj)

lemma ψ_θ (a : A) : ψ (θ a) = ψ a := by
  change ψ (ψ a • (1 : A)) = ψ a
  rw [map_smul, ψ_isFaithfulState.1, smul_eq_mul, mul_one]

lemma ψ_φ (a : A) : ψ (φ a) = ψ a := by
  change ψ (vecState ξp a • pProj + vecState ξm a • qProj) = ψ a
  rw [map_add, map_smul, map_smul, ψ_pProj, ψ_qProj, vecState_ξp, vecState_ξm, diag_eq_one a g₀]
  simp only [smul_eq_mul, ψ_apply]
  ring

private lemma φ_leftA_sr (k : ZMod 0) : φ (leftA (DihedralGroup.sr (n := 0) k)) = 0 := by
  have h1 : DihedralGroup.sr (n := 0) k ≠ 1 := by
    rw [DihedralGroup.one_def]; exact fun hc => nomatch hc
  have h2 : DihedralGroup.sr (n := 0) k * g₀ ≠ 1 := by
    rw [g₀_eq, DihedralGroup.sr_mul_r, DihedralGroup.one_def]; exact fun hc => nomatch hc
  have h3 : DihedralGroup.sr (n := 0) k ≠ g₀ := by
    rw [g₀_eq]; exact fun hc => nomatch hc
  have h4 : DihedralGroup.sr (n := 0) k * g₀ ≠ g₀ := by
    rw [g₀_eq, DihedralGroup.sr_mul_r]; exact fun hc => nomatch hc
  have hp : vecState ξp (leftA (DihedralGroup.sr (n := 0) k)) = 0 := by
    rw [vecState_ξp]
    change (1 / 2 : ℂ) * (inner ℂ (δ 1) (leftOp (DihedralGroup.sr (n := 0) k) (δ 1)) +
      inner ℂ (δ 1) (leftOp (DihedralGroup.sr (n := 0) k) (δ g₀)) +
      inner ℂ (δ g₀) (leftOp (DihedralGroup.sr (n := 0) k) (δ 1)) +
      inner ℂ (δ g₀) (leftOp (DihedralGroup.sr (n := 0) k) (δ g₀))) = 0
    simp [leftOp_δ, inner_δ, h1.symm, h2.symm, h3.symm, h4.symm]
  have hm : vecState ξm (leftA (DihedralGroup.sr (n := 0) k)) = 0 := by
    rw [vecState_ξm]
    change (1 / 2 : ℂ) * (inner ℂ (δ 1) (leftOp (DihedralGroup.sr (n := 0) k) (δ 1)) -
      inner ℂ (δ 1) (leftOp (DihedralGroup.sr (n := 0) k) (δ g₀)) -
      inner ℂ (δ g₀) (leftOp (DihedralGroup.sr (n := 0) k) (δ 1)) +
      inner ℂ (δ g₀) (leftOp (DihedralGroup.sr (n := 0) k) (δ g₀))) = 0
    simp [leftOp_δ, inner_δ, h1.symm, h2.symm, h3.symm, h4.symm]
  change vecState ξp (leftA (DihedralGroup.sr (n := 0) k)) • pProj +
    vecState ξm (leftA (DihedralGroup.sr (n := 0) k)) • qProj = 0
  rw [hp, hm, zero_smul, zero_smul, add_zero]

private lemma θ_leftA_sr (k : ZMod 0) : θ (leftA (DihedralGroup.sr (n := 0) k)) = 0 := by
  have h1 : DihedralGroup.sr (n := 0) k ≠ 1 := by
    rw [DihedralGroup.one_def]; exact fun hc => nomatch hc
  change ψ (leftA (DihedralGroup.sr (n := 0) k)) • (1 : A) = 0
  rw [ψ_leftA, if_neg h1, zero_smul]

lemma agree_on_A₁ (x : A) (hx : x ∈ A₁) : θ x ∈ A₁ ∧ φ x = θ x := by
  rcases (mem_adjoin_inv u₁ u₁_mul_u₁ x).mp hx with ⟨c, d, rfl⟩
  have hθ1 : θ 1 = 1 := θ_isUCP.1
  have hφ1 : φ 1 = 1 := φ_isUCP.1
  have hθu : θ (leftA u₁) = 0 := θ_leftA_sr 0
  have hφu : φ (leftA u₁) = 0 := φ_leftA_sr 0
  have hθ : θ (c • (1 : A) + d • leftA u₁) = c • (1 : A) := by
    rw [map_add, map_smul, map_smul, hθ1, hθu, smul_zero, add_zero]
  have hφ : φ (c • (1 : A) + d • leftA u₁) = c • (1 : A) := by
    rw [map_add, map_smul, map_smul, hφ1, hφu, smul_zero, add_zero]
  refine ⟨?_, hφ.trans hθ.symm⟩
  rw [hθ, ← Algebra.algebraMap_eq_smul_one]
  exact algebraMap_mem A₁ c

lemma agree_on_A₂ (x : A) (hx : x ∈ A₂) : θ x ∈ A₂ ∧ φ x = θ x := by
  rcases (mem_adjoin_inv u₂ u₂_mul_u₂ x).mp hx with ⟨c, d, rfl⟩
  have hθ1 : θ 1 = 1 := θ_isUCP.1
  have hφ1 : φ 1 = 1 := φ_isUCP.1
  have hθu : θ (leftA u₂) = 0 := θ_leftA_sr 1
  have hφu : φ (leftA u₂) = 0 := φ_leftA_sr 1
  have hθ : θ (c • (1 : A) + d • leftA u₂) = c • (1 : A) := by
    rw [map_add, map_smul, map_smul, hθ1, hθu, smul_zero, add_zero]
  have hφ : φ (c • (1 : A) + d • leftA u₂) = c • (1 : A) := by
    rw [map_add, map_smul, map_smul, hφ1, hφu, smul_zero, add_zero]
  refine ⟨?_, hφ.trans hθ.symm⟩
  rw [hθ, ← Algebra.algebraMap_eq_smul_one]
  exact algebraMap_mem A₂ c

lemma θ_ne_φ : θ ≠ φ := by
  intro heq
  have hval := congrArg (fun F : A →L[ℂ] A => ((F (leftA g₀)).1 (δ 1) : G → ℂ) u₁) heq
  have hθ : θ (leftA g₀) = 0 := by
    change ψ (leftA g₀) • (1 : A) = 0
    rw [ψ_leftA, if_neg g₀_ne_one, zero_smul]
  have hgg1 : g₀ * g₀ ≠ 1 := by
    rw [g₀_eq, DihedralGroup.r_mul_r, DihedralGroup.one_def]
    intro hc
    have h := DihedralGroup.r.inj hc
    norm_num at h
  have hggg : g₀ * g₀ ≠ g₀ := by
    intro hc
    exact g₀_ne_one (mul_left_cancel (a := g₀) (by simpa using hc))
  have hp : vecState ξp (leftA g₀) = 1 / 2 := by
    rw [vecState_ξp]
    change (1 / 2 : ℂ) * (inner ℂ (δ 1) (leftOp g₀ (δ 1)) +
      inner ℂ (δ 1) (leftOp g₀ (δ g₀)) +
      inner ℂ (δ g₀) (leftOp g₀ (δ 1)) +
      inner ℂ (δ g₀) (leftOp g₀ (δ g₀))) = 1 / 2
    simp only [leftOp_δ, mul_one, inner_δ, ↓reduceIte, g₀_ne_one.symm, hgg1.symm, hggg.symm]
    norm_num
  have hm : vecState ξm (leftA g₀) = -(1 / 2) := by
    rw [vecState_ξm]
    change (1 / 2 : ℂ) * (inner ℂ (δ 1) (leftOp g₀ (δ 1)) -
      inner ℂ (δ 1) (leftOp g₀ (δ g₀)) -
      inner ℂ (δ g₀) (leftOp g₀ (δ 1)) +
      inner ℂ (δ g₀) (leftOp g₀ (δ g₀))) = -(1 / 2)
    simp only [leftOp_δ, mul_one, inner_δ, ↓reduceIte, g₀_ne_one.symm, hgg1.symm, hggg.symm]
    norm_num
  have hφ : φ (leftA g₀) = (1 / 2 : ℂ) • leftA u₁ := by
    change vecState ξp (leftA g₀) • pProj + vecState ξm (leftA g₀) • qProj = _
    rw [hp, hm]
    simp only [pProj, qProj]
    module
  rw [hθ, hφ] at hval
  have hlhs : ((0 : A).1 (δ 1) : G → ℂ) u₁ = 0 := rfl
  have hrhs : (((1 / 2 : ℂ) • leftA u₁).1 (δ 1) : G → ℂ) u₁ = 1 / 2 := by
    rw [SetLike.val_smul, smul_apply, lp.coeFn_smul, Pi.smul_apply,
      show (leftA u₁).1 = leftOp u₁ from rfl, leftOp_δ, mul_one, δ, lp.single_apply,
      Pi.single_eq_same]
    simp
  rw [hlhs, hrhs] at hval
  norm_num at hval

theorem sol : type_of% @OMA.S_mo_227394.main :=
  ⟨H, inferInstance, inferInstance, inferInstance, A, A₁, A₂, ψ, θ, φ,
    A_isClosed, A₁_isClosed, A₂_isClosed, ψ_isFaithfulState, areFree_A₁_A₂,
    sup_topologicalClosure_eq_top, θ_isUCP, φ_isUCP, agree_on_A₁, agree_on_A₂,
    ψ_θ, ψ_φ, θ_ne_φ⟩

end MO227394

theorem OMA.solution : type_of% @OMA.S_mo_227394.main := MO227394.sol
