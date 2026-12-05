import OMAStatements.S_arxiv_2608_16865

/-!
Proof (Doğa Özden and Claude) of Proposition 3.8 (first sentence) of arXiv:2608.16865
(Galindo–Rowell), plus invertibility.

Following the paper's proof: decompose `(V ⊕ W)^{⊗3}` into the eight summands indexed by words of
length three in `V` and `W` and compare both sides of (2.1) on each. On `V^{⊗3}` and `W^{⊗3}` the
operator `R ⊞ S` restricts to `R`, resp. `S` (`nat_l`, `nat_r`), so the braid relation there is
that of `R`, resp. `S` (`pure_case`). On each mixed summand both sides move the unique factor of
the other type past the remaining two by flips and apply `R` or `S` once to the two factors of the
same type (`c_vvw`, …, `c_vww`; computed on pure tensors after generalising the single `R`/`S`
value). Invertibility: `boxSum R⁻¹ S⁻¹` is a two-sided inverse of `boxSum R S` (`inv_comp`).
-/

namespace OMA.P2608_16865

open TensorProduct OMA.S_arxiv_2608_16865
open OMA.S_arxiv_2608_16865
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (R : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)

@[simp] lemma b_ll (a b : V) : boxSum R S ((a, (0:W)) ⊗ₜ (b, (0:W))) =
    TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) (R (a ⊗ₜ b)) := by
  simp [boxSum, Prod.mk_zero_zero]
@[simp] lemma b_lr (a : V) (b : W) : boxSum R S ((a, (0:W)) ⊗ₜ ((0:V), b)) = ((0:V), b) ⊗ₜ (a, (0:W)) := by
  simp [boxSum, Prod.mk_zero_zero]
@[simp] lemma b_rl (a : W) (b : V) : boxSum R S (((0:V), a) ⊗ₜ (b, (0:W))) = (b, (0:W)) ⊗ₜ ((0:V), a) := by
  simp [boxSum, Prod.mk_zero_zero]
@[simp] lemma b_rr (a b : W) : boxSum R S (((0:V), a) ⊗ₜ ((0:V), b)) =
    TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) (S (a ⊗ₜ b)) := by
  simp [boxSum, Prod.mk_zero_zero]

variable {U : Type} [AddCommGroup U] [Module ℂ U]
@[simp] lemma r12_tmul (B : U ⊗[ℂ] U →ₗ[ℂ] U ⊗[ℂ] U) (x y z : U) :
    R12 B (x ⊗ₜ y ⊗ₜ z) = B (x ⊗ₜ y) ⊗ₜ z := by simp [R12]
@[simp] lemma r23_tmul (B : U ⊗[ℂ] U →ₗ[ℂ] U ⊗[ℂ] U) (x y z : U) :
    R23 B (x ⊗ₜ y ⊗ₜ z) = (TensorProduct.assoc ℂ U U U).symm (x ⊗ₜ B (y ⊗ₜ z)) := by simp [R23]

lemma c_vvw (a : V) (b : V) (c : W) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S)) ((a, (0:W)) ⊗ₜ (b, (0:W)) ⊗ₜ ((0:V), c)) =
    (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S)) ((a, (0:W)) ⊗ₜ (b, (0:W)) ⊗ₜ ((0:V), c)) := by
  simp only [LinearMap.comp_apply, r12_tmul, r23_tmul, b_ll, b_lr, b_rl, b_rr, TensorProduct.assoc_symm_tmul]
  generalize R (a ⊗ₜ b) = T
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add] at *; rw [hx, hy]

lemma c_vwv (a : V) (b : W) (c : V) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S)) ((a, (0:W)) ⊗ₜ ((0:V), b) ⊗ₜ (c, (0:W))) =
    (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S)) ((a, (0:W)) ⊗ₜ ((0:V), b) ⊗ₜ (c, (0:W))) := by
  simp only [LinearMap.comp_apply, r12_tmul, r23_tmul, b_ll, b_lr, b_rl, b_rr, TensorProduct.assoc_symm_tmul]
  generalize R (a ⊗ₜ c) = T
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add] at *; rw [hx, hy]

lemma c_wvv (a : W) (b : V) (c : V) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S)) (((0:V), a) ⊗ₜ (b, (0:W)) ⊗ₜ (c, (0:W))) =
    (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S)) (((0:V), a) ⊗ₜ (b, (0:W)) ⊗ₜ (c, (0:W))) := by
  simp only [LinearMap.comp_apply, r12_tmul, r23_tmul, b_ll, b_lr, b_rl, b_rr, TensorProduct.assoc_symm_tmul]
  generalize R (b ⊗ₜ c) = T
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add] at *; rw [hx, hy]

lemma c_wwv (a : W) (b : W) (c : V) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S)) (((0:V), a) ⊗ₜ ((0:V), b) ⊗ₜ (c, (0:W))) =
    (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S)) (((0:V), a) ⊗ₜ ((0:V), b) ⊗ₜ (c, (0:W))) := by
  simp only [LinearMap.comp_apply, r12_tmul, r23_tmul, b_ll, b_lr, b_rl, b_rr, TensorProduct.assoc_symm_tmul]
  generalize S (a ⊗ₜ b) = T
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add] at *; rw [hx, hy]

lemma c_wvw (a : W) (b : V) (c : W) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S)) (((0:V), a) ⊗ₜ (b, (0:W)) ⊗ₜ ((0:V), c)) =
    (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S)) (((0:V), a) ⊗ₜ (b, (0:W)) ⊗ₜ ((0:V), c)) := by
  simp only [LinearMap.comp_apply, r12_tmul, r23_tmul, b_ll, b_lr, b_rl, b_rr, TensorProduct.assoc_symm_tmul]
  generalize S (a ⊗ₜ c) = T
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add] at *; rw [hx, hy]

lemma c_vww (a : V) (b : W) (c : W) :
    (R12 (boxSum R S) ∘ₗ R23 (boxSum R S) ∘ₗ R12 (boxSum R S)) ((a, (0:W)) ⊗ₜ ((0:V), b) ⊗ₜ ((0:V), c)) =
    (R23 (boxSum R S) ∘ₗ R12 (boxSum R S) ∘ₗ R23 (boxSum R S)) ((a, (0:W)) ⊗ₜ ((0:V), b) ⊗ₜ ((0:V), c)) := by
  simp only [LinearMap.comp_apply, r12_tmul, r23_tmul, b_ll, b_lr, b_rl, b_rr, TensorProduct.assoc_symm_tmul]
  generalize S (b ⊗ₜ c) = T
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add] at *; rw [hx, hy]

omit [AddCommGroup U] [Module ℂ U] in
lemma nat_l : boxSum R S ∘ₗ TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) =
    TensorProduct.map (LinearMap.inl ℂ V W) (LinearMap.inl ℂ V W) ∘ₗ R := by
  apply TensorProduct.ext'; intro a b; simp

omit [AddCommGroup U] [Module ℂ U] in
lemma nat_r : boxSum R S ∘ₗ TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) =
    TensorProduct.map (LinearMap.inr ℂ V W) (LinearMap.inr ℂ V W) ∘ₗ S := by
  apply TensorProduct.ext'; intro a b; simp

lemma pure_case {X : Type} [AddCommGroup X] [Module ℂ X] (Rx : X ⊗[ℂ] X →ₗ[ℂ] X ⊗[ℂ] X)
    (B : U ⊗[ℂ] U →ₗ[ℂ] U ⊗[ℂ] U) (i : X →ₗ[ℂ] U)
    (hnat : B ∘ₗ TensorProduct.map i i = TensorProduct.map i i ∘ₗ Rx) (hR : IsYB Rx) (a b c : X) :
    (R12 B ∘ₗ R23 B ∘ₗ R12 B) (i a ⊗ₜ i b ⊗ₜ i c) = (R23 B ∘ₗ R12 B ∘ₗ R23 B) (i a ⊗ₜ i b ⊗ₜ i c) := by
  set M3 := TensorProduct.map (TensorProduct.map i i) i with hM3
  have hp : ∀ T : X ⊗[ℂ] X, B (TensorProduct.map i i T) = TensorProduct.map i i (Rx T) := fun T => by
    rw [← LinearMap.comp_apply, hnat, LinearMap.comp_apply]
  have n12 : R12 B ∘ₗ M3 = M3 ∘ₗ R12 Rx := by
    apply TensorProduct.ext_threefold; intro x y z
    simp only [LinearMap.comp_apply, hM3, TensorProduct.map_tmul, r12_tmul]
    rw [← TensorProduct.map_tmul i i, hp]
  have n23 : R23 B ∘ₗ M3 = M3 ∘ₗ R23 Rx := by
    apply TensorProduct.ext_threefold; intro x y z
    simp only [LinearMap.comp_apply, hM3, TensorProduct.map_tmul, r23_tmul]
    rw [← TensorProduct.map_tmul i i, hp]
    generalize Rx (y ⊗ₜ z) = T
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add u v hu hv => simp only [map_add, TensorProduct.tmul_add] at *; rw [hu, hv]
  have e : (i a ⊗ₜ i b ⊗ₜ i c : (U ⊗[ℂ] U) ⊗[ℂ] U) = M3 (a ⊗ₜ b ⊗ₜ c) := by simp [hM3]
  have push : ∀ (A1 A2 A3 : (U ⊗[ℂ] U) ⊗[ℂ] U →ₗ[ℂ] (U ⊗[ℂ] U) ⊗[ℂ] U)
      (a1 a2 a3 : (X ⊗[ℂ] X) ⊗[ℂ] X →ₗ[ℂ] (X ⊗[ℂ] X) ⊗[ℂ] X),
      A1 ∘ₗ M3 = M3 ∘ₗ a1 → A2 ∘ₗ M3 = M3 ∘ₗ a2 → A3 ∘ₗ M3 = M3 ∘ₗ a3 →
      (A1 ∘ₗ A2 ∘ₗ A3) ∘ₗ M3 = M3 ∘ₗ (a1 ∘ₗ a2 ∘ₗ a3) := by
    intro A1 A2 A3 a1 a2 a3 h1 h2 h3
    calc (A1 ∘ₗ A2 ∘ₗ A3) ∘ₗ M3 = A1 ∘ₗ (A2 ∘ₗ (A3 ∘ₗ M3)) := by simp only [LinearMap.comp_assoc]
      _ = A1 ∘ₗ ((A2 ∘ₗ M3) ∘ₗ a3) := by rw [h3, LinearMap.comp_assoc]
      _ = (A1 ∘ₗ M3) ∘ₗ (a2 ∘ₗ a3) := by rw [h2]; simp only [LinearMap.comp_assoc]
      _ = M3 ∘ₗ (a1 ∘ₗ a2 ∘ₗ a3) := by rw [h1]; simp only [LinearMap.comp_assoc]
  rw [e, ← LinearMap.comp_apply (R12 B ∘ₗ R23 B ∘ₗ R12 B), ← LinearMap.comp_apply (R23 B ∘ₗ R12 B ∘ₗ R23 B),
    push _ _ _ _ _ _ n12 n23 n12, push _ _ _ _ _ _ n23 n12 n23]
  unfold IsYB at hR
  rw [hR]

omit [AddCommGroup U] [Module ℂ U] in
theorem yb (hR : IsYB R) (hS : IsYB S) : IsYB (boxSum R S) := by
  unfold IsYB
  apply TensorProduct.ext_threefold; intro x y z
  rw [← Prod.fst_add_snd x, ← Prod.fst_add_snd y, ← Prod.fst_add_snd z]
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
  have vvv := pure_case R (boxSum R S) (LinearMap.inl ℂ V W) (nat_l R S) hR x.1 y.1 z.1
  have www := pure_case S (boxSum R S) (LinearMap.inr ℂ V W) (nat_r R S) hS x.2 y.2 z.2
  simp only [LinearMap.inl_apply, LinearMap.inr_apply] at vvv www
  rw [vvv, www, c_vvw, c_vwv, c_wvv, c_wwv, c_wvw, c_vww]

omit [AddCommGroup U] [Module ℂ U] in
lemma inv_comp (R' : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) (S' : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W)
    (hR : R' ∘ₗ R = LinearMap.id) (hS : S' ∘ₗ S = LinearMap.id) :
    boxSum R' S' ∘ₗ boxSum R S = LinearMap.id := by
  apply TensorProduct.ext'; intro x y
  rw [← Prod.fst_add_snd x, ← Prod.fst_add_snd y]
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, LinearMap.comp_apply,
    b_ll, b_lr, b_rl, b_rr, LinearMap.id_apply]
  rw [← LinearMap.comp_apply (boxSum R' S'), nat_l, ← LinearMap.comp_apply (boxSum R' S'), nat_r]
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply R' R, hR, ← LinearMap.comp_apply S' S, hS]
  simp

theorem main_proof : type_of% @OMA.S_arxiv_2608_16865.main := by
  intro V W _ _ _ _ R S hR hS
  refine ⟨yb R S hR hS, fun hRb hSb => ?_⟩
  set eR := LinearEquiv.ofBijective R hRb
  set eS := LinearEquiv.ofBijective S hSb
  have l1 : (eR.symm : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) ∘ₗ R = LinearMap.id :=
    LinearMap.ext fun x => eR.symm_apply_apply x
  have l2 : (eS.symm : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W) ∘ₗ S = LinearMap.id :=
    LinearMap.ext fun x => eS.symm_apply_apply x
  have r1 : R ∘ₗ (eR.symm : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V) = LinearMap.id :=
    LinearMap.ext fun x => eR.apply_symm_apply x
  have r2 : S ∘ₗ (eS.symm : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W) = LinearMap.id :=
    LinearMap.ext fun x => eS.apply_symm_apply x
  have hl := inv_comp R S _ _ l1 l2
  have hr := inv_comp _ _ R S r1 r2
  refine Function.bijective_iff_has_inverse.mpr ⟨boxSum (eR.symm : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V)
    (eS.symm : W ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] W), fun x => ?_, fun x => ?_⟩
  · exact congrArg (fun f => f x) hl
  · exact congrArg (fun f => f x) hr

end OMA.P2608_16865

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16865.main := OMA.P2608_16865.main_proof
