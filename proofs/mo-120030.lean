import OMAStatements.S_mo_120030
import Mathlib
open OMA.S_mo_120030
private def basis {n} (j : Fin n) : V n := fun l => if j = l then 1 else 0
private theorem expand_apply {n k} (c : Word n k → ℤ) (v : Fin k → V n) : expand c v = ∑ w, c w * ∏ i, v i (w i) := by
  simp [expand, zsmul_eq_mul]
private theorem expand_basis {n k} (c : Word n k → ℤ) (w : Word n k) : expand c (basis ∘ w) = c w := by
  classical
  rw [expand_apply, Finset.sum_eq_single w]
  · simp [basis]
  · intro u _ huw
    have ⟨i, hi⟩ : ∃ i, w i ≠ u i := by
      by_contra! h
      exact huw (funext h).symm
    have hz : (∏ j : Fin k, (basis ∘ w) j (u j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [basis, hi])
    rw [hz, mul_zero]
  · simp
private theorem expand_repr {n k} (F : T n k) : expand (fun w => F (basis ∘ w)) = F := by
  classical
  apply MultilinearMap.ext
  intro v
  rw [expand_apply]
  conv_rhs => rw [show v = fun i => ∑ j : Fin n, v i j • basis j from by
    funext i l
    simp [basis, Finset.sum_apply, zsmul_eq_mul, mul_ite, Finset.sum_ite_eq']]
  rw [F.map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [F.map_smul_univ]
  exact mul_comm _ _
private theorem onto {n k} : Function.Surjective (@wt n k) := by
  intro a
  obtain ⟨w, _, h⟩ := Finset.mem_image.mp a.property
  exact ⟨w, Subtype.ext h⟩
private theorem perm_weight {n k} (w : Word n k) (e : Equiv.Perm (Fin k)) : wt (w ∘ e) = wt w := by
  apply Subtype.ext
  funext j
  change (Finset.univ.filter (fun i => w (e i) = j)).card = (Finset.univ.filter (fun i => w i = j)).card
  apply Finset.card_bij (fun i _ => e i)
  · simp
  · intro a _ b _ h
    exact e.injective h
  · intro b hb
    exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩
private theorem weight_perm {n k} (u w : Word n k) (h : wt u = wt w) : ∃ e : Equiv.Perm (Fin k), u = w ∘ e := by
  classical
  have hc (j : Fin n) : Fintype.card {i // u i = j} = Fintype.card {i // w i = j} := by
    simpa [wt, weight, Fintype.card_subtype] using congrArg (fun a : A n k => a.val j) h
  let E (j : Fin n) := Fintype.equivOfCardEq (hc j)
  let e : Fin k ≃ Fin k := (Equiv.sigmaFiberEquiv u).symm.trans ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv w))
  exact ⟨e, funext fun i => ((E (u i) ⟨i, rfl⟩).property).symm⟩
private theorem symm_coeff {n k} (c : Word n k → ℤ) : Symm (expand c) ↔ ∃ d : A n k → ℤ, ∀ w, c w = d (wt w) := by
  classical
  constructor
  · intro h
    choose r hr using @onto n k
    refine ⟨fun a => c (r a), fun w => ?_⟩
    obtain ⟨e, he⟩ := weight_perm w (r (wt w)) (hr (wt w)).symm
    have H := h e (basis ∘ r (wt w))
    change expand c (basis ∘ (r (wt w) ∘ e)) = _ at H
    rw [← he, expand_basis, expand_basis] at H
    exact H
  · rintro ⟨d, hd⟩ e v
    simp only [expand_apply]
    apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin n)))
    intro w
    change c w * (∏ i, v (e i) (w i)) = c (w ∘ e.symm) * (∏ i, v i (w (e.symm i)))
    rw [hd w, hd (w ∘ e.symm), perm_weight]
    congr 1
    exact Fintype.prod_equiv e _ _ (by simp)
private theorem fiber_diag {n k} (c : Word n k → ℤ) (x : V n) : expand c (fun _ => x) = ∑ a : A n k, fiberSum c a * ∏ j, x j ^ a.val j := by
  classical
  rw [expand_apply, ← Finset.sum_fiberwise Finset.univ wt]
  apply Finset.sum_congr rfl
  intro a _
  rw [fiberSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  rw [← (Finset.mem_filter.mp hw).2]
  congr 1
  rw [← Finset.prod_fiberwise Finset.univ w]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_congr rfl (fun i hi => congrArg x (Finset.mem_filter.mp hi).2)]
  simp [wt, weight]
private theorem fiber_const {n k} (d : A n k → ℤ) (a : A n k) : fiberSum (fun w => d (wt w)) a = ((fiber a).card : ℤ) * d a := by
  classical
  calc
    _ = ∑ _w ∈ fiber a, d a := Finset.sum_congr rfl (fun w hw => congrArg d (Finset.mem_filter.mp hw).2)
    _ = _ := by simp [nsmul_eq_mul]
private theorem quad (a b c : ℤ) : (∃ F : B, (∀ x y, F x y = F y x) ∧ ∀ x, F x x = a*x 0^2 + b*x 0*x 1 + c*x 1^2) ↔ (2 : ℤ) ∣ b := by
  constructor
  · rintro ⟨F, hs, hf⟩
    let e : V 2 := basis 0
    let f : V 2 := basis 1
    refine ⟨F e f, ?_⟩
    have he := hf e
    have hf' := hf f
    have h := hf (e + f)
    norm_num [e, f, basis, Pi.add_apply, map_add, LinearMap.add_apply] at he hf' h
    linarith [hs e f]
  · rintro ⟨d, rfl⟩
    let p (i : Fin 2) : V 2 →ₗ[ℤ] ℤ := LinearMap.proj i
    let m (i j : Fin 2) : B := ((LinearMap.mul ℤ ℤ).compl₂ (p j)).comp (p i)
    refine ⟨a • m 0 0 + d • m 0 1 + d • m 1 0 + c • m 1 1, ?_, ?_⟩
    · intro x y
      simp [m, p, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
      ring
    · intro x
      simp [m, p, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_120030.main := by
  classical
  refine ⟨fun n k => ⟨⟨?_, ?_⟩, ?_, symm_coeff, fiber_diag, ?_⟩, quad⟩
  · intro c d h
    funext w
    simpa only [expand_basis] using congrArg (fun F : T n k => F (basis ∘ w)) h
  · intro F
    exact ⟨_, expand_repr F⟩
  · intro b
    choose r hr using @onto n k
    refine ⟨fun w => if w = r (wt w) then b (wt w) else 0, ?_⟩
    funext a
    unfold fiberSum
    rw [Finset.sum_eq_single (r a)]
    · simp [hr]
    · intro w hw h
      rw [(Finset.mem_filter.mp hw).2, if_neg h]
    · simp [fiber, hr]
  · intro b
    constructor
    · rintro ⟨c, hs, rfl⟩ a
      obtain ⟨d, hd⟩ := (symm_coeff c).mp hs
      rw [show c = fun w => d (wt w) from funext hd, fiber_const]
      exact dvd_mul_right _ _
    · intro h
      choose d hd using h
      refine ⟨fun w => d (wt w), (symm_coeff _).mpr ⟨d, fun _ => rfl⟩, ?_⟩
      funext a
      exact (fiber_const d a).trans (hd a).symm
