import OMAStatements.S_mo_338889
import Mathlib

namespace OMA.P_mo_338889

open exteriorPower OMA.S_mo_338889

variable {n : ℕ}

/-- The index of `v_S(k)`. -/
def idx (S : Finset (Fin n)) (k : Fin n) : Fin n ⊕ Fin n := if k ∈ S then Sum.inl k else Sum.inr k

lemma vS_eq (S : Finset (Fin n)) (k : Fin n) :
    (if k ∈ S then e n k else f n k) = Pi.single (idx S k) 1 := by
  unfold idx e f; split_ifs <;> rfl

lemma wedge_eq (S : Finset (Fin n)) :
    wedge n S = ιMulti ℂ n (fun k => (Pi.single (idx S k) 1 : V n)) := by
  unfold wedge; simp_rw [vS_eq]

lemma T_single (j : Fin n ⊕ Fin n) :
    T n (Pi.single j 1) = Pi.single (shift n j) 1 := by
  have h := (Pi.basisFun ℂ (Fin n ⊕ Fin n)).constr_basis ℂ
    (fun j => (Pi.single (shift n j) 1 : V n)) j
  rw [Pi.basisFun_apply] at h
  exact h

lemma rot_val (k : Fin n) :
    ((finRotate n k : Fin n) : ℕ) = if (k : ℕ) + 1 < n then (k : ℕ) + 1 else 0 := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    rw [coe_finRotate]
    have hk := k.isLt
    split_ifs with h1 h2 h2
    · subst h1; simp at h2
    · rfl
    · simp [Fin.ext_iff] at h1; omega
    · simp [Fin.ext_iff] at h1; omega

/-- The image of `S` under the shift. -/
def sig (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ¬ (((finRotate n).symm j ∈ S) ↔ ((j : ℕ) = 0)))

lemma mem_sig_rot (S : Finset (Fin n)) (k : Fin n) :
    finRotate n k ∈ sig S ↔ ¬ ((k ∈ S) ↔ ((finRotate n k : ℕ) = 0)) := by
  unfold sig
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]

lemma shift_idx (S : Finset (Fin n)) (k : Fin n) :
    shift n (idx S k) = idx (sig S) (finRotate n k) := by
  have hr := rot_val k
  have hm := mem_sig_rot S k
  unfold idx
  by_cases hk : k ∈ S <;> by_cases hl : (k : ℕ) + 1 < n
  · have h0 : ((finRotate n k : Fin n) : ℕ) ≠ 0 := by rw [hr, if_pos hl]; omega
    have hin : finRotate n k ∈ sig S := by rw [hm]; tauto
    rw [if_pos hk, if_pos hin]
    simp only [shift, dif_pos hl, Sum.inl.injEq]
    apply Fin.ext; rw [hr, if_pos hl]
  · have h0 : ((finRotate n k : Fin n) : ℕ) = 0 := by rw [hr, if_neg hl]
    have hin : finRotate n k ∉ sig S := by rw [hm]; tauto
    rw [if_pos hk, if_neg hin]
    simp only [shift, dif_neg hl, Sum.inr.injEq]
    apply Fin.ext; rw [h0]
  · have h0 : ((finRotate n k : Fin n) : ℕ) ≠ 0 := by rw [hr, if_pos hl]; omega
    have hin : finRotate n k ∉ sig S := by rw [hm]; tauto
    rw [if_neg hk, if_neg hin]
    simp only [shift, dif_pos hl, Sum.inr.injEq]
    apply Fin.ext; rw [hr, if_pos hl]
  · have h0 : ((finRotate n k : Fin n) : ℕ) = 0 := by rw [hr, if_neg hl]
    have hin : finRotate n k ∈ sig S := by rw [hm]; tauto
    rw [if_neg hk, if_pos hin]
    simp only [shift, dif_neg hl, Sum.inl.injEq]
    apply Fin.ext; rw [h0]

lemma map_wedge (S : Finset (Fin n)) :
    map n (T n) (wedge n S) =
      (((Equiv.Perm.sign (finRotate n) : ℤ) : ℂ)) • wedge n (sig S) := by
  rw [wedge_eq, map_apply_ιMulti, wedge_eq]
  have hc : (T n ∘ fun k => (Pi.single (idx S k) 1 : V n)) =
      (fun k => (Pi.single (idx (sig S) k) 1 : V n)) ∘ finRotate n := by
    funext k
    simp only [Function.comp_apply, T_single, shift_idx]
  rw [hc, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]

lemma sig_ne (hn : 1 ≤ n) (S : Finset (Fin n)) : sig S ≠ S := by
  intro h
  have key : ∀ k : Fin n, finRotate n k ∈ S ↔ ¬ ((k ∈ S) ↔ ((finRotate n k : ℕ) = 0)) := by
    intro k; rw [← mem_sig_rot, h]
  have ind : ∀ m (hm : m < n), (⟨m, hm⟩ : Fin n) ∈ S ↔ (⟨0, by omega⟩ : Fin n) ∈ S := by
    intro m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      have hk := key ⟨m, by omega⟩
      have hr := rot_val (⟨m, by omega⟩ : Fin n)
      simp only [show m + 1 < n from hm, if_true] at hr
      have he : finRotate n ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := Fin.ext hr
      rw [he] at hk
      have hne : ((⟨m + 1, hm⟩ : Fin n) : ℕ) ≠ 0 := Nat.add_one_ne_zero m
      rw [hk, ← ih (by omega)]
      tauto
  have hk := key ⟨n - 1, by omega⟩
  have hr := rot_val (⟨n - 1, by omega⟩ : Fin n)
  have hl : ¬ (n - 1 + 1 < n) := by omega
  simp only [hl, if_false] at hr
  have he : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hr
  rw [he] at hk
  rw [ind (n - 1) (by omega)] at hk
  have h00 : ((⟨0, by omega⟩ : Fin n) : ℕ) = 0 := rfl
  tauto

/-- Dual functionals detecting the wedges. -/
noncomputable def phi (S : Finset (Fin n)) : Module.Dual ℂ (⋀[ℂ]^n (V n)) :=
  pairingDual ℂ (V n) n (ιMulti ℂ n (fun k => (LinearMap.proj (idx S k) : V n →ₗ[ℂ] ℂ)))

lemma idx_eq_iff (S S' : Finset (Fin n)) (i j : Fin n) :
    idx S i = idx S' j ↔ i = j ∧ (i ∈ S ↔ j ∈ S') := by
  unfold idx
  split_ifs with h1 h2 h2 <;> simp <;> aesop

lemma phi_wedge (S S' : Finset (Fin n)) :
    phi S (wedge n S') = if S = S' then 1 else 0 := by
  rw [wedge_eq, phi, pairingDual_ιMulti_ιMulti]
  split_ifs with hS
  · subst hS
    have : (Matrix.of fun i j => (LinearMap.proj (idx S j) : V n →ₗ[ℂ] ℂ)
        (Pi.single (idx S i) 1)) = 1 := by
      ext i j
      simp only [Matrix.of_apply, LinearMap.proj_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, Pi.single_apply, if_neg]
        rw [idx_eq_iff]; tauto
    rw [this, Matrix.det_one]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S' ↔ i ∈ S) := by
      by_contra hc
      push Not at hc
      exact hS (Finset.ext fun a => (hc a).symm)
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp only [Matrix.of_apply, LinearMap.proj_apply, Pi.single_apply]
    rw [if_neg]
    rw [idx_eq_iff]
    rintro ⟨rfl, h⟩
    exact hi h.symm

lemma lin_indep : LinearIndependent ℂ (wedge n) := by
  refine LinearIndependent.of_pairwise_dual_eq_zero_one _ phi ?_ ?_
  · intro S S' h
    rw [phi_wedge, if_neg h]
  · intro S
    rw [phi_wedge, if_pos rfl]

lemma inv : ∀ w ∈ W n, map n (T n) w ∈ W n := by
  intro w hw
  have hle : W n ≤ (W n).comap (map n (T n)) := by
    unfold W
    rw [Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [map_wedge]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨sig S, rfl⟩)
  exact hle hw

end OMA.P_mo_338889

open exteriorPower OMA.S_mo_338889 OMA.P_mo_338889 in
theorem OMA.solution : type_of% @OMA.S_mo_338889.main := by
  intro n hn ξ hξ
  refine ⟨inv, ?_⟩
  have hprod : ∏ j ∈ Finset.Icc 1 n, (1 + ξ ^ j) = 0 := by
    apply Finset.prod_eq_zero (i := n) (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)
    have h1 : (ξ ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hξ.pow_eq_one]
    have h2 : ξ ^ n ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have h3 : (ξ ^ n - 1) * (ξ ^ n + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (sub_eq_zero.1 h) h2
    · rw [add_comm]; exact h
  rw [hprod]
  let b : Module.Basis (Finset (Fin n)) ℂ (W n) := Module.Basis.span (lin_indep (n := n))
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  apply Finset.sum_eq_zero
  intro S _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hb : ∀ S', (b S' : ⋀[ℂ]^n (V n)) = wedge n S' :=
    fun S' => congrArg Subtype.val (Module.Basis.span_apply _ S')
  have himg : (map n (T n)).restrict inv (b S) =
      (((Equiv.Perm.sign (finRotate n) : ℤ) : ℂ)) • b (sig S) := by
    apply Subtype.ext
    simp only [LinearMap.coe_restrict_apply, Submodule.coe_smul, hb]
    exact map_wedge S
  rw [himg, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne (sig_ne hn S).symm, smul_zero]
