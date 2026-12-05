import OMAStatements.S_mo_208081
import Mathlib

namespace OMA.P208081

open MvPolynomial OMA.S_mo_208081

variable {k : Type} [Field k] {n : ℕ}

theorem restrict_eq_mod (j : Fin n) (f : MvPolynomial (Fin n) k) :
    restrict j f = modMonomial f (Finsupp.single j 1) := by
  have key : restrict j (modMonomial f (Finsupp.single j 1)) =
      modMonomial f (Finsupp.single j 1) := by
    unfold restrict
    have h := hom_congr_vars
      (f₁ := (bind₁ (fun i : Fin n => if i = j then 0 else (X i : MvPolynomial (Fin n) k))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := modMonomial f (Finsupp.single j 1))
      (p₂ := modMonomial f (Finsupp.single j 1)) ?_ ?_ rfl
    · simpa using h
    · ext a
      simp
    · intro i hi _
      have hij : i ≠ j := by
        intro hij
        rw [mem_vars] at hi
        obtain ⟨m, hm, him⟩ := hi
        rw [hij] at him
        rw [mem_support_iff] at hm
        have hle : Finsupp.single j 1 ≤ m := by
          rw [Finsupp.single_le_iff]
          exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp him)
        exact hm (coeff_modMonomial_of_le f hle)
      simp [bind₁_X_right, hij]
  conv_lhs => rw [← divMonomial_add_modMonomial_single f j]
  rw [restrict, map_add, map_mul, bind₁_X_right, if_pos rfl, zero_mul, zero_add]
  exact key

theorem mod_homog {u : MvPolynomial (Fin n) k} {a : ℕ} (hu : u.IsHomogeneous a) (j : Fin n) :
    (modMonomial u (Finsupp.single j 1)).IsHomogeneous a := by
  intro m hm
  by_cases h : Finsupp.single j 1 ≤ m
  · exact absurd (coeff_modMonomial_of_le u h) hm
  · rw [coeff_modMonomial_of_not_le u h] at hm
    exact hu hm

theorem div_homog {f : MvPolynomial (Fin n) k} {d : ℕ} (hf : f.IsHomogeneous d) (j : Fin n) :
    (divMonomial f (Finsupp.single j 1)).IsHomogeneous (d - 1) := by
  intro m hm
  rw [coeff_divMonomial] at hm
  have h1 := hf hm
  rw [map_add, Finsupp.weight_single] at h1
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
  omega

theorem rep_restrict {f : MvPolynomial (Fin n) k} {h : ℕ} (hf : IsRep f h) (j : Fin n) :
    IsRep (restrict j f) h := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hf
  refine ⟨fun i => restrict j (u i), fun i => restrict j (v i), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha, hua⟩ := hu i
    exact ⟨a, ha, by show (restrict j (u i)).IsHomogeneous a; rw [restrict_eq_mod]; exact mod_homog hua j⟩
  · intro i
    obtain ⟨a, ha, hva⟩ := hv i
    exact ⟨a, ha, by show (restrict j (v i)).IsHomogeneous a; rw [restrict_eq_mod]; exact mod_homog hva j⟩
  · simp only [restrict, map_sum, map_mul]

theorem rep_extend {f : MvPolynomial (Fin n) k} {d h : ℕ} (hd : 2 ≤ d) (hf : f.IsHomogeneous d)
    (j : Fin n) (hr : IsRep (restrict j f) h) : IsRep f (h + 1) := by
  obtain ⟨u, v, hu, hv, he⟩ := hr
  refine ⟨Fin.cons (X j) u, Fin.cons (divMonomial f (Finsupp.single j 1)) v, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact ⟨1, le_rfl, isHomogeneous_X (R := k) j⟩
    | succ i =>
      rw [Fin.cons_succ]
      exact hu i
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact ⟨d - 1, by omega, div_homog hf j⟩
    | succ i =>
      rw [Fin.cons_succ]
      exact hv i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← he, restrict_eq_mod]
    exact (divMonomial_add_modMonomial_single f j).symm

theorem rep_all {f : MvPolynomial (Fin n) k} {d : ℕ} (hd : 2 ≤ d) (hf : f.IsHomogeneous d) :
    IsRep f n := by
  let F : ℕ → MvPolynomial (Fin n) k :=
    fun m => bind₁ (fun i : Fin n => if (i : ℕ) < m then 0 else X i) f
  have hF0 : F 0 = f := by
    show bind₁ _ f = f
    have e : (fun i : Fin n => if (i : ℕ) < 0 then (0 : MvPolynomial (Fin n) k) else X i) = X := by
      funext i
      simp
    rw [e, bind₁_X_left]
    rfl
  have hstep : ∀ m (hm : m < n), F (m + 1) = restrict ⟨m, hm⟩ (F m) := by
    intro m hm
    have hfun : (fun i : Fin n => if (i : ℕ) < m + 1 then (0 : MvPolynomial (Fin n) k) else X i) =
        (fun i : Fin n => bind₁ (fun i' : Fin n => if i' = ⟨m, hm⟩ then 0 else (X i' : MvPolynomial (Fin n) k))
          (if (i : ℕ) < m then 0 else X i)) := by
      funext i
      by_cases h1 : (i : ℕ) < m
      · simp [h1, show (i : ℕ) < m + 1 by omega]
      · by_cases h2 : (i : ℕ) = m
        · have h3 : i = ⟨m, hm⟩ := Fin.ext h2
          simp [h1, h3]
        · have h3 : i ≠ ⟨m, hm⟩ := fun e => h2 (by rw [e])
          simp [h1, h3, show ¬ (i : ℕ) < m + 1 by omega]
    show bind₁ _ f = bind₁ _ (bind₁ _ f)
    rw [bind₁_bind₁, ← hfun]
  have hhom : ∀ m, m ≤ n → (F m).IsHomogeneous d := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hF0]
      exact hf
    | succ m ih =>
      intro hm
      rw [hstep m (by omega), restrict_eq_mod]
      exact mod_homog (ih (by omega)) _
  have hFn : F n = 0 := by
    have e : (fun i : Fin n => if (i : ℕ) < n then (0 : MvPolynomial (Fin n) k) else X i) =
        fun _ => 0 := by
      funext i
      simp [i.isLt]
    have hc : F n = C (aeval (fun _ : Fin n => (0 : k)) f) := by
      show bind₁ _ f = _
      rw [e]
      have e2 : (bind₁ (fun _ : Fin n => (0 : MvPolynomial (Fin n) k))) =
          (Algebra.ofId k (MvPolynomial (Fin n) k)).comp (aeval (fun _ : Fin n => (0 : k))) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp
      rw [e2]
      simp [MvPolynomial.algebraMap_eq]
    have hh := hhom n le_rfl
    rw [hc] at hh ⊢
    by_contra hne
    have hc0 : coeff (0 : Fin n →₀ ℕ) (C (aeval (fun _ : Fin n => (0 : k)) f) : MvPolynomial (Fin n) k) ≠ 0 := by
      rw [coeff_C, if_pos rfl]
      intro h0
      exact hne (by rw [h0, C_0])
    have h5 := hh hc0
    simp at h5
    omega
  have key : ∀ t, t ≤ n → IsRep (F (n - t)) t := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.sub_zero, hFn]
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
    | succ t ih =>
      intro ht
      have hm : n - (t + 1) < n := by omega
      have h1 : F (n - (t + 1) + 1) = restrict ⟨n - (t + 1), hm⟩ (F (n - (t + 1))) := hstep _ hm
      have h2 : n - (t + 1) + 1 = n - t := by omega
      rw [h2] at h1
      have h3 := ih (by omega)
      rw [h1] at h3
      exact rep_extend hd (hhom _ (by omega)) _ h3
  have h4 := key n le_rfl
  rwa [Nat.sub_self, hF0] at h4

end OMA.P208081

open OMA.S_mo_208081 OMA.P208081 in
theorem OMA.solution : type_of% @OMA.S_mo_208081.main := by
  intro k _ n f d hd hf j
  have hrep := rep_all hd hf
  have hne : ({h | IsRep f h} : Set ℕ).Nonempty := ⟨n, hrep⟩
  have hmem : IsRep f (schmidtRank f) := Nat.sInf_mem hne
  have hrf : (restrict j f).IsHomogeneous d := by
    rw [restrict_eq_mod]
    exact mod_homog hf j
  have hne' : ({h | IsRep (restrict j f) h} : Set ℕ).Nonempty := ⟨n, rep_all hd hrf⟩
  have hmem' : IsRep (restrict j f) (schmidtRank (restrict j f)) := Nat.sInf_mem hne'
  refine ⟨?_, ?_, ?_⟩
  · have h1 := rep_extend hd hf j hmem'
    have h2 : schmidtRank f ≤ schmidtRank (restrict j f) + 1 := Nat.sInf_le h1
    omega
  · exact Nat.sInf_le (rep_restrict hmem j)
  · exact Nat.sInf_le hrep
