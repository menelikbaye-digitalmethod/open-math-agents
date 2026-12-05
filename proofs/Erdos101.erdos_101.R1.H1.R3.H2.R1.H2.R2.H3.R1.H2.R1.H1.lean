import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1

/-!
# Detecting a low-degree curve from dependent evaluation samples

Point evaluations are linear forms on the real bivariate polynomials of
degree at most d. An independent prefix of fewer than dim V forms has a
nonzero common kernel vector. Any next evaluation that makes the tuple
dependent annihilates this vector. Counting the first dependent position
gives the singular-sample bound.

The ambient pencil problem is the Open Math Agents reduction in PR 59532.
For the evaluation description of multivariate interpolation see Gasca and
Sauer, *Polynomial interpolation in several variables*, Adv. Comput. Math.
12 (2000), doi:10.1023/A:1018981505752.
-/

section
open Finset
open scoped Classical

namespace OMA.TupleCount

theorem bad_tuple_count {I : Type*} [Fintype I]
    (Q : ∀ n : ℕ, (Fin n → I) → Prop) (m B : ℕ) (hm : 0 < m)
    (empty : ∀ t : Fin 0 → I, ¬ Q 0 t)
    (extensions : ∀ n < m, ∀ t : Fin n → I, ¬ Q n t →
      (univ.filter (fun a : I => Q (n+1) (Fin.cons a t))).card ≤ B) :
    (univ.filter (Q m)).card ≤ m * B * (Fintype.card I)^(m-1) := by
  classical
  let C (n : ℕ) := (univ.filter (Q n)).card
  let d := Fintype.card I
  have step (n : ℕ) (hn : n < m) : C (n+1) ≤ C n * d + d^n * B := by
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    let F := fun t : Fin n → I => (univ.filter (fun a : I => Q (n+1) (Fin.cons a t))).card
    have decomposition : C (n+1) = ∑ t, F t := by
      change (univ.filter (Q (n+1))).card = _
      rw [Finset.card_filter, ← e.sum_comp (fun t => if Q (n+1) t then 1 else 0)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [F, Finset.card_filter]
      rfl
    have bound : ∀ t, F t ≤ (if Q n t then 1 else 0) * d + B := by
      intro t
      by_cases ht : Q n t
      · have card := card_filter_le univ (fun a : I => Q (n+1) (Fin.cons a t))
        have cap : F t ≤ d := by simpa [F,d] using card
        simpa [ht] using cap.trans (Nat.le_add_right d B)
      · simpa [ht,F] using extensions n hn t ht
    rw [decomposition]
    calc
      _ ≤ ∑ t, ((if Q n t then 1 else 0) * d + B) := sum_le_sum (fun t _ => bound t)
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← Finset.card_filter]
        simp [C,d]
  have zero : C 0 = 0 := by
    simp [C,empty]
  have all (k : ℕ) : k + 1 ≤ m → C (k+1) ≤ (k+1) * B * d^k := by
    induction k with
    | zero =>
      intro _
      simpa [zero] using step 0 hm
    | succ k ih =>
      intro h
      calc
        C (k+1+1) ≤ C (k+1)*d + d^(k+1)*B := step (k+1) (by omega)
        _ ≤ ((k+1)*B*d^k)*d + d^(k+1)*B :=
          Nat.add_le_add_right (Nat.mul_le_mul_right d (ih (by omega))) _
        _ = _ := by rw [pow_succ]; ring
  have h := all (m-1) (by omega)
  simpa only [Nat.sub_add_cancel hm] using h

end OMA.TupleCount
end

section
namespace CurveSampling
open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

noncomputable def zeros (ev : I → Module.Dual ℝ V) (v : V) : Finset I :=
  univ.filter fun x => ev x v=0

def bad (ev : I → Module.Dual ℝ V) (n : ℕ) (t : Fin n → I) : Prop :=
  ¬LinearIndependent ℝ (ev ∘ t)

theorem extensions {ev : I → Module.Dual ℝ V} {n : ℕ} {t : Fin n → I}
    (short : n < Module.finrank ℝ V) (good : ¬bad ev n t) :
    ∃v : V,v≠0 ∧ (univ.filter (fun x:I=>bad ev (n+1) (Fin.cons x t))) ⊆ zeros ev v := by
  classical
  let L : V →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (fun j=>ev (t j))
  have hdim : Module.finrank ℝ (Fin n→ℝ) < Module.finrank ℝ V := by simpa using short
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) hdim)
  have zero : ∀j,ev (t j) v=0 := fun j => congrFun ((LinearMap.mem_ker.mp hv) : L v=0) j
  refine ⟨v,nz,?_⟩
  intro x hx
  have sg := (mem_filter.mp hx).2
  have indep : LinearIndependent ℝ (ev ∘ t) := not_not.mp good
  have inside : ev x∈Submodule.span ℝ (Set.range (ev ∘ t)) := by
    by_contra outside
    exact sg (by rw [Fin.comp_cons]; exact linearIndependent_finCons.mpr ⟨indep,outside⟩)
  let H : Submodule ℝ (Module.Dual ℝ V) := (Module.Dual.eval ℝ V v).ker
  have sub : Submodule.span ℝ (Set.range (ev ∘ t)) ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact zero j
  exact mem_filter.mpr ⟨mem_univ _,sub inside⟩

omit [FiniteDimensional ℝ V] in
theorem best_zero_set (ev : I → Module.Dual ℝ V) (pos : 0 < Module.finrank ℝ V) :
    ∃v : V,v≠0 ∧ ∀u : V,u≠0 → (zeros ev u).card ≤ (zeros ev v).card := by
  classical
  let scores := (range (Fintype.card I+1)).filter (fun n=>∃v:V,v≠0 ∧ (zeros ev v).card=n)
  have eligible (u:V) (nu:u≠0) : (zeros ev u).card∈scores := by
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),u,nu,rfl⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos pos
  obtain ⟨u,nu⟩ := exists_ne (0:V)
  have sn : scores.Nonempty := ⟨_,eligible _ nu⟩
  obtain ⟨v,nv,e⟩ := (mem_filter.mp (scores.max'_mem sn)).2
  exact ⟨v,nv,fun u nu=>e ▸ scores.le_max' _ (eligible u nu)⟩

end CurveSampling
end

section
namespace PlaneSampling

open Finset MvPolynomial
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev Space (d : ℕ) := restrictTotalDegree (Fin 2) ℝ d

private theorem total_exponent (s : Fin 2 →₀ ℕ) :
    (s.sum fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]

private theorem monomial_count (d : ℕ) :
    (∑ k ∈ range (d+1), (k+1)) = (d+2).choose 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (d+2) 1, Nat.choose_one_right]
    change (d+2).choose 2 + (d+1+1) = d+2 + (d+2).choose 2
    omega

/-- The dimension equals the number of monomials x^i y^j with i+j ≤ d. -/
theorem finrank (d : ℕ) : Module.finrank ℝ (Space d) = (d+2).choose 2 := by
  let M := {s : Fin 2 →₀ ℕ | (s.sum fun _ e => e) ≤ d}
  let exps (x y : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![x,y]
  have zero_at (x y : ℕ) : exps x y 0 = x := by simp [exps]
  have one_at (x y : ℕ) : exps x y 1 = y := by simp [exps]
  let pick (s : M) : (k : Fin (d+1)) × Fin (k.val+1) :=
    ⟨⟨s.val 0+s.val 1, by have h := s.property; change (s.val.sum fun _ e => e) ≤ d at h;
                          rw [total_exponent] at h; omega⟩,
     ⟨s.val 0, by dsimp; omega⟩⟩
  let unpack (t : (k : Fin (d+1)) × Fin (k.val+1)) : M :=
    ⟨exps t.2.val (t.1.val-t.2.val), by
      change ((exps _ _).sum fun _ e => e) ≤ d
      rw [total_exponent,zero_at,one_at]
      have h₁ := t.1.isLt
      have h₂ := t.2.isLt
      omega⟩
  let e : M ≃ ((k : Fin (d+1)) × Fin (k.val+1)) :=
    { toFun := pick, invFun := unpack
      left_inv := by
        intro s
        apply Subtype.ext
        ext i
        fin_cases i
        · exact zero_at _ _
        · change exps _ _ 1 = s.val 1
          rw [one_at]
          dsimp [pick]
          omega
      right_inv := by
        rintro ⟨k,j⟩
        have first : (pick (unpack ⟨k,j⟩)).1.val = k.val := by
          change exps j.val (k.val-j.val) 0 + exps j.val (k.val-j.val) 1 = k.val
          rw [zero_at,one_at]
          have h := j.isLt
          omega
        apply Sigma.ext (Fin.ext first)
        exact (Fin.heq_ext_iff (congrArg (·+1) first)).mpr (zero_at _ _) }
  let b := (basisRestrictSupport ℝ M).reindex e
  change Module.finrank ℝ (restrictSupport ℝ M) = _
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => k+1)]
  exact monomial_count d

/-- Point evaluation restricted to polynomials of total degree at most d. -/
noncomputable def row (d : ℕ) (p : Plane) : Space d →ₗ[ℝ] ℝ :=
  ((aeval (R := ℝ) (fun i => p i)).toLinearMap).comp (restrictTotalDegree (Fin 2) ℝ d).subtype

theorem row_apply (d : ℕ) (p : Plane) (v : Space d) :
    row d p v = eval (fun i => p i) v.val := rfl

/-- A nonzero kernel witness gives the same zero set in W as its polynomial. -/
theorem polynomial_of_row {d : ℕ} (W : Finset Plane) (v : Space d) (ne : v ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      W.filter (fun p => eval (fun i => p i) F = 0) = W.filter (fun p => row d p v = 0) := by
  exact ⟨v.val, fun h => ne (Subtype.ext h), (mem_restrictTotalDegree _ _ _).mp v.property, rfl⟩

end PlaneSampling
end

section
namespace CurveSampling
open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem singular_upper (ev : I → Module.Dual ℝ V) {m : ℕ}
    (positive : 0 < m) (size : m ≤ Module.finrank ℝ V) :
    ∃v:V,v≠0 ∧ (univ.filter (bad ev m)).card ≤ m*(zeros ev v).card*(Fintype.card I)^(m-1) := by
  obtain ⟨v,nz,best⟩ := best_zero_set ev (positive.trans_le size)
  refine ⟨v,nz,OMA.TupleCount.bad_tuple_count (bad ev) m _ positive ?_ ?_⟩
  · intro t
    exact fun h => h (linearIndependent_empty_type)
  · intro n small t good
    obtain ⟨u,nu,sub⟩ := extensions (small.trans_le size) good
    exact (card_le_card sub).trans (best _ nu)

end CurveSampling
end

section
namespace CurveSampling
open Finset MvPolynomial PlaneSampling
open scoped Classical

abbrev sampleSize (d : ℕ) := (d+2).choose 2

noncomputable def singularSamples (W : Finset Plane) (d : ℕ) : Finset (Fin (sampleSize d) → W) :=
  univ.filter (bad (fun x:W=>row d x.val) (sampleSize d))

theorem plane_upper (W : Finset Plane) (d : ℕ) :
    ∃F : MvPolynomial (Fin 2) ℝ, F≠0 ∧ F.totalDegree≤d ∧
      (singularSamples W d).card ≤ sampleSize d * (W.filter (fun p=>eval (fun i=>p i) F=0)).card *
        W.card^(sampleSize d-1) := by
  have pos : 0 < sampleSize d := Nat.choose_pos (by omega)
  have : FiniteDimensional ℝ (Space d) := Module.finite_of_finrank_pos (by rw [finrank]; exact pos)
  obtain ⟨v,nz,upper⟩ := singular_upper (fun x:W=>row d x.val) pos (finrank d).symm.le
  obtain ⟨F,ne,deg,cut⟩ := polynomial_of_row W v nz
  have sz : (zeros (fun x:W=>row d x.val) v).card = (W.filter (fun p=>eval (fun i=>p i) F=0)).card := by
    rw [cut]
    change (W.attach.filter (fun x:W=>row d x.val v=0)).card = _
    rw [filter_attach (fun p=>row d p v=0),card_map,card_attach]
  rw [sz,Fintype.card_coe] at upper
  exact ⟨F,ne,deg,upper⟩

theorem plane_fraction (W : Finset Plane) (d : ℕ) {δ : ℝ} (nonempty : W.Nonempty)
    (many : δ*(W.card:ℝ)^sampleSize d ≤ ((singularSamples W d).card:ℝ)) :
    ∃F : MvPolynomial (Fin 2) ℝ, F≠0 ∧ F.totalDegree≤d ∧
      δ*(W.card:ℝ)/(sampleSize d:ℝ) ≤ ((W.filter (fun p=>eval (fun i=>p i) F=0)).card:ℝ) := by
  obtain ⟨F,ne,deg,upper⟩ := plane_upper W d
  refine ⟨F,ne,deg,?_⟩
  let m := sampleSize d
  let Z := (W.filter (fun p=>eval (fun i=>p i) F=0)).card
  have pos : 0 < m := Nat.choose_pos (by omega)
  have mreal : (0:ℝ) < m := by exact_mod_cast pos
  have wreal : (0:ℝ) < W.card := by exact_mod_cast card_pos.mpr nonempty
  have bound : δ*(W.card:ℝ)^m ≤ ((m:ℝ)*Z)*(W.card:ℝ)^(m-1) := by
    exact many.trans (by exact_mod_cast upper)
  have sub : m-1+1=m := by omega
  have power : (W.card:ℝ)^m = (W.card:ℝ)^(m-1)*(W.card:ℝ) := by rw [←pow_succ,sub]
  rw [power] at bound
  have canceled : δ*(W.card:ℝ) ≤ (m:ℝ)*Z := by
    apply (mul_le_mul_iff_left₀ (pow_pos wreal (m-1))).mp
    calc
      (δ*W.card)*(W.card:ℝ)^(m-1) = δ*((W.card:ℝ)^(m-1)*W.card) := by ring
      _ ≤ _ := bound
  exact (div_le_iff₀ mreal).mpr (by simpa [mul_comm] using canceled)

end CurveSampling
end

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  classical
  intro d U δ _ nonempty
  dsimp only
  intro many
  apply CurveSampling.plane_fraction U d nonempty
  apply many.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro t ht
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  exact (Finset.mem_filter.mp ht).2
