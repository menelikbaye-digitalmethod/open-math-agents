import OMAStatements.S_mo_473269
import Mathlib
open OMA.S_mo_473269
open scoped BigOperators
private def polyMap (q : Polynomial ℝ) : C(ℝ,ℝ) := ⟨q.eval, q.continuous⟩
private theorem ps (q : Polynomial ℝ) (h : q.natDegree ≤ 3) : Spline 1 (polyMap q) := ⟨∅, by simp, fun _ _ _ _ => ⟨q,h, fun _ _ => rfl⟩⟩
private theorem liftP {n} {u : CM n} (hu : Net n 1 u) (q : Polynomial ℝ) (h : q.natDegree ≤ 3) : Net n 1 ((polyMap q).comp u) := by simpa using Net.node (k := 1) (fun _ => u) (fun _ => polyMap q) (fun _ => hu) (fun _ => ps q h)
private theorem plusN {n} {u v : CM n} (hu : Net n 1 u) (hv : Net n 1 v) : Net n 1 (u+v) := by
  have hh := Net.node (k := 2) ![u,v] (fun _ => polyMap Polynomial.X) (by intro j; fin_cases j <;> assumption) (fun _ => ps _ (by simp))
  convert hh using 1
  ext x
  simp [Fin.sum_univ_two, polyMap]
private theorem negN {n} {u : CM n} (hu : Net n 1 u) : Net n 1 (-u) := by
  convert liftP hu (-Polynomial.X) (by simp) using 1
  ext; simp [polyMap]
private theorem sqN {n} {u : CM n} (hu : Net n 1 u) : Net n 1 (u*u) := by
  convert liftP hu (Polynomial.X^2) (by simp) using 1
  ext; simp [polyMap,pow_two]
private theorem mulN {n} {u v : CM n} (hu : Net n 1 u) (hv : Net n 1 v) : Net n 1 (u*v) := by
  have h := plusN (plusN (sqN (plusN hu hv)) (negN (sqN hu))) (negN (sqN hv))
  convert liftP h (Polynomial.C (1/2) * Polynomial.X) (by compute_degree; norm_num) using 1
  ext; simp [polyMap]; ring
private theorem constN {n} (i : Fin n) (r : ℝ) : Net n 1 (algebraMap ℝ (CM n) r) := by
  convert liftP (Net.input (G := 1) i) (Polynomial.C r) (by simp) using 1
  ext; simp [polyMap]
private def alg {n} (i : Fin n) : Subalgebra ℝ (CM n) where
  carrier := {u | Net n 1 u}
  add_mem' := plusN
  mul_mem' := mulN
  one_mem' := by simpa using constN i 1
  zero_mem' := by simpa using constN i 0
  algebraMap_mem' := constN i
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473269.main) := by
  rintro ⟨n,hn,f,hf,z,hz,c,hc,H⟩
  have hn1 := hn (Nat.zero_lt_one)
  let i : Fin (n 1) := ⟨0,by omega⟩
  have sep : (alg i).SeparatesPoints := by
    intro x y h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    let a : CM (n 1) := ⟨fun x => (x j : ℝ), by fun_prop⟩
    refine ⟨a, ⟨a, Net.input j, rfl⟩, ?_⟩
    exact fun e => hj (Subtype.ext e)
  have cl := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints (alg i) sep
  let F := restrictMap (f 1) (hf 1).continuous
  have mem : F ∈ (alg i).topologicalClosure := by rw [cl]; trivial
  obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp mem c hc
  have bad := H 1 1 (by decide) v hv
  simp at bad
  exact (not_lt_of_ge bad.le) hd
