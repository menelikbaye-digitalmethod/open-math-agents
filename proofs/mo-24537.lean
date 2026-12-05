import OMAStatements.S_mo_24537
import Mathlib
open OMA.S_mo_24537
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G] {m r : ℕ} (a : G →* (R m r ≃ₐ[ℂ] R m r))
private theorem act (g h : G) (x : R m r) : a g (a h x) = a (g*h) x := by rw [map_mul]; rfl
private theorem trfix (g : G) (p : R m r) : a g (tr a p) = tr a p := by
  simp only [tr,map_sum,act]; exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => a h p)
private theorem coefffix (g : G) (i : Fin m × Fin r) (k : ℕ) : a g ((orb a i).coeff k) = (orb a i).coeff k := by
  let f := (a g).toRingEquiv.toRingHom
  change f _ = _
  rw [← Polynomial.coeff_map]
  congr 1
  simp only [orb,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  change (∏ h : G, (Polynomial.X - Polynomial.C (a g (a h (MvPolynomial.X i))))) = _
  simp only [act]; exact Equiv.prod_comp (Equiv.mulLeft g) (fun h => Polynomial.X - Polynomial.C (a h (MvPolynomial.X i)))
private theorem reduction (i : Fin m × Fin r) : MvPolynomial.X i ^ Fintype.card G = - ∑ k ∈ Finset.range (Fintype.card G), (orb a i).coeff k * MvPolynomial.X i ^ k := by
  classical
  let P := orb a i
  have hm : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hd : P.natDegree = Fintype.card G := by simp [P,orb,Polynomial.natDegree_prod_of_monic,Polynomial.monic_X_sub_C]
  have hz : P.eval (MvPolynomial.X i) = 0 := by
    change (∏ g : G, (Polynomial.X - Polynomial.C (a g (MvPolynomial.X i)))).eval _ = 0
    rw [Polynomial.eval_prod]; apply Finset.prod_eq_zero (Finset.mem_univ (1:G)); simp
  rw [Polynomial.eval_eq_sum_range,Finset.sum_range_succ,hm.coeff_natDegree,one_mul,hd] at hz
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
private theorem trace_word (e : Fin m × Fin r → ℕ) : tr a (word e) ∈ Algebra.adjoin ℂ (gens a) := by
  classical
  generalize ht : ∑ i, e i = t
  induction t using Nat.strong_induction_on generalizing e with
  | h t ih =>
    by_cases hb : ∀ i, e i < Fintype.card G
    · exact Algebra.subset_adjoin (s := gens a) (Or.inr ⟨e,hb,rfl⟩)
    push Not at hb
    obtain ⟨i,hi⟩ := hb
    let d := e i - Fintype.card G
    let b := (∏ j ∈ Finset.univ.erase i, (MvPolynomial.X j : R m r)^e j) * MvPolynomial.X i ^ d
    have split (k : ℕ) : word (Function.update e i (d+k)) = b * MvPolynomial.X i ^ k := by
      unfold word; rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; simp only [Function.update_self,pow_add,b,mul_assoc]; congr 1; apply Finset.prod_congr rfl; intro j hj; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have he : Function.update e i (d+Fintype.card G) = e := by simp [d,Nat.sub_add_cancel hi]
    have hw := split (Fintype.card G); rw [he,reduction a i,mul_neg,Finset.mul_sum] at hw
    rw [hw,tr]; simp only [map_neg,map_sum,Finset.sum_neg_distrib]; apply neg_mem; rw [Finset.sum_comm]; apply sum_mem; intro k hk
    have hh : (∑ g : G, a g (b * ((orb a i).coeff k * MvPolynomial.X i ^ k))) = (orb a i).coeff k * tr a (word (Function.update e i (d+k))) := by
      rw [split,tr,Finset.mul_sum]; apply Finset.sum_congr rfl; intro g _; simp only [map_mul,coefffix]; ring
    rw [hh]; apply (Algebra.adjoin ℂ (gens a)).mul_mem (Algebra.subset_adjoin (s := gens a) (Or.inl ⟨i,k,Finset.mem_range.mp hk,rfl⟩)); apply ih _ _ _ rfl
    have hu (f : Fin m × Fin r → ℕ) := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
    rw [← ht,← hu (Function.update e i (d+k)),← hu e,Function.update_self]; have hsum : (∑ j ∈ Finset.univ.erase i, Function.update e i (d+k) j) = ∑ j ∈ Finset.univ.erase i, e j := Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _); rw [hsum]; dsimp [d]; have := Finset.mem_range.mp hk; omega
private theorem alltr (p : R m r) : tr a p ∈ Algebra.adjoin ℂ (gens a) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add x y hx hy => simpa [tr,map_add,Finset.sum_add_distrib] using add_mem hx hy
  | monomial s c =>
    have h : (MvPolynomial.monomial s c : R m r) = algebraMap ℂ _ c * word (fun i => s i) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]; rfl
    rw [h,tr]; simp only [map_mul,AlgEquiv.commutes,← Finset.mul_sum]; exact mul_mem (Subalgebra.algebraMap_mem _ _) (trace_word a _)
theorem OMA.solution : type_of% @OMA.S_mo_24537.main := by
  intro m r _ _ G _ _ a p
  constructor
  · intro h
    have hh := alltr a p
    simp only [tr,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hv := (Algebra.adjoin ℂ (gens a)).mul_mem ((Algebra.adjoin ℂ (gens a)).algebraMap_mem ((Fintype.card G : ℂ)⁻¹)) hh
    rw [← map_natCast (algebraMap ℂ (R m r)) (Fintype.card G),← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at hv
    exact hv
  · intro h g
    apply Algebra.adjoin_induction (s := gens a) (p := fun x _ => a g x = x) _ _ _ _ h
    · rintro x (⟨i,k,_,rfl⟩|⟨e,_,rfl⟩); exact coefffix a g i k; exact trfix a g _
    · exact (a g).commutes
    · intros; simp_all
    · intros; simp_all
