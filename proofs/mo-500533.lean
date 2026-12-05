import OMAStatements.S_mo_500533
import Mathlib
open OMA.S_mo_500533 MvPolynomial
private abbrev w (i : ℕ) := i+1
private lemma hs {ι : Type*} (s : Finset ι) (f : ι → P) (k : ℕ) (hf : ∀ i ∈ s, IsWeightedHomogeneous w (f i) k) : IsWeightedHomogeneous w (∑ i ∈ s, f i) k := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [IsWeightedHomogeneous]
 | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hf a (by simp)).add (ih (fun i hi => hf i (by simp [hi])))
private lemma hc (c : ℚ) : IsWeightedHomogeneous w (C c) 0 := isWeightedHomogeneous_monomial _ _ _ (map_zero _)
private lemma hh (k : ℕ) : IsWeightedHomogeneous w (h k) k := by
 induction k using Nat.strong_induction_on with
 | h k ih =>
  cases k with
  | zero => simpa [h] using hc 1
  | succ k =>
   rw [h]
   apply (zero_add (k+1)) ▸ (hc _).mul _
   apply hs
   intro i _
   have hx := isWeightedHomogeneous_X ℚ w i.val
   have e : 0+w i.val+(k-i.val) = k+1 := by unfold w; omega
   have ht := ((hc (i.val+1)).mul hx).mul (ih (k-i.val) (by omega))
   rw [e] at ht
   exact ht
private lemma hp {ι : Type*} (s : Finset ι) (f : ι → P) (k : ι → ℕ) (hf : ∀ i ∈ s, IsWeightedHomogeneous w (f i) (k i)) : IsWeightedHomogeneous w (∏ i ∈ s, f i) (∑ i ∈ s, k i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using hc 1
 | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (hf a (by simp)).mul (ih (fun i hi => hf i (by simp [hi])))
private lemma hsch {r : ℕ} (l : Fin r → ℕ) : IsWeightedHomogeneous w (schur l) (∑ i, l i) := by
 classical
 rw [schur, Matrix.det_apply']
 apply hs
 intro σ _
 by_cases hv : ∀ i, (σ i).val ≤ l (σ i) + i.val
 · have eqn : (∑ i, (l (σ i) + i.val - (σ i).val)) = ∑ i, l i := by
    have he : (∑ i, (l (σ i) + i.val - (σ i).val + (σ i).val)) = ∑ i, (l (σ i) + i.val) := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hv i))
    simp only [Finset.sum_add_distrib, Equiv.sum_comp] at he
    omega
   have prod := hp Finset.univ (fun i => entry l (σ i) i) (fun i => l (σ i) + i.val - (σ i).val) (fun i _ => by simpa [entry,hv] using hh (l (σ i) + i.val - (σ i).val))
   rw [eqn] at prod
   simpa using (hc (↑(Equiv.Perm.sign σ) : ℤ)).mul prod
 · push Not at hv
   obtain ⟨i,hi⟩ := hv
   have hz : (∏ j, entry l (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [entry,not_le.mpr hi])
   simp [hz,IsWeightedHomogeneous]
theorem OMA.solution : type_of% @OMA.S_mo_500533.main := by
 intro r l _ n
 unfold L
 conv_rhs => rw [MvPolynomial.as_sum (schur l)]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro a ha
 rw [show Finsupp.weight (fun i : ℕ => i+1) a = ∑ i, l i from hsch l (mem_support_iff.mp ha), C_mul_monomial]
