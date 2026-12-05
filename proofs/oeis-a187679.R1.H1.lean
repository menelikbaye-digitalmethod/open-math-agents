import OMAReductions.R_oeis_a187679_R1
import Mathlib
namespace OMA.Grid
private def Good (n k : ℕ) := ∃ p : ℕ → ℝ × ℝ, p k = (0,-1) ∧ ∀ i j : ℕ, i < n → j < n → ∃ t < k, ((i:ℝ),(j:ℝ)) ∈ segment ℝ (p t) (p (t+1))
private def baseP : ℕ → ℝ × ℝ
| 0 => (2,2)
| 1 => (0,0)
| 2 => (3,0)
| 3 => (0,3)
| _ => (0,-1)
private theorem base : Good 3 4 := by
  refine ⟨baseP,rfl,?_⟩
  intro i j hi hj
  interval_cases i <;> interval_cases j <;>
    solve | (refine ⟨0,by decide,1,0,?_⟩; norm_num [baseP,Prod.ext_iff]) | (refine ⟨0,by decide,1/2,1/2,?_⟩; norm_num [baseP,Prod.ext_iff]) | (refine ⟨1,by decide,1,0,?_⟩; norm_num [baseP,Prod.ext_iff]) | (refine ⟨1,by decide,2/3,1/3,?_⟩; norm_num [baseP,Prod.ext_iff]) | (refine ⟨1,by decide,1/3,2/3,?_⟩; norm_num [baseP,Prod.ext_iff]) | (refine ⟨2,by decide,1/3,2/3,?_⟩; norm_num [baseP,Prod.ext_iff]) | (refine ⟨2,by decide,2/3,1/3,?_⟩; norm_num [baseP,Prod.ext_iff]) | (refine ⟨3,by decide,1/2,1/2,?_⟩; norm_num [baseP,Prod.ext_iff]) | (refine ⟨3,by decide,3/4,1/4,?_⟩; norm_num [baseP,Prod.ext_iff])
private def flipP (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (n-p.1,n-1-p.2)
private theorem flipmem (n : ℕ) {x y z : ℝ × ℝ} (h : z ∈ segment ℝ x y) : flipP n z ∈ segment ℝ (flipP n x) (flipP n y) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := h
  refine ⟨a,b,ha,hb,hab,?_⟩
  ext <;> simp [flipP] <;> nlinarith
private theorem step {n k : ℕ} (hn : 3 ≤ n) (h : Good n k) : Good (n+1) (k+2) := by
  obtain ⟨p,hp,hcov⟩ := h
  let q (t : ℕ) : ℝ × ℝ := if t ≤ k then flipP n (p t) else if t = k+1 then (0,n) else (0,-1)
  have q0 : q k = ((n:ℝ),(n:ℝ)) := by simp [q,hp,flipP]
  have q1 : q (k+1) = (0,(n:ℝ)) := by simp [q]
  have q2 : q (k+2) = (0,-1) := by simp [q]
  refine ⟨q,q2,?_⟩
  intro i j hi hj
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  by_cases hrow : j = n
  · subst j
    refine ⟨k,by omega,?_⟩
    rw [q0,q1]
    refine ⟨i/n,1-i/n,by positivity,by rw [sub_nonneg,div_le_one hn']; exact hi',by ring,?_⟩
    ext <;> simp <;> field_simp <;> ring
  by_cases hcol : i = 0
  · subst i
    refine ⟨k+1,by omega,?_⟩
    rw [q1,q2]
    refine ⟨(j+1)/(n+1), (n-j)/(n+1), by positivity,div_nonneg (sub_nonneg.mpr hj') (by positivity),?_,?_⟩
    · field_simp; ring
    · ext <;> simp <;> field_simp <;> ring
  obtain ⟨t,ht,hm⟩ := hcov (n-i) (n-1-j) (by omega) (by omega)
  refine ⟨t,by omega,?_⟩
  simp only [q,if_pos (by omega : t ≤ k),if_pos (by omega : t+1 ≤ k)]
  have H := flipmem n hm
  convert H using 2 <;> simp [flipP,Nat.cast_sub (by omega : i ≤ n),Nat.cast_sub (by omega : j ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n)]
private theorem allgood (n : ℕ) (hn : 3 ≤ n) : Good n (2*n-2) := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih => convert step hn ih using 1 <;> omega
end OMA.Grid
theorem OMA.solution : OMA.R_oeis_a187679_R1.H1 := by
  intro n hn
  obtain ⟨p,_,h⟩ := OMA.Grid.allgood n hn
  refine ⟨fun t => p t.val,?_⟩
  intro i j
  obtain ⟨t,ht,hm⟩ := h i j i.isLt j.isLt
  exact ⟨⟨t,ht⟩,hm⟩
