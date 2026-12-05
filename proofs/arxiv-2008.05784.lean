import OMAStatements.S_arxiv_2008_05784
import Mathlib

open OMA.S_arxiv_2008_05784 Set Filter Topology
namespace MatrixUncertainty

abbrev U := Set.Ioo (0 : ℝ) 1

-- On a fixed integer assignment, a finite linear system admits a small
-- extrapolation between any two lifts with the same tight inequalities.
theorem obstruction {E : Type} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (p : U → E) (hp : ∀ u, p u ∈ S)
    (hsep : ∀ u v : U, u ≠ v → ∀ t : ℝ, 0 < t → p u + t • (p u - p v) ∉ S) :
    ¬ HasMILP S := by
  classical
  rintro ⟨a,b,m,L,A,B,c,h⟩
  choose y z hw using fun u => (h (p u)).mp (hp u)
  let value (u : U) (i : Fin m) := L i (p u) + A i (y u) + B i (fun j => (z u j : ℝ))
  let key (u : U) := (z u, Finset.univ.filter (fun i => value u i = c i))
  haveI : Uncountable U := ⟨fun hc => (by norm_num : ¬ (1 : ℝ) ≤ 0)
    (Cardinal.Real.Ioo_countable_iff.mp (Set.countable_coe_iff.mp hc))⟩
  have hn := not_injective_uncountable_countable key
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨u,v,hpair⟩ := hn
  obtain ⟨hk,hne⟩ := hpair
  have hz : z u = z v := congrArg Prod.fst hk
  have htight (i : Fin m) : value u i = c i ↔ value v i = c i := by
    have hsets := congrArg Prod.snd hk
    have hm := congrArg (fun s : Finset (Fin m) => i ∈ s) hsets
    simpa [key] using (Iff.of_eq hm)
  have rows (i : Fin m) : ∀ᶠ t : ℝ in 𝓝 0,
      value u i + t * (value u i - value v i) ≤ c i := by
    by_cases e : value u i = c i
    · simp [e, (htight i).mp e]
    · have hs : value u i < c i := lt_of_le_of_ne (hw u i) e
      have hc : Continuous (fun t : ℝ => value u i + t * (value u i - value v i)) := by fun_prop
      exact (hc.continuousAt.eventually_lt continuousAt_const (by simpa using hs)).mono
        (fun _ hh => hh.le)
  have hall := Filter.eventually_all.mpr rows
  obtain ⟨t,ht,hpos⟩ := (Filter.frequently_iff.mp (frequently_gt_nhds (0 : ℝ)) hall)
  apply hsep u v hne t hpos
  apply (h _).mpr
  refine ⟨y u + t • (y u - y v), z u, fun i => ?_⟩
  have hi := ht i
  dsimp [value] at hi
  rw [← hz] at hi
  simp only [map_add, map_smul, map_sub, smul_eq_mul]
  linarith

def nominal : Mat 3 := fun i j => if i = 2 ∧ j = 1 then 1 else 0
def perturb : Fin 1 → Mat 3 := fun _ i j => if i = 2 ∧ j = 0 then 1 else 0
def cost : Vec 3 := ![0,0,-3]
def boundary (u : ℝ) : Policy 3 1 := (![3-2*u,3+u^2,0], fun i _ => (![1,-3,0] : Vec 3) i)
abbrev feasible := policies nominal perturb cost 0

theorem feasible_boundary (u : U) : boundary u ∈ feasible := by
  refine ⟨by simp, ?_⟩
  intro ξ hx
  dsimp only
  intro i
  have h := abs_le.mp (hx 0)
  have hu₁ := u.property.1
  have hu₂ := u.property.2
  fin_cases i <;> simp [nominal, perturb, cost, boundary, Fin.sum_univ_succ]
  all_goals nlinarith [sq_nonneg ((ξ 0) - (u : ℝ)),sq_nonneg (u : ℝ)]

theorem separates (u v : U) (hne : u ≠ v) (t : ℝ) (ht : 0 < t) :
    boundary u + t • (boundary u - boundary v) ∉ feasible := by
  intro h
  have hu₁ := u.property.1
  have hu₂ := u.property.2
  have hh := (h.2 (fun _ => (u : ℝ)) (by intro; rw [abs_of_pos hu₁]; exact hu₂.le) 2).2.1
  simp [boundary, nominal, perturb, cost, Fin.sum_univ_succ,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hh
  have hv : (u : ℝ) ≠ (v : ℝ) := fun he => hne (Subtype.ext he)
  nlinarith [mul_pos ht (sq_pos_of_ne_zero (sub_ne_zero.mpr hv))]

theorem both : ¬ feasible.Subsingleton ∧ ¬ HasMILP feasible := by
  refine ⟨?_,obstruction (fun u => boundary u) feasible_boundary separates⟩
  intro hs
  let u : U := ⟨1/4,by norm_num,by norm_num⟩
  let v : U := ⟨3/4,by norm_num,by norm_num⟩
  have h := congrArg (fun p : Policy 3 1 => p.1 0) (hs (feasible_boundary u) (feasible_boundary v))
  norm_num [boundary,u,v] at h

end MatrixUncertainty

open MatrixUncertainty
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2008_05784.main) := by
  intro h
  have hneg : ∃ x : Vec 3, (∑ i, x i * ∑ j, nominal i j * x j) < 0 := by
    use ![0,1,-1]
    norm_num [nominal,Fin.sum_univ_succ,show (1 : Fin 3) ≠ 2 by decide,show (2 : Fin 3) ≠ 1 by decide] <;> change (-1 : ℝ) < 0 <;> norm_num
  exact both.2 (h 3 1 (by decide) (by decide) nominal perturb cost 0 (by decide) hneg).2
