import OMAStatements.S_mo_511219
import Mathlib

/-! Shells in the associahedron rooted at the fan or at a triangulation one flip away.
Source: Sudharsan Rajendiran, https://mathoverflow.net/questions/511219 .
The spoke statistic gives every distance in the fan, while the degree at the
vertex cut off by an ear determines the correction after a single flip. -/

namespace NearShell
open OMA.S_mo_511219

private theorem map_le {n} (f : (assoc n) ≃g (assoc n)) {u v : Tri n}
    (h : (assoc n).Reachable u v) : (assoc n).dist (f u) (f v) ≤ (assoc n).dist u v := by
  obtain ⟨w,hw⟩ := h.exists_walk_length_eq_dist
  simpa [hw] using (assoc n).dist_le (w.map f.toHom)

theorem invariant {n} (f : (assoc n) ≃g (assoc n)) (u : Tri n) (k : ℕ) :
    s n (f u) k = s n u k := by
  have same (v : Tri n) (h : (assoc n).Reachable u v) :
      (assoc n).dist (f u) (f v) = (assoc n).dist u v := by
    apply le_antisymm (map_le f h)
    simpa using map_le f.symm (h.map f.toHom)
  symm
  apply Set.ncard_congr (fun a _ => f a)
  · intro a ha
    exact ⟨ha.1.map f.toHom, (same a ha.1).trans ha.2⟩
  · intro a b _ _ h
    exact f.injective h
  · intro b hb
    have h : (assoc n).Reachable u (f.symm b) := by simpa using hb.1.map f.symm.toHom
    refine ⟨f.symm b, ⟨h, ?_⟩,f.apply_symm_apply b⟩
    rw [←same _ h]
    simpa using hb.2
end NearShell


namespace OMA.R_mo_511219_R1
open OMA.S_mo_511219
open scoped Classical

/-- Static classes for the shells around the fan and each of its one-flip neighbors. -/
def H1 : Prop := ∀ (n : ℕ) [NeZero n], 3 ≤ n →
  let raw (U : Tri n) := (U.val.filter (fun d => d.1.val ≠ 0)).card
  let L (j : Fin n) (U : Tri n) : ℤ :=
    (raw U : ℤ) + 1 - ((if (0,j) ∈ U.val then 0 else
      2 - (U.val.filter (fun d => d.1 = j ∨ d.2 = j)).card : ℕ) : ℤ)
  let A (k : ℕ) := Set.ncard {U : Tri n | raw U = k}
  let B (j : Fin n) (k : ℕ) := Set.ncard {U : Tri n | L j U = (k : ℤ)}
  let Fset := Finset.univ.filter (fun d : Fin n × Fin n => IsDiag n d ∧ d.1.val = 0)
  (∀ T : Tri n, T.val = Fset → ∀ k, s n T k = A k) ∧
  ∀ (T : Tri n) (j l r : Fin n), l.val+1 = j.val → j.val+1 = r.val →
    IsDiag n (0,j) → T.val = insert (l,r) (Fset.erase (0,j)) →
    ∀ k, s n T k = B j k


/-- Enumerate the classes of triangulations without computing graph distances. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], 3 ≤ n →
  let raw (U : Tri n) := (U.val.filter (fun d => d.1.val ≠ 0)).card
  let L (j : Fin n) (U : Tri n) : ℤ :=
    (raw U : ℤ) + 1 - ((if (0,j) ∈ U.val then 0 else
      2 - (U.val.filter (fun d => d.1 = j ∨ d.2 = j)).card : ℕ) : ℤ)
  let A (k : ℕ) := Set.ncard {U : Tri n | raw U = k}
  let B (j : Fin n) (k : ℕ) := Set.ncard {U : Tri n | L j U = (k : ℤ)}
  let F (v k : ℕ) : ℤ :=
    if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
      (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0
  let shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0
  let P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)
  let N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
    2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k
  (∀ k, (A k : ℤ) = F n k) ∧
  ∀ (j : Fin n), IsDiag n (0,j) → ∀ k, (B j k : ℤ) = N n j.val k


/-- Coefficient inequalities for the ballot triangle and the ear correction. -/
def H3 : Prop :=
  let F (v k : ℕ) : ℤ :=
    if v ≤ 2 then (if k = 0 then 1 else 0) else if k ≤ v-3 then
      (((v-2-k) * (v-3+k).choose k / (v-2) : ℕ) : ℤ) else 0
  let shift (a : ℕ → ℤ) (i k : ℕ) := if i ≤ k then a (k-i) else 0
  let P (v j k : ℕ) := ∑ i ∈ Finset.range (k+1), F j i * F (v-j) (k-i)
  let N (v j k : ℕ) := shift (F v) 1 k + F (v-1) k + shift (F (v-1)) 1 k -
    2 * shift (F (v-1)) 2 k - shift (P v j) 1 k + shift (P v j) 2 k
  ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 1 ≤ k →
    F n (k-1) * F n (k+1) ≤ F n k ^ 2 ∧
      ∀ j : ℕ, 2 ≤ j → j+2 ≤ n → N n j (k-1) * N n j (k+1) ≤ N n j k ^ 2


/-- Residual roots outside the graph-symmetry orbits of these families. -/
def H4 : Prop := ∀ (n : ℕ) [NeZero n], 3 ≤ n →
  let Fset := Finset.univ.filter (fun d : Fin n × Fin n => IsDiag n d ∧ d.1.val = 0)
  let fam (X : Tri n) := X.val = Fset ∨ ∃ j l r : Fin n,
    l.val+1 = j.val ∧ j.val+1 = r.val ∧ IsDiag n (0,j) ∧
    X.val = insert (l,r) (Fset.erase (0,j))
  ∀ T : Tri n, (∀ (X : Tri n) (f : (assoc n) ≃g (assoc n)), fam X → f X ≠ T) →
    ∀ k : ℕ, 1 ≤ k → s n T (k-1) * s n T (k+1) ≤ s n T k ^ 2


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_511219.main := by
  classical
  intro geometry counting bounds remaining n hn T k hk
  let : NeZero n := ⟨by omega⟩
  let Fset := Finset.univ.filter (fun d : Fin n × Fin n => IsDiag n d ∧ d.1.val = 0)
  let fam (X : Tri n) := X.val = Fset ∨ ∃ j l r : Fin n,
    l.val+1 = j.val ∧ j.val+1 = r.val ∧ IsDiag n (0,j) ∧
    X.val = insert (l,r) (Fset.erase (0,j))
  by_cases ex : ∀ (X : Tri n) (f : (assoc n) ≃g (assoc n)), fam X → f X ≠ T
  · exact remaining n hn T ex k hk
  push Not at ex
  obtain ⟨X,f,mem,rfl⟩ := ex
  simp only [NearShell.invariant]
  obtain ⟨af,an⟩ := geometry n hn
  obtain ⟨bf,bn⟩ := counting n hn
  obtain ⟨cf,cn⟩ := bounds n hn k hk
  rcases mem with root | ⟨j,l,r,hl,hr,v,root⟩
  · have eq (u : ℕ) := (congrArg (fun z : ℕ => (z:ℤ)) (af X root u)).trans (bf u)
    rw [←eq,←eq,←eq] at cf
    exact_mod_cast cf
  · have eq (u : ℕ) := (congrArg (fun z : ℕ => (z:ℤ)) (an X j l r hl hr v root u)).trans (bn j v u)
    have hj : 2 ≤ j.val := v.1
    have hj' : j.val+2 ≤ n := by have := v.2; simp only [Fin.val_zero,true_and] at this; omega
    have c := cn j hj hj'
    rw [←eq,←eq,←eq] at c
    exact_mod_cast c


end OMA.R_mo_511219_R1
