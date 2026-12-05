import OMAStatements.S_oeis_a288249
-- Credit: @minimumnz
/-!
A unit-determinant insertion preserves signed double area plus the number
of edges. The seven-edge seed is the optimal six-vertex frame after its
mandatory first triangle at (4,4) in one-based coordinates.
-/
namespace OMA.R_oeis_a288249_R1
open OMA.S_oeis_a288249

/-- The upper area bound for individual valid polygons (a written proof and
finite determinant classification are linked in the submission). -/
def H1 : Prop := ∀ n : ℕ, 22 < n → ∀ x y, Valid n x y →
  (area2 n x y : ℤ) ≤ 2*(n:ℤ)^2-9*((n:ℤ)-1)

/-- A uniform filling of the extremal frame by lattice triangles of area one half.
The cuts must end at a valid permutation polygon. -/
def H2 : Prop :=
  let wedge (p q : ℤ × ℤ) := p.1*q.2-q.1*p.2
  let cut (l l' : List ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
    ∃ pre post p q r, l=pre++[(p,q)]++post ∧
      l'=pre++[(p,r),(r,q)]++post ∧ wedge p q-wedge p r-wedge r q=1
  ∀ n : ℕ, 22 < n →
    let k : ℤ := n
    let v₀ : ℤ × ℤ := (2,3)
    let v₁ : ℤ × ℤ := (4,4)
    let v₂ : ℤ × ℤ := (3,2)
    let v₃ : ℤ × ℤ := (k-1,1)
    let v₄ : ℤ × ℤ := (k,k-2)
    let v₅ : ℤ × ℤ := (k-2,k)
    let v₆ : ℤ × ℤ := (1,k-1)
    let seed := [(v₀,v₁),(v₁,v₂),(v₂,v₃),(v₃,v₄),(v₄,v₅),(v₅,v₆),(v₆,v₀)]
    ∃ x y : ℕ → ℕ, Valid n x y ∧
      let v (i : ℕ) : ℤ × ℤ := (x i,y i)
      let edges := (List.range n).map fun i => (v i, v ((i+1)%n))
      Relation.ReflTransGen cut seed edges
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288249.main := by
  intro hu hf n hn
  classical
  let wedge (p q : ℤ × ℤ) := p.1*q.2-q.1*p.2
  let cut (l l' : List ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
    ∃ pre post p q r, l=pre++[(p,q)]++post ∧
      l'=pre++[(p,r),(r,q)]++post ∧ wedge p q-wedge p r-wedge r q=1
  let k : ℤ := n
  let v₀ : ℤ × ℤ := (2,3)
  let v₁ : ℤ × ℤ := (4,4)
  let v₂ : ℤ × ℤ := (3,2)
  let v₃ : ℤ × ℤ := (k-1,1)
  let v₄ : ℤ × ℤ := (k,k-2)
  let v₅ : ℤ × ℤ := (k-2,k)
  let v₆ : ℤ × ℤ := (1,k-1)
  let seed := [(v₀,v₁),(v₁,v₂),(v₂,v₃),(v₃,v₄),(v₄,v₅),(v₅,v₆),(v₆,v₀)]
  obtain ⟨x,y,hxy,hcut⟩ := hf n hn
  let v (i : ℕ) : ℤ × ℤ := (x i,y i)
  let edges := (List.range n).map fun i => (v i, v ((i+1)%n))
  change Relation.ReflTransGen cut seed edges at hcut
  let score (l : List ((ℤ × ℤ) × (ℤ × ℤ))) : ℤ :=
    (l.map (fun e => wedge e.1 e.2)).sum + l.length
  have unit {l l'} (hh : cut l l') : score l' = score l := by
    obtain ⟨pre,post,p,q,r,rfl,rfl,hh⟩ := hh
    simp [score] at *
    omega
  have invariant {l} (ht : Relation.ReflTransGen cut seed l) : score l = score seed := by
    induction ht with
    | refl => rfl
    | tail _ h ih => exact (unit h).trans ih
  have inv := invariant hcut
  have seed_value : score seed = 2*(n:ℤ)^2-9*((n:ℤ)-1)+n := by
    simp [score,seed,v₀,v₁,v₂,v₃,v₄,v₅,v₆,k,wedge]
    ring
  let signed (i : ℕ) : ℤ := wedge (v i) (v ((i+1)%n))
  have edges_value : score edges = (∑ i ∈ Finset.range n, signed i)+(n:ℤ) := by
    simp [edges,score,List.map_map,Function.comp_def]
    simpa [signed,List.toFinset_range] using (List.sum_toFinset signed (List.nodup_range (n:=n))).symm
  have hs : ∑ i ∈ Finset.range n, signed i = 2*(n:ℤ)^2-9*((n:ℤ)-1) := by
    rw [edges_value,seed_value] at inv
    omega
  have hpos : 0 ≤ 2*(n:ℤ)^2-9*((n:ℤ)-1) := by
    have hn' : (22:ℤ)<n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n:ℤ)-5)]
  have ha : (area2 n x y : ℤ) = 2*(n:ℤ)^2-9*((n:ℤ)-1) := by
    change ((∑ i ∈ Finset.range n, signed i).natAbs : ℤ) = _
    rw [hs,Int.natCast_natAbs,abs_of_nonneg hpos]
  have bound : ∀ t ∈ {t : ℕ | ∃ x y : ℕ → ℕ, Valid n x y ∧ t = area2 n x y},
      t ≤ area2 n x y := by
    rintro t ⟨x',y',hv,rfl⟩
    exact_mod_cast (hu n hn x' y' hv).trans_eq ha.symm
  have exists_mem : area2 n x y ∈ {t : ℕ | ∃ x y : ℕ → ℕ, Valid n x y ∧ t = area2 n x y} :=
    ⟨x,y,hxy,rfl⟩
  have hmax : a n = area2 n x y := le_antisymm
    (csSup_le ⟨_,exists_mem⟩ bound) (le_csSup ⟨_,bound⟩ exists_mem)
  rw [hmax,ha]
end OMA.R_oeis_a288249_R1
