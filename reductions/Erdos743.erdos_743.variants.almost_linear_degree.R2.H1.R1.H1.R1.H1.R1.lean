import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1

-- Reduction Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H1.R1.H1.R1 of step Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H1.R1.H1
-- Credit: @joe-salamy

/-!
Split near-balanced preparation along the boundary of the two lemmas of Allen, Böttcher,
Clemens, Hladký, Piguet and Taraz, arXiv:1906.11558.

`H1` is the almost perfect packing lemma (Lemma 18): cores, parent maps, edge-disjoint
embeddings, and the counting properties of the leftover graph `H`, the graph of the host
edges used by no core.  `Aimg k` is the image of the core of guest `k`; `NH u` is the
neighbourhood of `u` in the leftover.  The clauses are, in order: the parent condition,
edge-disjointness, (P2) (the number of dangling leaves at `u` is `pn/2`), the weight cap
used by the leaf matching, the mass bound of the leaves of one guest, (P1) expressed as
common neighbourhoods of up to five vertices, and (P3), (P4), (P5), (P6).

`H2` is the orientation lemma (Lemma 19) together with the counting of Claim 21: an
orientation `D` of the leftover with prescribed out-degrees, small discrepancy, and the
local estimates of the leaf matching.  In its conclusion the allowed destination set of
guest `k` is written out as the complement of `Aimg k`, which is its value in the proof:
`A k = univ \ Aimg k`.  `main` sets that witness and is pure assembly.
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R1

open Filter Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
∃μ:ℝ,0<μ∧μ≤1∧∀q>(0:ℝ),∃p∈Set.Ioo 0 q,∀d>(0:ℝ),∃c>(0:ℝ),∀ᶠ n:ℕ in atTop,
∀(T:(k:ℕ)→SimpleGraph (Fin k))(J:Finset ℕ),
(∀k∈Set.Icc 2 n,(T k).IsTree∧((T k).maxDegree:ℝ)≤c*n/Real.log n)→
J⊆(Icc ((n+3)/4) (n/2))→J.card=n/8000000→
(∀k∈J,n/8000000≤(univ.filter fun x=>(T k).degree x=1).card)→
∃(C:(k:Set.Icc 2 n)→Set (Fin k))(par:(k:Set.Icc 2 n)→{v:Fin k//v∉C k}→C k)
(f:(k:Set.Icc 2 n)→C k↪Fin n),
let G (k:Set.Icc 2 n):=((T k).induce (C k)).map (f k)
let w (u:Fin n) (k:Set.Icc 2 n):=Nat.card {x:{v:Fin k//v∉C k}//f k (par k x)=u}
let a (u:Fin n):=∑k,w u k
let m:=p*n/2
let Aimg (k:Set.Icc 2 n):=univ.image (f k)
let Hadj (u z:Fin n):=u≠z∧∀k:Set.Icc 2 n,¬(G k).Adj u z
let NH (u:Fin n):=univ.filter fun z=>Hadj u z
(∀k x y,(T (k:Set.Icc 2 n)).Adj x.val y→y=(par k x).val)∧
(∀k l:Set.Icc 2 n,k.val<l.val→Disjoint (G k).edgeSet (G l).edgeSet)∧
(∀u,|((a u:ℝ)-m)|≤p*m/2)∧(∀u k,(w u k:ℝ)≤d*n/Real.log n)∧
(∀k:Set.Icc 2 n,(∑u,(w u k:ℝ))≤p*n/μ)∧
(∀s:Finset (Fin n),s.card≤5→|(((univ.filter fun z=>∀v∈s,Hadj z v).card:ℝ)-p^s.card*n)|≤p*(p^s.card*n))∧
(∀u(k:Set.Icc 2 n),|(((NH u\Aimg k).card:ℝ)-μ*p*n)|≤p/2*(μ*p*n))∧
(∀u(k l:Set.Icc 2 n),k≠l→|(((NH u\(Aimg k∪Aimg l)).card:ℝ)-μ^2*p*n)|≤p/2*(μ^2*p*n))∧
(∀u y,u≠y→|((∑k:Set.Icc 2 n,if y∈Aimg k then 0 else (w u k:ℝ))-μ*m)|≤p/2*(μ*m))∧
(∀k:Set.Icc 2 n,∀y∈Aimg k,(∑u∈NH y,(w u k:ℝ))≤5*p^2*n/μ)

def H2 : Prop :=
∀(μ:ℝ),0<μ→μ≤1→∀(p d:ℝ)(n:ℕ)(T:(k:ℕ)→SimpleGraph (Fin k))
(C:(k:Set.Icc 2 n)→Set (Fin k))(par:(k:Set.Icc 2 n)→{v:Fin k//v∉C k}→C k)
(f:(k:Set.Icc 2 n)→C k↪Fin n),
let G (k:Set.Icc 2 n):=((T k).induce (C k)).map (f k)
let w (u:Fin n) (k:Set.Icc 2 n):=Nat.card {x:{v:Fin k//v∉C k}//f k (par k x)=u}
let a (u:Fin n):=∑k,w u k
let m:=p*n/2
let Aimg (k:Set.Icc 2 n):=univ.image (f k)
let Hadj (u z:Fin n):=u≠z∧∀k:Set.Icc 2 n,¬(G k).Adj u z
let NH (u:Fin n):=univ.filter fun z=>Hadj u z
(∀u,|((a u:ℝ)-m)|≤p*m/2)→
(∀s:Finset (Fin n),s.card≤5→|(((univ.filter fun z=>∀v∈s,Hadj z v).card:ℝ)-p^s.card*n)|≤p*(p^s.card*n))→
(∀u(k:Set.Icc 2 n),|(((NH u\Aimg k).card:ℝ)-μ*p*n)|≤p/2*(μ*p*n))→
(∀u(k l:Set.Icc 2 n),k≠l→|(((NH u\(Aimg k∪Aimg l)).card:ℝ)-μ^2*p*n)|≤p/2*(μ^2*p*n))→
(∀u y,u≠y→|((∑k:Set.Icc 2 n,if y∈Aimg k then 0 else (w u k:ℝ))-μ*m)|≤p/2*(μ*m))→
(∀k:Set.Icc 2 n,∀y∈Aimg k,(∑u∈NH y,(w u k:ℝ))≤5*p^2*n/μ)→
∃(D:Fin n→Finset (Fin n))(b M:ℕ),
let B:=b+2*M
let near (x y:ℝ):=|x-y|≤p*y
let U (u:Fin n):=univ.filter fun t=>t∈D u∨u∈D t
(∀u v,v∈D u→u∉D v)∧(∀k u v,v∈D u→¬(G k).Adj u v)∧
(∀k y,f k y∉(univ\Aimg k))∧0<M∧(∑u,(D u).card)=∑u,a u∧
(∀u,(D u).card≤a u+b∧a u≤(D u).card+b)∧
(∀x y,x≠y→2*B+n*b/M<(univ.filter fun z=>z∈D x∧y∈D z).card)∧
(∀u,|(((D u).card:ℝ)-m)|+B≤p*m)∧
(∀u k,0<w u k→|(((D u∩(univ\Aimg k)).card:ℝ)-μ*m)|+B≤p*(μ*m))∧
(∀u,∀y∈U u,near (∑k,if y∈(univ\Aimg k) then (w u k:ℝ) else 0) (μ*m))∧
(∀u k l,k≠l→0<w u k→0<w u l→
|(((D u∩(univ\Aimg k)∩(univ\Aimg l)).card:ℝ)-μ^2*m)|+B≤p*(μ^2*m))∧
(∀u v,u≠v→((U u∩U v).card:ℝ)≤2*p^2*n)∧
(∀k,∀y∈(univ\Aimg k),(∑u,if u∈U y then (w u k:ℝ) else 0)≤10*p^2*n/μ)

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨μ, hμ, hμ1, pack⟩ orient
  refine ⟨μ, hμ, hμ1, ?_⟩
  intro q hq
  obtain ⟨p, hp, hpd⟩ := pack q hq
  refine ⟨p, hp, ?_⟩
  intro d hd
  obtain ⟨c, hc, hcn⟩ := hpd d hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [hcn] with n hn
  intro T J hT hJ hcard hleaves
  obtain ⟨C, par, f, hprep⟩ := hn T J hT hJ hcard hleaves
  obtain ⟨h1, h2, hdeg, _hcap, _hmass, hq, hP3, hP4, hP5, hP6⟩ := hprep
  obtain ⟨D, b, M, hpost⟩ := orient μ hμ hμ1 p d n T C par f hdeg hq hP3 hP4 hP5 hP6
  obtain ⟨h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h17⟩ := hpost
  exact ⟨C, par, f, D, fun k => univ \ univ.image (f k), b, M,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _hcap, h12, h13, h14, h15, _hmass, h17⟩

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R1
