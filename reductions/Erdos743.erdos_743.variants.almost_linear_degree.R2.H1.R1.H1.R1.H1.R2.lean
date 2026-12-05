import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1

/-! Separate the undirected almost-perfect packing from random orientation.
The test sets for guests are required only at positive parent weight.
The undirected degree and codegree estimates leave explicit room for
sampling and for the subsequent edge reversals. -/
namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R2
open Filter Finset SimpleGraph Real
open scoped Classical

theorem count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → Finset V) (asym : ∀ u v,v∈D u → u∉D v) (cover : ∀ u v,(v∈D u ∨ u∈D v) ↔ G.Adj u v) :
    ∑ u,(D u).card=G.edgeFinset.card := by
  classical
  let incoming (v : V) := univ.filter (fun u => v∈D u)
  have degree (u : V) : G.degree u=(D u).card+(incoming u).card := by
    have eq : G.neighborFinset u=D u ∪ incoming u := by ext v; simp [incoming,cover]
    have dis : Disjoint (D u) (incoming u) := Finset.disjoint_left.mpr fun v hv hi => asym u v hv (mem_filter.mp hi).2
    rw [←G.card_neighborFinset_eq_degree,eq,Finset.card_union_of_disjoint dis]
  have swap : (∑ v,(incoming v).card)=∑ u,(D u).card := by
    have per (v : V) : (incoming v).card=∑ u : V,if v∈D u then 1 else 0 := by simp [incoming,Finset.sum_boole]
    simp_rw [per]
    rw [Finset.sum_comm]
    simp [Finset.sum_boole]
  have eq := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree] at eq
  rw [Finset.sum_add_distrib,swap] at eq
  omega

def H1 : Prop :=
  ∃ μ : ℝ, 0<μ ∧ μ≤1 ∧ ∀ q>(0:ℝ), ∃ p ∈ Set.Ioo 0 q, ∀ d>(0:ℝ), ∃ c>(0:ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
  J ⊆ Icc ((n+3)/4) (n/2) → J.card = n/8000000 →
  (∀ k ∈ J, n/8000000 ≤ (univ.filter fun x => (T k).degree x = 1).card) →
  let S := Set.Icc 2 n
  let V := Fin n
  ∃ (C : (k:S) → Set (Fin k)) (par : (k:S) → {v // v ∉ C k} → C k)
    (f : (k:S) → C k ↪ V) (H : SimpleGraph V) (A : S → Finset V) (b M : ℕ) (t : ℝ),
  let G (k:S) := ((T k).induce (C k)).map (f k)
  let w (u:V) (k:S) := Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
  let a u := ∑ k,w u k
  let B := b+2*M
  let m := p*n/2
  let sets := Fintype.card (Unit ⊕ (S ⊕ S × S))
  (∀ k x y,(T (k:S)).Adj x.val y → y=(par k x).val) ∧
  (∀ k l:S,k.val<l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ k u v,H.Adj u v → ¬(G k).Adj u v) ∧ (∀ k y,f k y ∉ A k) ∧
  0<M ∧ H.edgeFinset.card = ∑ u,a u ∧ 0≤t ∧
  ((n*sets+n*n:ℕ):ℝ)*2*exp (-t^2/((n:ℝ)/2)) < 1 ∧
  (∀ u, |((H.degree u:ℝ)/2)-(a u:ℝ)|+t ≤ b) ∧
  (∀ x y,x≠y → ((2*B+n*b/M:ℕ):ℝ)+t <
    ((H.neighborFinset x ∩ H.neighborFinset y).card:ℝ)/4) ∧
  (∀ u, |((H.degree u:ℝ)/2)-m|+t+B ≤ p*m) ∧
  (∀ u k,(w u k:ℝ) ≤ d*n/Real.log n) ∧
  (∀ u k,0<w u k → |((H.neighborFinset u ∩ A k).card:ℝ)/2-μ*m|+t+B ≤ p*(μ*m)) ∧
  (∀ u,∀ y∈H.neighborFinset u, |(∑ k,if y∈A k then (w u k:ℝ) else 0)-μ*m| ≤ p*(μ*m)) ∧
  (∀ u k l,k≠l → 0<w u k → 0<w u l →
    |((H.neighborFinset u ∩ (A k ∩ A l)).card:ℝ)/2-μ^2*m|+t+B ≤ p*(μ^2*m)) ∧
  (∀ u v,u≠v → ((H.neighborFinset u ∩ H.neighborFinset v).card:ℝ) ≤ 2*p^2*n) ∧
  (∀ k,(∑ u,(w u k:ℝ)) ≤ p*n/μ) ∧
  (∀ k,∀ y∈A k,(∑ u,if u∈H.neighborFinset y then (w u k:ℝ) else 0) ≤ 10*p^2*n/μ)

def H2 : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I] (G : SimpleGraph (Fin n)) (L : I → Finset (Fin n)) (t : ℝ),
    0≤t → ((n*Fintype.card I+n*n:ℕ):ℝ)*2*exp (-t^2/((n:ℝ)/2)) < 1 →
    ∃ D : Fin n → Finset (Fin n),
      (∀ u v,v∈D u → u∉D v) ∧
      (∀ u v,(v∈D u ∨ u∈D v) ↔ G.Adj u v) ∧
      (∀ u i,|((D u ∩ L i).card:ℝ)-((G.neighborFinset u ∩ L i).card:ℝ)/2| < t) ∧
      ∀ x y,x≠y → |((univ.filter fun z => z∈D x ∧ y∈D z).card:ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card:ℝ)/4| < t

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1.H1 := by
  classical
  rintro ⟨μ,hμ,mu1,pack⟩ orient
  refine ⟨μ,hμ,mu1,?_⟩
  intro q hq
  obtain ⟨p,hp,pack⟩ := pack q hq
  refine ⟨p,hp,?_⟩
  intro d hd
  obtain ⟨c,hc,pack⟩ := pack d hd
  refine ⟨c,hc,?_⟩
  filter_upwards [pack] with n hn
  intro T J ht hj hjn leaves
  obtain ⟨C,par,f,H,A,b,M,t,hpar,hdis,hfree,hA,hM,hedges,nt,budget,
    err,paths,degrees,cap,one,weight,two,codeg,mass,incoming⟩ := hn T J ht hj hjn leaves
  let S := Set.Icc 2 n
  let I := Unit ⊕ (S ⊕ S × S)
  let L : I → Finset (Fin n) := Sum.elim (fun _ => univ)
    (Sum.elim (fun k => A k) (fun pair => A pair.1 ∩ A pair.2))
  obtain ⟨D,asym,cover,localEst,pathEst⟩ := orient n I H L t nt budget
  have underlying (u : Fin n) : (univ.filter fun v => v∈D u ∨ u∈D v)=H.neighborFinset u := by
    ext v; simp [cover]
  have all (u : Fin n) : |((D u).card:ℝ)-(H.degree u:ℝ)/2|<t := by
    simpa [L] using localEst u (Sum.inl ())
  have member (u : Fin n) (k : S) := localEst u (Sum.inr (Sum.inl k))
  have pair (u : Fin n) (k l : S) := localEst u (Sum.inr (Sum.inr (k,l)))
  refine ⟨C,par,f,D,A,b,M,hpar,hdis,asym,?_,hA,hM,(count H D asym cover).trans hedges,
    ?_,?_,?_,cap,?_,?_,?_,?_,mass,?_⟩
  · exact fun k u v hv => hfree k u v ((cover u v).mp (Or.inl hv))
  · intro u
    let w := ∑ k : Set.Icc 2 n,Nat.card {x : {v // v ∉ C k} // f k (par k x)=u}
    have ed : |(H.degree u:ℝ)/2-(w:ℝ)|+t≤b := err u
    have tr := abs_sub_le ((D u).card:ℝ) ((H.degree u:ℝ)/2) (w:ℝ)
    have zz : |((D u).card:ℝ)-(w:ℝ)| ≤ b := by linarith only [tr,all u,ed]
    obtain ⟨left,right⟩ := abs_le.mp zz
    change (D u).card≤w+b ∧ w≤(D u).card+b
    constructor
    · exact_mod_cast (by linarith only [right] : ((D u).card:ℝ)≤(w:ℝ)+(b:ℝ))
    · exact_mod_cast (by linarith only [left] : (w:ℝ)≤((D u).card:ℝ)+(b:ℝ))
  · intro x y ne
    have low := (abs_lt.mp (pathEst x y ne)).1
    exact_mod_cast (by linarith only [low,paths x y ne] :
      ((2*(b+2*M)+n*b/M:ℕ):ℝ) < ((univ.filter fun z => z∈D x ∧ y∈D z).card:ℝ))
  · intro u
    have tr := abs_sub_le ((D u).card:ℝ) ((H.degree u:ℝ)/2) (p*n/2)
    linarith only [tr,all u,degrees u]
  · intro u k pos
    have h := member u k
    change |((D u ∩ A k).card:ℝ)-((H.neighborFinset u ∩ A k).card:ℝ)/2|<t at h
    have tr := abs_sub_le ((D u ∩ A k).card:ℝ) (((H.neighborFinset u ∩ A k).card:ℝ)/2) (μ*(p*n/2))
    linarith only [tr,h,one u k pos]
  · intro u y hy
    have hz := (Finset.mem_filter.mp hy).2
    exact weight u y (by simpa using (cover u y).mp hz)
  · intro u k l diff pk pl
    have h := pair u k l
    change |((D u ∩ (A k ∩ A l)).card:ℝ)-((H.neighborFinset u ∩ (A k ∩ A l)).card:ℝ)/2|<t at h
    rw [Finset.inter_assoc]
    have tr := abs_sub_le ((D u ∩ (A k ∩ A l)).card:ℝ) (((H.neighborFinset u ∩ (A k ∩ A l)).card:ℝ)/2) (μ^2*(p*n/2))
    linarith only [tr,h,two u k l diff pk pl]
  · intro u v ne
    simp only [underlying]; exact codeg u v ne
  · intro k y hy
    simp only [underlying]; exact incoming k y hy

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R1_H1_R2
