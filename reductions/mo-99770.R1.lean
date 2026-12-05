import OMAStatements.S_mo_99770

/-!
The bipartite upper bound enumerates blocks that share at most one point with
every previously chosen block. Empty and singleton blocks may repeat.
The construction step seeks a finite edge list beating this computable bound.
It tests all injective cyclic labelings of lengths three, four and five.

The order filter keeps every genuine witness. For a candidate on
2(q²+q+1) vertices, the irregular Moore bound gives at most (q+1)(q²+q+1)
edges. A projective plane of order q attains it by a bipartite incidence graph.
The filter applies even to a plane whose order is not known to be a prime power.

For order 65 the sharp bipartite upper bound is 192. The finite inputs are
Afzaly and McKay's order-64 bound of 189 edges (McKay's extremal graph tables,
https://users.cecs.anu.edu.au/~bdm/data/extremal.html) and A(26,8,5) ≤ 30,
due to Blokhuis, Calderbank, Metsch and Seress, Advances in Finite Geometries
and Designs (1991), pp. 35–46, recorded as Theorem 21, equation (84), in
Agrell, Vardy and Zeger (https://publications.lib.chalmers.se/records/fulltext/local_14986.pdf).
The proof handles the 31-by-34 and 32-by-33 incidence cases explicitly.

Credit: @dotneet. The irregular Moore bound is due to Alon, Hoory and Linial
(Graphs and Combinatorics 18, 2002). Gerhard Paseman discusses the Fano-plane
example and block designs in the original MathOverflow discussion.
-/

section
namespace MO65

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {P : Finset α} {L : Finset β} {B : β → Finset α}

theorem sum_pairs_le (hsub : ∀ i ∈ L, B i ⊆ P) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) :
    ∑ i ∈ L, (B i).card.choose 2 ≤ P.card.choose 2 := by
  let f := fun i => (B i).powersetCard 2
  have dis : (L : Set β).PairwiseDisjoint f := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨xi,xc⟩ := Finset.mem_powersetCard.mp hx
    obtain ⟨xj,_⟩ := Finset.mem_powersetCard.mp hy
    have sub : x ⊆ B i ∩ B j := fun z hz => Finset.mem_inter.mpr ⟨xi hz, xj hz⟩
    have h := (Finset.card_le_card sub).trans (lin i hi j hj hij)
    omega
  have sub : L.biUnion f ⊆ P.powersetCard 2 := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨xi,xc⟩ := Finset.mem_powersetCard.mp hx
    exact Finset.mem_powersetCard.mpr ⟨xi.trans (hsub i hi),xc⟩
  simpa [Finset.card_biUnion dis,f] using Finset.card_le_card sub

theorem trace_pairs_le (L : Finset β) (B : β → Finset α) (X : Finset α) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) :
    ∑ i ∈ L, ((B i) ∩ X).card.choose 2 ≤ X.card.choose 2 := by
  apply sum_pairs_le (B:=fun i => B i ∩ X) (fun _ _ => Finset.inter_subset_right)
  intro i hi j hj neq
  apply (Finset.card_le_card ?_).trans (lin i hi j hj neq)
  intro x hx
  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
    (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1⟩

theorem pencil_le (hsub : ∀ i ∈ L, B i ⊆ P) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) {p : α} (hp : p∈P) :
    ∑ i ∈ L.filter (fun i => p∈B i), ((B i).card - 1) ≤ P.card - 1 := by
  let K := L.filter (fun i => p∈B i)
  let f := fun i => (B i).erase p
  have dis : (K : Set β).PairwiseDisjoint f := by
    intro i hi j hj neq
    obtain ⟨iL,pi⟩ := Finset.mem_filter.mp hi
    obtain ⟨jL,pj⟩ := Finset.mem_filter.mp hj
    apply Finset.disjoint_left.mpr
    intro x xi xj
    obtain ⟨ne,xi⟩ := Finset.mem_erase.mp xi
    obtain ⟨_,xj⟩ := Finset.mem_erase.mp xj
    exact ne (Finset.card_le_one_iff.mp (lin i iL j jL neq)
      (Finset.mem_inter.mpr ⟨xi,xj⟩) (Finset.mem_inter.mpr ⟨pi,pj⟩))
  have sub : K.biUnion f ⊆ P.erase p := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨ne,hsub i (Finset.mem_filter.mp hi).1 hx⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_biUnion dis,Finset.card_erase_of_mem hp] at le
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))) le
  exact (Finset.card_erase_of_mem (Finset.mem_filter.mp hi).2).symm

theorem incidence_sum (L : Finset β) (B : β → Finset α) (X : Finset α) (w : β → ℕ) :
    (∑ p∈X, ∑ i∈L.filter (fun i => p∈B i), w i) = ∑ i∈L, w i * ((B i)∩X).card := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have eq : X.filter (fun p => p∈B i) = B i ∩ X := by ext; simp [and_comm]
  rw [← Finset.sum_filter,Finset.sum_const,eq,nsmul_eq_mul,Nat.mul_comm]
  rfl

theorem degree_sum (hsub : ∀ i∈L, B i ⊆ P) :
    (∑ p∈P, (L.filter (fun i => p∈B i)).card) = ∑ i∈L,(B i).card := by
  simpa only [Finset.sum_const, Nat.smul_one_eq_cast, Nat.cast_id, Nat.one_mul,
    Finset.inter_eq_left.mpr] using incidence_sum L B P (fun _ => 1) |>.trans (by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.inter_eq_left.mpr (hsub i hi),Nat.one_mul])

theorem dual_linear (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) : (∀ i ∈ P, ∀ j ∈ P, i ≠ j → ((fun p => L.filter (fun i => p∈B i)) i ∩ (fun p => L.filter (fun i => p∈B i)) j).card ≤ 1) := by
  intro p hp q hq neq
  apply Finset.card_le_one_iff.mpr
  intro i j hi hj
  obtain ⟨pi,qi⟩ := Finset.mem_inter.mp hi
  obtain ⟨pj,qj⟩ := Finset.mem_inter.mp hj
  obtain ⟨iL,pi⟩ := Finset.mem_filter.mp pi
  obtain ⟨_,qi⟩ := Finset.mem_filter.mp qi
  obtain ⟨jL,pj⟩ := Finset.mem_filter.mp pj
  obtain ⟨_,qj⟩ := Finset.mem_filter.mp qj
  by_contra hij
  exact neq (Finset.card_le_one_iff.mp (lin i iL j jL hij)
    (Finset.mem_inter.mpr ⟨pi,pj⟩) (Finset.mem_inter.mpr ⟨qi,qj⟩))

end MO65
end

section
namespace MO65

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {P : Finset α} {L : Finset β} {B : β → Finset α}

theorem lean_four (n : ℕ) : 4*n ≤ n.choose 2 + 10 := by
  by_cases h : n ≤ 8
  · interval_cases n <;> decide
  · have le := Nat.mul_le_mul_left n (by omega : 8 ≤ n-1)
    rw [Nat.choose_two_right]; omega

theorem lean_five (n : ℕ) : 5*n ≤ n.choose 2 + 15 := by
  by_cases h : n ≤ 10
  · interval_cases n <;> decide
  · have le := Nat.mul_le_mul_left n (by omega : 10 ≤ n-1)
    rw [Nat.choose_two_right]; omega

theorem incidence_bound {a c : ℕ} (bound : ∀ n : ℕ, a*n ≤ n.choose 2+c)
    (hsub : ∀ i∈L, B i⊆P) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) :
    a*(∑ i∈L,(B i).card) ≤ P.card.choose 2 + c*L.card := by
  have h := Finset.sum_le_sum (s:=L) (fun i _ => bound (B i).card)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
  have hp := sum_pairs_le hsub lin
  simpa only [Nat.cast_id,Nat.mul_comm c] using h.trans (Nat.add_le_add_right hp _)

theorem residual_linear (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) (b : β) : (∀ i ∈ (L.erase b), ∀ j ∈ (L.erase b), i ≠ j → ((fun i => B i \ B b) i ∩ (fun i => B i \ B b) j).card ≤ 1) := by
  intro i hi j hj ne
  apply (Finset.card_le_card ?_).trans (lin i (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2 ne)
  intro x hx
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h₁).1,(Finset.mem_sdiff.mp h₂).1⟩

theorem residual_subset (hsub : ∀ i∈L, B i⊆P) (b : β) :
    ∀ i∈L.erase b, B i \ B b ⊆ P \ B b := by
  intro i hi x hx
  obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨hsub i (Finset.mem_erase.mp hi).2 h,hn⟩

theorem delete_incidence (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) {b : β} (hb : b∈L) :
    (∑ i∈L, (B i).card) ≤ (B b).card+(L.erase b).card+
      ∑ i∈L.erase b,(B i \ B b).card := by
  have h := Finset.sum_le_sum (s:=L.erase b) (f:=fun i => (B i).card)
    (g:=fun i => (B i \ B b).card + 1) (fun i hi => by
      obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
      have hi' := lin i hi b hb ne
      have eq := Finset.card_sdiff_add_card_inter (B i) (B b)
      omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.smul_one_eq_cast,Nat.cast_id] at h
  have sum := Finset.sum_erase_add L (fun i => (B i).card) hb
  omega

theorem delete_bound (hsub : ∀ i∈L,B i⊆P) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) {b : β} (hb : b∈L) :
    4*(∑ i∈L,(B i).card) ≤ (P.card-(B b).card).choose 2 + 14*(L.card-1)+4*(B b).card := by
  have h := delete_incidence lin hb
  have h' := incidence_bound lean_four (residual_subset hsub b) (residual_linear lin b)
  rw [Finset.card_sdiff_of_subset (hsub b hb), Finset.card_erase_of_mem hb] at h'
  rw [Finset.card_erase_of_mem hb] at h
  omega

end MO65
end

section
namespace MO65
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {P : Finset α} {L : Finset β} {B : β → Finset α}

theorem weight_total {D : ℕ} (cap : ∀ i∈L,(B i).card ≤ D) :
    (∑ i∈L,(D-(B i).card)) + ∑ i∈L,(B i).card = D*L.card := by
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ _i∈L,D := Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (cap i hi))
    _ = _ := by simp [Nat.mul_comm]

theorem weight_pencil (hsub : ∀ i ∈ L, B i⊆P) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) {D : ℕ}
    (cap : ∀ i∈L,(B i).card ≤ D) {p : α} (hp : p∈P) :
    (D-1)*(L.filter (fun i => p∈B i)).card ≤ P.card-1+
      ∑ i∈L.filter (fun i => p∈B i), (D-(B i).card) := by
  let K:=L.filter (fun i => p∈B i)
  have id : (∑ i∈K, ((B i).card-1)) + ∑ i∈K,(D-(B i).card) = (D-1)*K.card := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _i∈K,(D-1) := Finset.sum_congr rfl (fun i hi => by
        obtain ⟨iL,pi⟩ := Finset.mem_filter.mp hi
        have := cap i iL
        have : 0 < (B i).card := Finset.card_pos.mpr ⟨p,pi⟩
        omega)
      _ = _ := by simp [Nat.mul_comm]
  have h := pencil_le hsub lin hp
  change (∑ i∈K,((B i).card-1)) ≤ P.card-1 at h
  change (D-1)*K.card ≤ _
  rw [←id]
  exact Nat.add_le_add_right h _

theorem weight_pair_pencils (hlin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) (w : β → ℕ) {c : ℕ} (hw : ∀ i∈L,w i ≤ c)
    {p q : α} (ne : p ≠ q) :
    (∑ i∈L.filter (fun i => p∈B i), w i) + (∑ i∈L.filter (fun i => q∈B i), w i)
 ≤ (∑ i∈L, w i)+c := by
  let s := L.filter (fun i => p∈B i)
  let t := L.filter (fun i => q∈B i)
  have h := dual_linear (P:={p,q}) hlin p (by simp) q (by simp) ne
  change (s∩t).card ≤ 1 at h
  have hcap : (∑ i∈s∩t,w i) ≤ c := calc
    _ ≤ ∑ _i∈s∩t,c := Finset.sum_le_sum (fun i hi => hw i (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1)
    _ ≤ c := by
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      simpa using Nat.mul_le_mul_right c h
  have su : s∪t ⊆ L := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have eq : (∑i∈s∪t,w i)+(∑i∈s∩t,w i)=(∑i∈s,w i)+∑i∈t,w i := Finset.sum_union_inter
  exact eq ▸ Nat.add_le_add (Finset.sum_le_sum_of_subset su) hcap

theorem high_points {k : ℕ} (f : α → ℕ) (X : Finset α)
    (cap : ∀ p∈X, f p ≤ k+1) : (∑ p∈X,f p) ≤ k*X.card+(X.filter (fun p => k<f p)).card := by
  have le := Finset.sum_le_sum (s:=X) (f:=f) (g:=fun p => k+if k<f p then 1 else 0) (fun p hp => by
    have := cap p hp
    split <;> omega)
  simpa only [Finset.sum_add_distrib, ←Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id,Nat.mul_one,Nat.mul_comm k] using le

end MO65
end

section
namespace MO65
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {P : Finset α} {L : Finset β} {B : β → Finset α}

theorem small_side {a : ℕ} (ha : 4 ≤ a) (ha' : a ≤ 32)
    (ineq : 5*193 ≤ a.choose 2+15*(65-a)) : a=31 ∨ a=32 := by
  interval_cases a <;> norm_num [Nat.choose] at *

theorem cap31 {k : ℕ} (hi : k ≤ 31) (h : 4*193 ≤ (31-k).choose 2+14*(34-1)+4*k) : k ≤ 6 := by
  by_contra! lower
  interval_cases k <;> norm_num [Nat.choose] at *

theorem cap32 {k : ℕ} (hi : k ≤ 32) (h : 4*193 ≤ (32-k).choose 2+14*(33-1)+4*k) : k ≤ 7 := by
  by_contra! lower
  interval_cases k <;> norm_num [Nat.choose] at *

theorem cap33 {k : ℕ} (hi : k ≤ 33) (h : 4*193 ≤ (33-k).choose 2+14*(32-1)+4*k) : k ≤ 7 := by
  by_contra! lower
  interval_cases k <;> norm_num [Nat.choose] at *

/-- All combinatorial inputs to the seven-point contradiction, including the seven selected points. -/
theorem bip31_inputs (hP : P.card=31) (hL : L.card=34) (e : ∑ i∈L,(B i).card=193)
    (sub : ∀ i∈L,B i⊆P) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) (minB : ∀i∈L,4 ≤ (B i).card) :
    (∀i∈L,4 ≤ (B i).card ∧ (B i).card ≤ 6) ∧
    (L.filter (fun i => (B i).card=4)).card ≤ 5 ∧
    (∑i∈L,(6-(B i).card)) = 11 ∧
    ∃ X : Finset α, X.card=7 ∧ 35 ≤ ∑i∈L,(6-(B i).card)*(B i∩X).card := by
  let d := fun p => (L.filter (fun i => p∈B i)).card
  let w := fun i => 6-(B i).card
  let s := fun p => ∑ i∈L.filter (fun i => p∈B i),w i
  have cap : ∀i∈L,(B i).card ≤ 6 := by
    intro i hi
    have h1 := Finset.card_le_card (sub i hi)
    have h2 := delete_bound sub lin hi
    rw [hP] at h1
    rw [hP,hL,e] at h2
    exact cap31 h1 h2
  have wt := weight_total cap
  rw [e,hL] at wt
  have total : ∑i∈L,w i = 11 := by dsimp [w]; omega
  have maxw : ∀i∈L,w i ≤ 2 := by intro i hi; dsimp [w]; have := minB i hi; omega
  have four : (L.filter (fun i => (B i).card=4)).card ≤ 5 := by
    let F := L.filter (fun i => (B i).card=4)
    have h := Finset.sum_le_sum_of_subset (f:=w) (Finset.filter_subset (fun i => (B i).card=4) L)
    have eq : (∑i∈F,w i) = ∑_i∈F,2 := Finset.sum_congr rfl (fun i hi => by
      dsimp [w]; rw [(Finset.mem_filter.mp hi).2])
    change (∑i∈F,w i) ≤ ∑i∈L,w i at h
    rw [eq,total,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change F.card ≤ 5
    omega
  have dsum : ∑ p∈P,d p=193 := (degree_sum sub).trans e
  have wl : ∀p∈P,5*d p ≤ 30+s p := by
    intro p hp
    simpa only [hP] using weight_pencil sub lin cap hp
  have sBound (p : α) : s p ≤ 11 :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans total.le
  have capD : ∀p∈P,d p ≤ 7 := by
    intro p hp
    by_contra! large
    have h1 := wl p hp
    have h2 := sBound p
    have hot : 10 ≤ s p := by omega
    have h8 : d p=8 := by omega
    have others : ∀q∈P.erase p,d q ≤ 6 := by
      intro q hq
      obtain ⟨ne,qP⟩ := Finset.mem_erase.mp hq
      have h3 := weight_pair_pencils lin w maxw ne.symm
      change s p+s q ≤ (∑i∈L,w i)+2 at h3
      rw [total] at h3
      have := wl q qP
      omega
    have hothers := Finset.sum_le_sum others
    have hsum := Finset.sum_erase_add P d hp
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hp,hP] at hothers
    omega
  have hi := high_points d P (k:=6) capD
  rw [dsum,hP] at hi
  obtain ⟨X,hX,card⟩ := Finset.exists_subset_card_eq (by omega : 7 ≤ (P.filter (fun p => 6<d p)).card)
  have each : ∀p∈X,5 ≤ s p := by
    intro p hp
    obtain ⟨pP,dh⟩ := Finset.mem_filter.mp (hX hp)
    have := wl p pP
    omega
  have hs := Finset.sum_le_sum each
  rw [Finset.sum_const,nsmul_eq_mul,card] at hs
  have eq := incidence_sum L B X w
  exact ⟨fun i hi => ⟨minB i hi,cap i hi⟩,four,total,X,card, hs.trans_eq eq⟩

end MO65
end

section
/-! Pair counts on seven points covered by at most five linear blocks of size at most four. -/
namespace SevenTrace
open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
/-- A pair can occur in at most one member of a linear indexed family. -/
theorem pair_budget (L : Finset β) (B : β → Finset α) (X : Finset α)
    (hpair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1) :
    ∑ i ∈ L, (B i ∩ X).card.choose 2 ≤ X.card.choose 2 := by
  let P (i : β) := (B i ∩ X).powersetCard 2
  have hd : (L : Set β).PairwiseDisjoint P := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro t hti htj
    obtain ⟨hti, ht⟩ := mem_powersetCard.mp hti
    obtain ⟨htj, _⟩ := mem_powersetCard.mp htj
    have hsub : t ⊆ B i ∩ B j := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp (hti hx)).1, (mem_inter.mp (htj hx)).1⟩
    have hcard := card_le_card hsub
    have bound := hpair i hi j hj hij
    omega
  have inc : L.biUnion P ⊆ X.powersetCard 2 := by
    intro t ht
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
    obtain ⟨hs, hk⟩ := mem_powersetCard.mp hi
    exact mem_powersetCard.mpr ⟨fun _ hx => (mem_inter.mp (hs hx)).2, hk⟩
  have h := card_le_card inc
  simpa only [card_biUnion hd, P, card_powersetCard] using h

private theorem choose_step {r s : ℕ} (hr : r ≤ s+1) (hs : s ≤ 3) :
    r.choose 2 ≤ 1 + 2 * s.choose 2 := by
  apply (Nat.choose_le_choose 2 hr).trans
  interval_cases s <;> decide

theorem small_blocks (L : Finset β) (B : β → Finset α) (X : Finset α)
    (hX : X.card = 7) (hL : L.card ≤ 5) (hsub : ∀ i ∈ L, B i ⊆ X)
    (hsize : ∀ i ∈ L, (B i).card ≤ 4)
    (hpair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1) :
    ∑ i ∈ L, (B i).card.choose 2 ≤ 16 := by
  by_cases full : ∃ a ∈ L, (B a).card = 4
  · obtain ⟨a, ha, h4⟩ := full
    let R := X \ B a
    have hR : R.card = 3 := by
      rw [show R = X \ B a from rfl, card_sdiff_of_subset (hsub a ha), hX, h4]
    have hbudget := pair_budget (L.erase a) B R
      (fun i hi j hj => hpair i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
    rw [hR] at hbudget
    have hterm (i : β) (hi : i ∈ L.erase a) :
        (B i).card.choose 2 ≤ 1 + 2 * (B i ∩ R).card.choose 2 := by
      have hdiff : B i \ B a = B i ∩ R := by
        ext x
        simp only [R, mem_sdiff, mem_inter]
        exact ⟨fun h => ⟨h.1, hsub i (mem_of_mem_erase hi) h.1, h.2⟩,
          fun h => ⟨h.1, h.2.2⟩⟩
      have part := card_sdiff_add_card_inter (B i) (B a)
      rw [hdiff] at part
      have hmeet := hpair i (mem_of_mem_erase hi) a ha (ne_of_mem_erase hi)
      apply choose_step (by omega)
      exact (card_le_card inter_subset_right).trans hR.le
    have hsum := sum_le_sum hterm
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum] at hsum
    have hrest := L.card_erase_of_mem ha
    have split := sum_erase_add L (fun i => (B i).card.choose 2) ha
    rw [h4] at split
    norm_num [Nat.choose] at hbudget split
    omega
  · have hsum : ∑ i ∈ L, (B i).card.choose 2 ≤ ∑ _i ∈ L, (3:ℕ) := by
      apply sum_le_sum
      intro i hi
      have small := hsize i hi
      have notfull : (B i).card ≠ 4 := fun h => full ⟨i, hi, h⟩
      exact (Nat.choose_le_choose 2 (show (B i).card ≤ 3 by omega)).trans (by decide)
    simp only [sum_const, smul_eq_mul] at hsum
    omega

theorem trace_pairs_le_sixteen (L : Finset β) (B : β → Finset α) (X : Finset α)
    (hX : X.card = 7) (hL : L.card ≤ 5) (hsize : ∀ i ∈ L, (B i).card ≤ 4)
    (hpair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1) :
    ∑ i ∈ L, (B i ∩ X).card.choose 2 ≤ 16 := by
  apply small_blocks L (fun i => B i ∩ X) X hX hL (fun _ _ => inter_subset_right)
    (fun i hi => (card_le_card inter_subset_left).trans (hsize i hi))
  intro i hi j hj hij
  refine (card_le_card ?_).trans (hpair i hi j hj hij)
  exact fun x hx => mem_inter.mpr
    ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩

end SevenTrace
end

section
namespace SevenTrace
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Seven chosen points force at least 39 weighted pairs, whereas linearity
and the bound for the five blocks of size four allow at most 37. -/
theorem weighted_contradiction (L : Finset β) (B : β → Finset α) (X : Finset α)
    (hX : X.card = 7) (hsize : ∀ i ∈ L, 4 ≤ (B i).card ∧ (B i).card ≤ 6)
    (hpair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hfour : (L.filter (fun i => (B i).card = 4)).card ≤ 5)
    (htotal : ∑ i ∈ L, (6 - (B i).card) = 11)
    (hweight : 35 ≤ ∑ i ∈ L, (6 - (B i).card) * (B i ∩ X).card) : False := by
  let r (i : β) := (B i ∩ X).card
  let d (i : β) := 6 - (B i).card
  let c (i : β) := (r i).choose 2
  change (∑ i ∈ L, d i) = 11 at htotal
  change 35 ≤ ∑ i ∈ L, d i * r i at hweight
  have term (i : β) : 3*r i ≤ c i + 6 := by
    have hi : r i ≤ 7 := (card_le_card inter_subset_right).trans hX.le
    unfold c
    generalize r i = k at *
    interval_cases k <;> decide
  have lower : 3 * (∑ i ∈ L, d i * r i) ≤ (∑ i ∈ L, d i * c i) + 6*11 := calc
    _ = ∑ i ∈ L, d i * (3*r i) := by
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    _ ≤ ∑ i ∈ L, d i * (c i+6) := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (term i)
    _ = (∑ i ∈ L, d i * c i) + 6 * (∑ i ∈ L, d i) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, Nat.mul_comm 6]
    _ = _ := by rw [htotal]
  have unweighted : ∑ i ∈ L, c i ≤ 21 := by
    have h := pair_budget L B X hpair
    rw [hX] at h
    exact h
  have extra : ∑ i ∈ L, (if (B i).card = 4 then c i else 0) ≤ 16 := by
    rw [← sum_filter]
    apply trace_pairs_le_sixteen _ B X hX hfour
    · intro i hi
      exact (mem_filter.mp hi).2.le
    · intro i hi j hj
      exact hpair i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  have upper : (∑ i ∈ L, d i * c i) ≤ (∑ i ∈ L, c i) +
      (∑ i ∈ L, if (B i).card = 4 then c i else 0) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨lo,hi⟩ := hsize i hi
    obtain h|h|h : (B i).card=4 ∨ (B i).card=5 ∨ (B i).card=6 := by omega
    all_goals simp [d,h] <;> omega
  omega

end SevenTrace
end

section
namespace MO65
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {P : Finset α} {L : Finset β} {B : β → Finset α}

theorem impossible31 (hP : P.card=31) (hL : L.card=34) (e : ∑ i∈L,(B i).card=193)
    (sub : ∀ i∈L,B i⊆P) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (B i ∩ B j).card ≤ 1)) (minB : ∀i∈L,4 ≤ (B i).card) : False := by
  obtain ⟨size,four,total,X,seven,load⟩ := bip31_inputs hP hL e sub lin minB
  exact SevenTrace.weighted_contradiction L B X seven size lin four total load

end MO65
end

section
namespace MO65

/-- Select exactly M incidences from a finite linear family. -/
theorem trim_rows {a b M : ℕ} (R : Fin b → Finset (Fin a))
    (hm : M ≤ ∑ i, (R i).card)
    (lin : ∀ i j, i≠j → (R i ∩ R j).card ≤ 1) :
    ∃ S : Fin b → Finset (Fin a), (∀i, S i ⊆ R i) ∧ (∑ i,(S i).card)=M ∧
      ∀ i j, i≠j → (S i ∩ S j).card ≤ 1 := by
  classical
  let E := Finset.univ.sigma R
  have he : E.card = ∑ i,(R i).card := Finset.card_sigma _ _
  obtain ⟨T,sub,count⟩ := Finset.exists_subset_card_eq (hm.trans_eq he.symm)
  let S := fun i => (R i).filter (fun p => (⟨i,p⟩ : Sigma (fun _ : Fin b => Fin a)) ∈ T)
  have contained (i) : S i ⊆ R i := Finset.filter_subset _ _
  have packed : Finset.univ.sigma S=T := by
    ext z
    obtain ⟨i,p⟩ := z
    simp only [Finset.mem_sigma,Finset.mem_univ,true_and,S,Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨(Finset.mem_sigma.mp (sub h)).2,h⟩⟩
  refine ⟨S,contained,by rw [←Finset.card_sigma,packed,count],?_⟩
  intro i j ne
  exact (Finset.card_le_card (Finset.inter_subset_inter (contained i) (contained j))).trans (lin i j ne)

end MO65
end

section
namespace MO99770.Bip32
open Finset

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]

theorem sum_degrees (R : B → Finset P) : ∑ p, (Finset.univ.filter (fun i => p∈R i)).card = ∑ b, (R b).card := by
  simpa using MO65.incidence_sum (univ : Finset B) R (univ : Finset P) (fun _ => 1)

theorem pencil_bound {R : B → Finset P} (lin : (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1)) (p : P) :
    (∑ b ∈ univ.filter (fun b => p∈R b), ((R b).card-1)) ≤ Fintype.card P - 1 := by
  exact MO65.pencil_le (P:=univ) (L:=univ) (B:=R)
    (fun _ _ => subset_univ _) (fun b _ c _ ne => lin b c ne) (mem_univ p)
end MO99770.Bip32
end

section
namespace MO99770.Bip32
open Finset

/-- Five missing incidences from 33 blocks of size at most six force a unique
point of degree seven. The other 31 points have degree exactly six. -/
theorem code_degree_profile (N : Fin 32 → Finset (Fin 33)) (k : Fin 33 → ℕ)
    (k4 : ∀ b, 4 ≤ k b) (k6 : ∀ b, k b ≤ 6)
    (hs : ∑ b, k b = 193) (hd : ∑ p, (N p).card = 193)
    (hp : ∀ p, ∑ b ∈ N p, (k b - 1) ≤ 31)
    (hi : ∀ p q, p ≠ q → (N p ∩ N q).card ≤ 1) :
    ∃ p, (N p).card = 7 ∧ ∀ q, q ≠ p → (N q).card = 6 := by
  classical
  let d (b : Fin 33) := 6 - k b
  have dt : ∑ b, d b = 5 := by
    have add : (∑ b, k b) + (∑ b, d b) = 198 := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _ : Fin 33, 6 := sum_congr rfl fun b _ => by dsimp [d]; have := k6 b; omega
        _ = _ := by decide
    omega
  have budget (s : Finset (Fin 33)) : ∑ b ∈ s, d b ≤ 5 :=
    (sum_le_sum_of_subset (subset_univ s)).trans dt.le
  have localCost (p : Fin 32) :
      5 * (N p).card ≤ 31 + ∑ b ∈ N p, d b := by
    have five : (∑ b ∈ N p, (k b - 1)) + (∑ b ∈ N p, d b) = 5 * (N p).card := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _ ∈ N p, 5 := sum_congr rfl fun b _ => by
          dsimp [d]; have := k6 b; have := k4 b; omega
        _ = _ := by simp [Nat.mul_comm]
    have := hp p
    omega
  have degBound (p : Fin 32) : (N p).card ≤ 7 := by
    have := localCost p; have := budget (N p); omega
  have existsHigh : ∃ p, (N p).card = 7 := by
    by_contra! h
    have bound : (∑ p, (N p).card) ≤ ∑ _ : Fin 32, 6 :=
      sum_le_sum fun p _ => by have := h p; have := degBound p; omega
    simp at bound
    omega
  obtain ⟨p, high⟩ := existsHigh
  have other (q : Fin 32) (hne : q ≠ p) : (N q).card ≤ 6 := by
    have I := hi q p hne
    have overlap : ∑ b ∈ N q ∩ N p, d b ≤ 2 := by
      calc
        _ ≤ ∑ _ ∈ N q ∩ N p, 2 := sum_le_sum fun b _ => by dsimp [d]; have := k4 b; omega
        _ ≤ _ := by simp; omega
    have u := budget (N q ∪ N p)
    have eqs : (∑ b ∈ N q ∪ N p, d b) + (∑ b ∈ N q ∩ N p, d b) =
        (∑ b ∈ N q, d b) + (∑ b ∈ N p, d b) := sum_union_inter
    have := localCost p
    have := localCost q
    omega
  let cap (q : Fin 32) := 6 + if q = p then 1 else 0
  have cap_total : (∑ q, cap q) = 193 := by simp [cap, sum_add_distrib]
  have each (q : Fin 32) (_ : q ∈ univ) : (N q).card ≤ cap q := by
    by_cases he : q = p
    · subst q; simp [cap,high]
    · simpa [cap,he] using other q he
  have heq := (sum_eq_sum_iff_of_le each).mp (hd.trans cap_total.symm)
  exact ⟨p, high, fun q hne => by simpa [cap,hne] using heq q (mem_univ _)⟩

/-- Deleting the seven blocks through the high point gives a length-26,
weight-five family with minimum Hamming distance at least eight. -/
theorem code_from_profile (N : Fin 32 → Finset (Fin 33))
    (hi : ∀ p q, p ≠ q → (N p ∩ N q).card ≤ 1) (p : Fin 32)
    (high : (N p).card = 7) (others : ∀ q, q ≠ p → (N q).card = 6) :
    ∃ S : Fin 31 → Finset (Fin 26),
      (∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) ∧ ∀ i, (S i).card = 5 := by
  classical
  let ground := (N p)ᶜ
  have ground_card : ground.card = 26 := by simp [ground,card_compl,high]
  let e := ground.orderEmbOfFin ground_card
  let T (i : Fin 31) := (N (p.succAbove i) \ N p)
  have room (i : Fin 31) : 5 ≤ (T i).card := by
    have := card_sdiff_add_card_inter (N (p.succAbove i)) (N p)
    have := hi _ _ (p.succAbove_ne i)
    have := others _ (p.succAbove_ne i)
    dsimp [T]
    omega
  let U (i : Fin 31) := (T i).preimage e e.injective.injOn
  have uc (i : Fin 31) : (U i).card = (T i).card := by
    unfold U
    rw [card_preimage]
    apply congrArg Finset.card
    apply filter_true_of_mem
    intro b hb
    change b ∈ Set.range (ground.orderEmbOfFin ground_card)
    rw [range_orderEmbOfFin]
    exact mem_compl.mpr (mem_sdiff.mp hb).2
  choose S sub sc using fun i => exists_subset_card_eq ((uc i).symm ▸ room i)
  refine ⟨S, ?_, sc⟩
  intro i j hij
  apply card_le_one.mpr
  intro a ha b hb
  apply e.injective
  have mem_old (i : Fin 31) (a : Fin 26) (ha : a ∈ S i) : e a ∈ N (p.succAbove i) :=
    (mem_sdiff.mp (mem_preimage.mp (sub i ha))).1
  apply card_le_one.mp (hi _ _ (p.succAbove_right_injective.ne hij))
  · exact mem_inter.mpr ⟨mem_old i a (mem_inter.mp ha).1, mem_old j a (mem_inter.mp ha).2⟩
  · exact mem_inter.mpr ⟨mem_old i b (mem_inter.mp hb).1, mem_old j b (mem_inter.mp hb).2⟩

/-- The upper-bound direction of A(26,8,5)=30. Every binary word has
weight five and every two distinct words have Hamming distance at least eight. -/
theorem packing_impossible_of_code_bound (bound : (∀ C : Finset (Fin 26 → Bool),
      (∀ x ∈ C, (Finset.univ.filter (fun k => x k = true)).card = 5) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 8 ≤ hammingDist x y) → C.card ≤ 30)) :
    ¬ ∃ S : Fin 31 → Finset (Fin 26),
      (∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) ∧ ∀ i, (S i).card = 5 := by
  classical
  rintro ⟨S, hl, hs⟩
  let word (i : Fin 31) (k : Fin 26) := decide (k ∈ S i)
  have dist (i j : Fin 31) (hne : i ≠ j) : 8 ≤ hammingDist (word i) (word j) := by
    have diff : univ.filter (fun k => word i k ≠ word j k) =
        (S i \ S j) ∪ (S j \ S i) := by
      ext k
      by_cases a : k ∈ S i <;> by_cases b : k ∈ S j <;> simp [word,a,b]
    have dis : Disjoint (S i \ S j) (S j \ S i) := by
      apply disjoint_left.mpr
      intro k h1 h2
      exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
    rw [hammingDist, diff, card_union_of_disjoint dis]
    have h1 := card_sdiff_add_card_inter (S i) (S j)
    have h2 := card_sdiff_add_card_inter (S j) (S i)
    rw [inter_comm (S j) (S i)] at h2
    have := hl i j hne
    rw [hs] at h1 h2
    omega
  have inj : Function.Injective word := by
    intro i j he
    by_contra hne
    have := dist i j hne
    simp [he] at this
  let C := univ.image word
  have wt (x) (hx : x ∈ C) : (univ.filter (fun k => x k = true)).card = 5 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have eq : univ.filter (fun k => word i k = true) = S i := by ext; simp [word]
    rw [eq, hs]
  have dc (x) (hx : x ∈ C) (y) (hy : y ∈ C) (hne : x ≠ y) : 8 ≤ hammingDist x y := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact dist _ _ (fun he => hne (congrArg word he))
  have := bound C wt dc
  simp [C,card_image_of_injective _ inj] at this


end MO99770.Bip32
end

section
open Finset
namespace MO99770.Bip32
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {P : Finset α} {L : Finset β} {R : β → Finset α}

theorem weighted_obstruction (sub : ∀ i∈L, R i ⊆ P) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (R i ∩ R j).card ≤ 1))
    (s M D t H a b : ℕ) (sizes : ∀ i∈L, 1 ≤ (R i).card ∧ (R i).card ≤ s+1 ∧ s+1-(R i).card ≤ M)
    (budget : (∑ i∈L, (s+1-(R i).card))=D)
    (dense : 6*P.card+t ≤ ∑ i∈L, (R i).card)
    (sev : P.card-1+H ≤ s*7) (eight : P.card-1+D < s*8)
    (tan : ∀ x ≤ t, a*x ≤ x.choose 2+b)
    (absurd : M*t.choose 2+b*D < a*(t*H)) : False := by
  classical
  let w := fun i => s+1-(R i).card
  let F := fun p => L.filter (fun i => p∈R i)
  let d := fun p => (F p).card
  have pencil (p) (hp : p∈P) : s*d p ≤ P.card-1 + ∑ i∈F p, w i := by
    have hsum : (∑ i∈F p, (((R i).card-1) + w i)) = (F p).card*s := by
      calc _ = ∑ _i∈F p, s := by
                  apply Finset.sum_congr rfl; intro i hi
                  have := sizes i (Finset.mem_filter.mp hi).1
                  dsimp [w]; omega
           _ = _ := by simp
    rw [Finset.sum_add_distrib] at hsum
    have h := MO65.pencil_le sub lin hp
    change (∑ i∈F p, ((R i).card-1)) ≤ P.card-1 at h
    dsimp [d]
    rw [Nat.mul_comm s]; omega
  have cap (p) (hp : p∈P) : d p ≤ 7 := by
    have h := pencil p hp
    have hsub : F p ⊆ L := Finset.filter_subset _ _
    have bound := Finset.sum_le_sum_of_subset hsub (f:=w)
    change (∑ i∈L, w i) = D at budget
    by_contra! nope
    have := Nat.mul_le_mul_left s nope
    omega
  let hi := P.filter (fun p => 7 ≤ d p)
  have high : t ≤ hi.card := by
    have h1 (p) (hp:p∈P) : d p ≤ 6 + (if 7 ≤ d p then 1 else 0) := by
      have := cap p hp; split <;> omega
    have hsum := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib] at hsum
    have trunc : (∑ p∈P, if 7 ≤ d p then 1 else 0) = hi.card := by simp [hi]
    rw [trunc,Finset.sum_const,nsmul_eq_mul] at hsum
    simp only [Nat.cast_id] at hsum
    have ds : (∑ p∈P,d p) = ∑ i∈L,(R i).card := MO65.degree_sum sub
    omega
  obtain ⟨X,hX,ht⟩ := Finset.exists_subset_card_eq high
  let x := fun i => (R i ∩ X).card
  have hW : t*H ≤ ∑ i∈L,w i*x i := by
    have bound (p) (hp:p∈X) : H ≤ ∑ i∈F p,w i := by
      obtain ⟨pP,phi⟩ := Finset.mem_filter.mp (hX hp)
      have h := pencil p pP
      have := Nat.mul_le_mul_left s phi
      omega
    have hs := Finset.sum_le_sum bound
    rw [Finset.sum_const,nsmul_eq_mul,ht] at hs
    exact hs.trans_eq (MO65.incidence_sum L R X w)
  have hP : (∑ i∈L, w i * (x i).choose 2) ≤ M*t.choose 2 := by
    have h := Finset.sum_le_sum (s:=L) (fun i hi => Nat.mul_le_mul_right ((x i).choose 2) (sizes i hi).2.2)
    rw [←Finset.mul_sum] at h
    exact h.trans (Nat.mul_le_mul_left _ ((MO65.trace_pairs_le L R X lin).trans_eq (by rw [ht])))
  have hT : a*(∑ i∈L, w i*x i) ≤ (∑ i∈L,w i*(x i).choose 2) + b*D := by
    change (∑ i∈L, w i) = D at budget
    rw [←budget,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i hi
    have hx : x i ≤ t := (Finset.card_le_card Finset.inter_subset_right).trans_eq ht
    have hh := Nat.mul_le_mul_left (w i) (tan _ hx)
    nlinarith only [hh]
  have hmul := Nat.mul_le_mul_left a hW
  omega

end MO99770.Bip32
end

section
open Finset
namespace MO99770.Bip32
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {P : Finset α} {L : Finset β} {R : β → Finset α}

private theorem tangent_finite {k x : ℕ} (hk : k=3 ∨ k=4) (hx : x ≤ 25) :
    k*x ≤ x.choose 2 + ((k+1).choose 2) ∧
    (k*x = x.choose 2 + ((k+1).choose 2) → x=k ∨ x=k+1) := by
  rcases hk with rfl|rfl <;> interval_cases x <;> decide

theorem saturation_impossible
    (sub : ∀ i∈L,R i ⊆ P) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (R i ∩ R j).card ≤ 1)) (k K E : ℕ)
    (c : (k=3 ∧ P.card=19 ∧ K=31 ∧ E=119) ∨ (k=4 ∧ P.card=25 ∧ K=32 ∧ E=155))
    (cap : L.card=K) (tot : E ≤ ∑ i∈L,(R i).card) : False := by
  classical
  have hk : k=3 ∨ k=4 := c.imp And.left And.left
  have hp : P.card ≤ 25 := by rcases c with ⟨_,h,_,_⟩|⟨_,h,_,_⟩ <;> omega
  have tangent (i) (hi:i∈L) := tangent_finite hk ((Finset.card_le_card (sub i hi)).trans hp)
  have pair := MO65.sum_pairs_le sub lin
  have all : (∑ i∈L, k*(R i).card) ≤ ∑ i∈L, ((R i).card.choose 2+(k+1).choose 2) :=
    Finset.sum_le_sum (fun i hi => (tangent i hi).1)
  have rev : (∑ i∈L, ((R i).card.choose 2+(k+1).choose 2)) ≤ ∑ i∈L, k*(R i).card := by
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,cap]
    rcases c with ⟨rfl,hp,rfl,rfl⟩|⟨rfl,hp,rfl,rfl⟩ <;> rw [hp] at pair <;> norm_num [Nat.choose] at * <;> omega
  have eqeach := (Finset.sum_eq_sum_iff_of_le (fun i hi => (tangent i hi).1)).mp (le_antisymm all rev)
  have shape (i) (hi:i∈L) := (tangent i hi).2 (eqeach i hi)
  have nsum : (∑ i∈L,(R i).card) = E := by
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,cap] at all
    rcases c with ⟨rfl,hp,rfl,rfl⟩|⟨rfl,hp,rfl,rfl⟩ <;> rw [hp] at pair <;> norm_num [Nat.choose] at * <;> omega
  have budget : (∑ i∈L,(k+1-(R i).card))=5 := by
    have hI : (∑ i∈L, ((R i).card + (k+1-(R i).card))) = L.card*(k+1) := by
      calc _ = ∑ _i∈L,(k+1) := by
                  apply Finset.sum_congr rfl; intro i hi
                  have := shape i hi; omega
           _ = _ := by simp
    rw [Finset.sum_add_distrib,cap,nsum] at hI
    rcases c with ⟨rfl,_,rfl,rfl⟩|⟨rfl,_,rfl,rfl⟩ <;> omega
  apply weighted_obstruction sub lin k 1 5 3 3 1 1 _ budget _ _ _ _ (by decide)
  · intro i hi; have := shape i hi; omega
  · rcases c with ⟨_,h,_,rfl⟩|⟨_,h,_,rfl⟩ <;> omega
  · rcases c with ⟨rfl,h,_,_⟩|⟨rfl,h,_,_⟩ <;> omega
  · rcases c with ⟨rfl,h,_,_⟩|⟨rfl,h,_,_⟩ <;> omega
  · intro x hx; interval_cases x <;> decide

theorem small_packing_impossible
    (sub : ∀ i∈L,R i ⊆ P) (lin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (R i ∩ R j).card ≤ 1))
    (p : P.card=25) (l : L.card=32) (tot : (∑ i∈L,(R i).card)=154)
    (size : ∀ i∈L,3 ≤ (R i).card ∧ (R i).card ≤ 5) : False := by
  have hI : (∑ i∈L, ((R i).card + (5-(R i).card))) = L.card*5 := by
    calc _ = ∑ _i∈L,5 := by
                apply Finset.sum_congr rfl; intro i hi
                have := size i hi; omega
         _ = _ := by simp
  rw [Finset.sum_add_distrib,tot,l] at hI
  apply weighted_obstruction sub lin 4 2 6 4 4 2 3 _ (by change (∑ i∈L, (5-(R i).card))=6; omega) (by omega) (by omega) (by omega) _ (by decide)
  · intro i hi; have := size i hi; omega
  · intro x hx; interval_cases x <;> decide

end MO99770.Bip32
end

section
namespace MO99770.Bip32
open Finset

/-- A common point of two seven-point blocks belongs to at least two further blocks.
Those blocks each lose only the common point in the two deletions. -/
theorem double_delete (R : Fin 33 → Finset (Fin 32)) (lin : (∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → (R i ∩ R j).card ≤ 1))
    (E : ∑ l, (R l).card = 193) {i j : Fin 33} (ne : i ≠ j)
    (hi : (R i).card = 7) (hj : (R j).card = 7) {p : Fin 32}
    (pi : p ∈ R i) (pj : p ∈ R j) (hp : 4 ≤ (univ.filter (fun l => p ∈ R l)).card) :
    119 ≤ ∑ l ∈ (univ.erase i).erase j, ((R l \ R i) \ (R j \ R i)).card := by
  classical
  let L := (univ.erase i).erase j
  let f (l : Fin 33) := if p ∈ R l then 1 else 0
  let D (l : Fin 33) := (R l \ R i) \ (R j \ R i)
  have hiu : i ∈ (univ : Finset (Fin 33)) := mem_univ _
  have hju : j ∈ (univ : Finset (Fin 33)) := mem_univ _
  have hj' : j ∈ (univ.erase i) := mem_erase.mpr ⟨ne.symm,hju⟩
  have rows : (∑ l ∈ L, (R l).card) = 179 := by
    have h1 := sum_erase_add univ (fun l => (R l).card) hiu
    have h2 := sum_erase_add (univ.erase i) (fun l => (R l).card) hj'
    dsimp [L]
    omega
  have extra : 2 ≤ ∑ l ∈ L, f l := by
    have h1 := sum_erase_add univ f hiu
    have h2 := sum_erase_add (univ.erase i) f hj'
    have hf : 4 ≤ ∑ l, f l := by simpa only [card_filter, f] using hp
    have fi : f i = 1 := by simp [f,pi]
    have fj : f j = 1 := by simp [f,pj]
    dsimp [L]
    omega
  have row (l : Fin 33) (hl : l ∈ L) : (R l).card + f l ≤ (D l).card + 2 := by
    obtain ⟨lj, hli⟩ := mem_erase.mp hl
    obtain ⟨li, hlu⟩ := mem_erase.mp hli
    have bi := lin l hlu i hiu li
    have bj := lin l hlu j hju lj
    let I := (R l \ R i) ∩ (R j \ R i)
    have sub : I ⊆ R l ∩ R j := by
      intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_sdiff.mp a).1,(mem_sdiff.mp b).1⟩
    have s1 := card_sdiff_add_card_inter (R l) (R i)
    have s2 : (D l).card + I.card = (R l \ R i).card := card_sdiff_add_card_inter _ _
    by_cases pl : p ∈ R l
    · have empty : I = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have eq := card_le_one_iff.mp bj (sub hx) (mem_inter.mpr ⟨pl,pj⟩)
        exact (mem_sdiff.mp (mem_inter.mp hx).1).2 (eq ▸ pi)
      have iz : I.card = 0 := by simp [empty]
      simp [f,pl]
      omega
    · have il := (card_le_card sub).trans bj
      simp [f,pl]
      omega
  have bound := sum_le_sum row
  rw [sum_add_distrib, sum_add_distrib, rows] at bound
  have cardL : L.card = 31 := by simp [L,card_erase_of_mem hj',card_erase_of_mem hiu]
  simp [sum_const, cardL] at bound
  change 119 ≤ ∑ l ∈ L, (D l).card
  omega

end MO99770.Bip32
end

section
namespace MO99770.Bip32
open Finset

/-- The 32-by-33 no-seven-block branch directly produces a forbidden
constant-weight code if 193 incidences occur. -/
theorem no_seven_blocks_produces_packing (R : Fin 33 → Finset (Fin 32))
    (lin : (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1)) (total : ∑ b, (R b).card = 193)
    (d4 : ∀ b, 4 ≤ (R b).card) (u6 : ∀ b, (R b).card ≤ 6) :
    ∃ S : Fin 31 → Finset (Fin 26), (∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) ∧ ∀ i, (S i).card = 5 := by
  classical
  let N (p : Fin 32) : Finset (Fin 33) := univ.filter fun b => p ∈ R b
  have np {p b} (hx : b ∈ N p) : p ∈ R b := (mem_filter.mp hx).2
  have hi : ∀ p q, p ≠ q → (N p ∩ N q).card ≤ 1 := by
    intro p q hpq
    apply card_le_one.mpr
    intro b hb c hc
    by_contra hbc
    have bp := np (mem_inter.mp hb).1
    have bq := np (mem_inter.mp hb).2
    have cp := np (mem_inter.mp hc).1
    have cq := np (mem_inter.mp hc).2
    exact hpq (card_le_one_iff.mp (lin b c hbc) (mem_inter.mpr ⟨bp,cp⟩) (mem_inter.mpr ⟨bq,cq⟩))
  obtain ⟨p, high, others⟩ := code_degree_profile N (fun b => (R b).card) d4 u6 total
    ((sum_degrees R).trans total) (fun p => by simpa [N] using pencil_bound lin p) hi
  exact code_from_profile N hi p high others

theorem no_seven_blocks (R : Fin 33 → Finset (Fin 32))
    (lin : (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1)) (total : ∑ b, (R b).card = 193)
    (d4 : ∀ b, 4 ≤ (R b).card) (u6 : ∀ b, (R b).card ≤ 6)
    (noCode : ¬ ∃ S : Fin 31 → Finset (Fin 26), (∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) ∧ ∀ i, (S i).card = 5) : False :=
  noCode (no_seven_blocks_produces_packing R lin total d4 u6)

theorem no_seven_blocks_of_binary_bound (bound : (∀ C : Finset (Fin 26 → Bool),
      (∀ x ∈ C, (Finset.univ.filter (fun k => x k = true)).card = 5) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 8 ≤ hammingDist x y) → C.card ≤ 30))
    (R : Fin 33 → Finset (Fin 32)) (lin : (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1)) (total : ∑ b, (R b).card = 193)
    (d4 : ∀ b, 4 ≤ (R b).card) (u6 : ∀ b, (R b).card ≤ 6) : False :=
  no_seven_blocks R lin total d4 u6 (packing_impossible_of_code_bound bound)


end MO99770.Bip32
end

section
open Finset
namespace MO99770.Bip32

private theorem large_impossible {k : ℕ} (lo : 8 ≤ k) (hi : k ≤ 32) :
    (32-k).choose 2+14*32+4*k < 4*193 := by
  interval_cases k <;> decide

theorem exclude_193 (bound : (∀ C : Finset (Fin 26 → Bool),
      (∀ x ∈ C, (Finset.univ.filter (fun k => x k = true)).card = 5) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 8 ≤ hammingDist x y) → C.card ≤ 30))
    (R : Fin 33 → Finset (Fin 32)) (lin : (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1)) (total : ∑ i,(R i).card=193)
    (rows : ∀ i,4 ≤ (R i).card) (pts : ∀ p,4 ≤ (Finset.univ.filter (fun i => p∈R i)).card) : False := by
  classical
  let P : Finset (Fin 32) := univ
  let L : Finset (Fin 33) := univ
  have hP : P.card=32 := by simp [P]
  have hL : L.card=33 := by simp [L]
  have nsub : ∀ i∈L,R i⊆P := fun i _ => subset_univ _
  have nlin : (∀ i ∈ L, ∀ j ∈ L, i ≠ j → (R i ∩ R j).card ≤ 1) := fun i _ j _ h => lin i j h
  have cap (i) : (R i).card ≤ 7 := by
    have hh := MO65.delete_bound nsub nlin (b:=i) (Finset.mem_univ _)
    change (∑ i∈L,(R i).card)=193 at total
    rw [total,hP,hL] at hh
    have hi : (R i).card ≤ 32 := (Finset.card_le_card (nsub _ (mem_univ i))).trans_eq hP
    by_contra! h; exact (large_impossible h hi).not_ge hh
  by_cases all6 : ∀ i,(R i).card ≤ 6
  · exact no_seven_blocks_of_binary_bound bound R lin total rows all6
  obtain ⟨i,hhi⟩ := not_forall.mp all6
  have ci : (R i).card=7 := by have := cap i; omega
  let Q := P \ R i
  let K := L.erase i
  let S := fun j => R j \ R i
  have hiL : i∈L := mem_univ i
  have hQ : Q.card=25 := by dsimp [Q]; rw [Finset.card_sdiff_of_subset (nsub i hiL),hP,ci]
  have hK : K.card=32 := by dsimp [K]; rw [Finset.card_erase_of_mem hiL,hL]
  have ssub : ∀j∈K,S j⊆Q := MO65.residual_subset nsub i
  have slin : (∀ i ∈ K, ∀ j ∈ K, i ≠ j → (S i ∩ S j).card ≤ 1) := MO65.residual_linear nlin i
  have Ssum : (∑ j∈K,(S j).card)=154 := by
    have lower := MO65.delete_incidence nlin hiL
    change (∑ i∈L,(R i).card) ≤ (R i).card+K.card+ ∑ j∈K,(S j).card at lower
    change (∑ i∈L,(R i).card)=193 at total
    by_contra he
    apply saturation_impossible ssub slin 4 32 155 (.inr ⟨rfl,hQ,rfl,rfl⟩) hK
    omega
  have decomp (j) (hj:j∈K) : (R j).card = (S j).card+1 := by
    have dle (j) (hj:j∈K) : (R j).card ≤ (S j).card+1 := by
      have hcard := Finset.card_sdiff_add_card_inter (R j) (R i)
      have hlin := lin j i (Finset.mem_erase.mp hj).1
      dsimp [S]; omega
    have hh := Finset.sum_erase_add L (fun j => (R j).card) hiL
    change (∑ j∈K,(R j).card)+(R i).card=∑ j∈L,(R j).card at hh
    change (∑ j∈L,(R j).card)=193 at total
    apply (Finset.sum_eq_sum_iff_of_le dle).mp _ j hj
    rw [Finset.sum_add_distrib,Finset.sum_const,Nat.smul_one_eq_cast,Nat.cast_id,hK,Ssum]
    omega
  apply small_packing_impossible ssub slin hQ hK Ssum
  intro j hj
  have eq := decomp j hj
  refine ⟨by have := rows j; omega,?_⟩
  by_contra! bigger
  have cj : (S j).card=6 := by have := cap j; omega
  have cardj : (R j).card=7 := by omega
  have inter : (R j ∩ R i).card=1 := by
    have hh := Finset.card_sdiff_add_card_inter (R j) (R i)
    change (S j).card+(R j∩R i).card=(R j).card at hh
    omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0<(R j∩R i).card)
  have lower := double_delete R nlin total (Finset.mem_erase.mp hj).1.symm ci cardj
    (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hp).1 (pts p)
  let T := Q \ S j
  let J := K.erase j
  have hT : T.card=19 := by dsimp [T]; rw [Finset.card_sdiff_of_subset (ssub _ hj),hQ,cj]
  have hJ : J.card=31 := by dsimp [J]; rw [Finset.card_erase_of_mem hj,hK]
  exact saturation_impossible (MO65.residual_subset ssub j) (MO65.residual_linear slin j)
    3 31 119 (.inl ⟨rfl,hT,rfl,rfl⟩) hJ lower

end MO99770.Bip32
end

section
/-! The two balanced cases and the 64-vertex deletion inequality assemble
into a bound for the exact bipartite packing recurrence of MO 99770. -/
namespace MO65Cap
open Finset MO99770.Bip32
open scoped Classical

theorem dual {a b : ℕ} (R : (Fin b → Finset (Fin a))) (h : (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1)) :
    (∀ i j, i ≠ j → ((fun p => Finset.univ.filter (fun i => p ∈ R i)) i ∩ (fun p => Finset.univ.filter (fun i => p ∈ R i)) j).card ≤ 1) ∧ ∑ p, ((fun p => Finset.univ.filter (fun i => p ∈ R i)) p).card = ∑ i,(R i).card := by
  refine ⟨?_,MO99770.Bip32.sum_degrees R⟩
  have lin : (∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → (R i ∩ R j).card ≤ 1) := fun i _ j _ h' => h i j h'
  exact fun i j hn => MO65.dual_linear (P:=univ) lin i (mem_univ _) j (mem_univ _) hn

theorem min_rows {a b : ℕ} (order : a+b=65) (R : (Fin b → Finset (Fin a)))
    (lin : (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1)) (score : ∑ i,(R i).card=193) (bound : (∀ a b : ℕ, a+b=64 → ∀ R : Fin b → Finset (Fin a),
      (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1) → ∑ i, (R i).card ≤ 189)) :
    ∀ i, 4 ≤ (R i).card := by
  classical
  cases b with
  | zero => intro i; exact i.elim0
  | succ b =>
    intro i
    let S : (Fin b → Finset (Fin a)) := fun j => R (i.succAbove j)
    have valid : (∀ i j, i ≠ j → (S i ∩ S j).card ≤ 1) :=
      fun j k h => lin _ _ (fun e => h (Fin.succAbove_right_injective e))
    have le := bound a b (by omega) S valid
    have s := Fin.sum_univ_succAbove (fun j => (R j).card) i
    change (∑ j, (R j).card) = (R i).card + ∑ j, (S j).card at s
    omega

theorem ordered {a b : ℕ} (order : a+b=65) (ab : a ≤ b) (R : (Fin b → Finset (Fin a)))
    (lin : (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1)) (score : ∑ i,(R i).card=193) (bound : (∀ a b : ℕ, a+b=64 → ∀ R : Fin b → Finset (Fin a),
      (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1) → ∑ i, (R i).card ≤ 189))
    (code : (∀ C : Finset (Fin 26 → Bool),
      (∀ x ∈ C, (Finset.univ.filter (fun k => x k = true)).card = 5) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 8 ≤ hammingDist x y) → C.card ≤ 30)) : False := by
  classical
  have minB := min_rows order R lin score bound
  have nz : 0<b := by omega
  have lower : 4 ≤ a := calc
    4 ≤ (R ⟨0,nz⟩).card := minB _
    _ ≤ a := by simpa using Finset.card_le_card (Finset.subset_univ (R ⟨0,nz⟩))
  have L : (∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → (R i ∩ R j).card ≤ 1) := fun i _ j _ ne => lin i j ne
  have pairs := MO65.sum_pairs_le (P:=(univ : Finset (Fin a))) (L:=univ) (B:=R)
    (fun _ _ => subset_univ _) L
  have weight := Finset.sum_le_sum (s:=(univ : Finset (Fin b)))
    (fun i _ => MO65.lean_five (R i).card)
  rw [← Finset.mul_sum,score,Finset.sum_add_distrib] at weight
  simp only [Finset.card_univ,Fintype.card_fin,Finset.sum_const,nsmul_eq_mul] at pairs weight
  have rb : b=65-a := by omega
  have w : 5*193 ≤ (∑ i,(R i).card.choose 2) + 15*b := by
    simpa [Nat.mul_comm] using weight
  have v : 5*193 ≤ a.choose 2+15*b := w.trans (Nat.add_le_add_right pairs _)
  rcases MO65.small_side lower (by omega) (by simpa only [← rb] using v) with ha|ha
  · subst a
    exact MO65.impossible31 (P := (univ : Finset (Fin 31))) (L:=univ) (B:=R) (by simp)
      (by simpa using (show b=34 by omega)) score (fun _ _ => subset_univ _) L (fun i _ => minB i)
  · subst a
    have hb : b=33 := by omega
    subst b
    have ⟨dualLin,s⟩ := dual R lin
    exact exclude_193 code R lin score minB (min_rows (by decide : 33+32=65) (fun p => Finset.univ.filter (fun i => p ∈ R i)) dualLin
      (s.trans score) bound)

theorem impossible {a b : ℕ} (order : a+b=65) (R : (Fin b → Finset (Fin a)))
    (lin : (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1)) (score : ∑ i,(R i).card=193) (bound : (∀ a b : ℕ, a+b=64 → ∀ R : Fin b → Finset (Fin a),
      (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1) → ∑ i, (R i).card ≤ 189))
    (code : (∀ C : Finset (Fin 26 → Bool),
      (∀ x ∈ C, (Finset.univ.filter (fun k => x k = true)).card = 5) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 8 ≤ hammingDist x y) → C.card ≤ 30)) : False := by
  by_cases ab : a ≤ b
  · exact ordered order ab R lin score bound code
  · obtain ⟨dl,ds⟩ := dual R lin
    exact ordered (by omega) (by omega : b ≤ a) (fun p => Finset.univ.filter (fun i => p ∈ R i)) dl (ds.trans score) bound code

end MO65Cap
end

section
namespace MO65Cap
open Finset

/-- The recursive maximum is both an upper bound for every packing and the
score of a packing, including when a part of the bipartition is empty. -/
theorem packing_bounds (pack : (a b : ℕ) → Finset (Finset (Fin a)) → ℕ)
    (z : ∀ a C, pack a 0 C = 0)
    (s : ∀ a b C, pack a (b+1) C =
      (Finset.univ.filter (fun x : Finset (Fin a) => ∀ y ∈ C, (x ∩ y).card ≤ 1)).sup
        (fun x => x.card + pack a b (insert x C))) :
    let cap (n : ℕ) := (Finset.range (n+1)).sup (fun a => pack a (n-a) ∅)
    (∀ n a b, a+b=n → ∀ R : Fin b → Finset (Fin a),
      (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1) → ∑ i, (R i).card ≤ cap n) ∧
    (∀ n, ∃ a b, a+b=n ∧ ∃ R : Fin b → Finset (Fin a),
      (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1) ∧ ∑ i, (R i).card = cap n) := by
  let options {a : ℕ} (C : Finset (Finset (Fin a))) : Finset (Finset (Fin a)) :=
    univ.filter fun x => ∀ y ∈ C, (x ∩ y).card ≤ 1
  let valid {a b : ℕ} (C : Finset (Finset (Fin a))) (R : Fin b → Finset (Fin a)) : Prop :=
    (∀ i, R i ∈ options C) ∧ ∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1
  have mem_options {a : ℕ} {C : Finset (Finset (Fin a))} {x : Finset (Fin a)} :
      x ∈ options C ↔ ∀ y ∈ C, (x ∩ y).card ≤ 1 := by simp [options]
  have valid_cons {a b : ℕ} {C : Finset (Finset (Fin a))} {x : Finset (Fin a)} {R : Fin b → Finset (Fin a)} :
      valid C (Fin.cons x R) ↔ x ∈ options C ∧ valid (insert x C) R := by
    have hz (i : Fin b) : (0 : Fin (b+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp only [valid, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, mem_options,
      Finset.mem_insert, forall_eq_or_imp, Fin.succ_ne_zero, hz, true_and,
      Fin.succ_inj, ne_eq, not_false_eq_true, not_true_eq_false, false_implies, true_implies]
    constructor
    · rintro ⟨⟨hx, hR⟩, h⟩
      exact ⟨hx, ⟨fun i => ⟨by simpa [Finset.inter_comm] using h.1 i, hR i⟩, fun i => (h.2 i).2⟩⟩
    · rintro ⟨hx, ⟨hr, hR⟩⟩
      exact ⟨⟨hx, fun i => (hr i).2⟩, ⟨fun i => by simpa [Finset.inter_comm] using (hr i).1,
        fun i => ⟨(hr i).1, hR i⟩⟩⟩
  have score_le_pack {a b : ℕ} {C : Finset (Finset (Fin a))} {R : Fin b → Finset (Fin a)} (h : valid C R) :
      ∑ i, (R i).card ≤ pack a b C := by
    induction b generalizing C with
    | zero => simp [z]
    | succ b ih =>
      obtain ⟨x, S, rfl⟩ := (Fin.exists_fin_succ_pi (P := fun f => f = R)).mp ⟨R, rfl⟩
      have hv := valid_cons.mp h
      rw [Fin.sum_univ_succ, s]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact Finset.le_sup_of_le hv.1 (Nat.add_le_add_left (ih hv.2) x.card)
  have pack_attained (a b : ℕ) (C : Finset (Finset (Fin a))) :
      ∃ R : Fin b → Finset (Fin a), valid C R ∧ ∑ i, (R i).card = pack a b C := by
    induction b generalizing C with
    | zero => exact ⟨Fin.elim0, ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩, by simp [z]⟩
    | succ b ih =>
      have empty : (∅ : Finset (Fin a)) ∈ options C := mem_options.mpr (by simp)
      obtain ⟨x, hx, he⟩ := Finset.sup_mem_of_nonempty
        (f := fun y => y.card + pack a b (insert y C)) ⟨_, empty⟩
      obtain ⟨R, hR, heR⟩ := ih (insert x C)
      exact ⟨Fin.cons x R, valid_cons.mpr ⟨hx,hR⟩, by
        simpa [Fin.sum_univ_succ, heR, s, options] using he⟩
  constructor
  · intro n a b horder R hR
    have hs := score_le_pack (C := ∅) (R := R) ⟨by simp [options], hR⟩
    exact Finset.le_sup_of_le (b := a) (Finset.mem_range.mpr (by omega))
      (by simpa [show n-a=b by omega] using hs)
  · intro n
    obtain ⟨a,ha,he⟩ := Finset.sup_mem_of_nonempty (s := range (n+1))
      (f := fun a => pack a (n-a) ∅) ⟨0, by simp⟩
    have hall := Finset.mem_range.mp ha
    obtain ⟨R,hr,hs⟩ := pack_attained a (n-a) ∅
    exact ⟨a,n-a,by omega,R,hr.2,hs.trans he⟩

end MO65Cap
end

namespace MO65Cap
/-- The packing recurrence at order 65 has value at most 192 under the two
published finite upper bounds. Its proof needs no order-65 witness. -/
theorem upper65 :
  let pack (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
    Nat.rec (fun _ => 0)
      (fun _ prev used =>
        (Finset.univ.filter (fun x : Finset (Fin a) =>
          ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b
  let bound (n : ℕ) := (Finset.range (n+1)).sup (fun a => pack a (n-a) ∅)
  bound 64 ≤ 189 → (∀ C : Finset (Fin 26 → Bool),
      (∀ x ∈ C, (Finset.univ.filter (fun k => x k = true)).card = 5) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 8 ≤ hammingDist x y) → C.card ≤ 30) → bound 65 ≤ 192 := by
  let pack (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
    Nat.rec (fun _ => 0)
      (fun _ prev used =>
        (Finset.univ.filter (fun x : Finset (Fin a) =>
          ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b
  let bound (n : ℕ) := (Finset.range (n+1)).sup (fun a => pack a (n-a) ∅)
  change bound 64 ≤ 189 → _ → bound 65 ≤ 192
  intro h64 hcode
  obtain ⟨score,best⟩ := packing_bounds pack (by intros; rfl) (by intros; rfl)
  by_contra! big
  obtain ⟨a,b,order,R,lin,high⟩ := best 65
  change (∑ i,(R i).card) = bound 65 at high
  change 192 < bound 65 at big
  obtain ⟨S,_,sc,ls⟩ := MO65.trim_rows R (M:=193) (by omega) lin
  exact impossible order S ls sc (fun a b h R lin => (score 64 a b h R lin).trans h64) hcode
end MO65Cap

namespace OMA.R_mo_99770_R1
open SimpleGraph OMA.S_mo_99770
open scoped SimpleGraph

private theorem girth_of_test {n : ℕ} (E : Finset (Sym2 (Fin n)))
    (test : ∀ k : Fin 3, ∀ f : Fin (k.val+3) → Fin n, Function.Injective f →
      ∃ u v, ((u-v).val = 1 ∨ (v-u).val = 1) ∧ s(f u, f v) ∉ E) :
    HasGirthAtLeastSix (SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin n)))) := by
  let G := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin n)))
  intro v w hw
  by_contra small
  have lo := hw.three_le_length
  let k : Fin 3 := ⟨w.length-3,by omega⟩
  have hk : w.length = k.val+3 := by dsimp [k]; omega
  have hc : SimpleGraph.cycleGraph (k.val+3) ⊑ G :=
    (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < k.val+3)).mpr ⟨v,w,hw,hk⟩
  obtain ⟨f,hf⟩ := SimpleGraph.isContained_iff_exists_le_comap.mp hc
  obtain ⟨u,v,hedge,absent⟩ := test k f f.injective
  exact absent (hf (SimpleGraph.cycleGraph_adj'.mpr hedge)).1

/-- Every simple bipartite graph of girth at least six is bounded by the
maximum score of the rectangle-free packing recurrence over all part sizes. -/
def H1 : Prop :=
  let pack (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
    Nat.rec (fun _ => 0)
      (fun _ prev used =>
        (Finset.univ.filter (fun x : Finset (Fin a) =>
          ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b
  let bound (n : ℕ) := (Finset.range (n+1)).sup (fun a => pack a (n-a) ∅)
  ∀ n (G : SimpleGraph (Fin n)), HasGirthAtLeastSix G → G.Colorable 2 →
    G.edgeSet.ncard ≤ bound n

/-- A finite edge list passes the short-cycle and Moore-equality order tests.
Its edge count can beat the recurrence directly, or at order 65 it can use
the two published finite bounds together with at least 193 edges. -/
def H2 : Prop :=
  let pack (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
    Nat.rec (fun _ => 0)
      (fun _ prev used =>
        (Finset.univ.filter (fun x : Finset (Fin a) =>
          ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b
  let bound (n : ℕ) := (Finset.range (n+1)).sup (fun a => pack a (n-a) ∅)
  ∃ (n : ℕ) (E : Finset (Sym2 (Fin n))),
    decide (0 < n ∧
      (∀ q : Fin (n+1), 1 ≤ q.val → n = 2*(q.val^2+q.val+1) →
        bound n < (q.val+1)*(q.val^2+q.val+1)) ∧
      (∀ e ∈ E, ¬e.IsDiag) ∧
      (∀ k : Fin 3, ∀ f : Fin (k.val+3) → Fin n, Function.Injective f →
        ∃ u v, ((u-v).val = 1 ∨ (v-u).val = 1) ∧ s(f u, f v) ∉ E) ∧
      (bound n < E.card ∨ decide (n = 65 ∧ 193 ≤ E.card ∧ bound 64 ≤ 189 ∧
        decide (∀ C ∈ (Finset.univ : Finset (Finset (Fin 26 → Bool))),
          (∀ x ∈ C, (Finset.univ.filter (fun k => x k = true)).card = 5) →
          (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 8 ≤ hammingDist x y) → C.card ≤ 30) = true) = true)) = true

theorem main : H1 → H2 → type_of% @OMA.S_mo_99770.main := by
  intro bound candidate
  obtain ⟨n,E,passed⟩ := candidate
  obtain ⟨hn,_,hloop,hshort,hbig⟩ := of_decide_eq_true passed
  let pack (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
    Nat.rec (fun _ => 0)
      (fun _ prev used =>
        (Finset.univ.filter (fun x : Finset (Fin a) =>
          ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b
  let cap (n : ℕ) := (Finset.range (n+1)).sup (fun a => pack a (n-a) ∅)
  have large : cap n < E.card := by
    rcases hbig with old | special
    · exact old
    · obtain ⟨rfl, edges, small64, code⟩ := of_decide_eq_true special
      have up : cap 65 ≤ 192 := MO65Cap.upper65 small64 (fun C => of_decide_eq_true code C (Finset.mem_univ C))
      omega
  let G := SimpleGraph.fromEdgeSet (↑E : Set (Sym2 (Fin n)))
  have hg : HasGirthAtLeastSix G := girth_of_test E hshort
  have edges : G.edgeSet = ↑E := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
    exact ⟨And.left,fun h => ⟨h,hloop e h⟩⟩
  refine ⟨n,hn,?_⟩
  intro H hH hb
  have lower := hH.2 G hg
  rw [edges, Set.ncard_coe_finset] at lower
  exact (not_lt_of_ge ((lower.trans (bound n H hH.1 hb)))) large

end OMA.R_mo_99770_R1
