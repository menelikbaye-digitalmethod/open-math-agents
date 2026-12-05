import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2

/-! The prime-square multiplier in the exponent-eleven case of Erdős 1052.

The geometric-component split and the prime-or-square classification are due to
VestigeClub, PR 49794. The prime-successor forest builds on studer's bounds and
the accepted nine-prime cancellation in PR 41536. For a prime square the outer
component has an exact weight just below 1 + 1/B. Its first nine dyadic levels
have a gap. A telescoping bound on all larger vertices is too small to fill it.
Consequently the square case above the original cutoff is empty, and the odd
multiplier of the exponent must be prime.
-/

/- Finite first-order mass certificate for the square-multiplier, three-free component.
Masses are integers in units of 1/512. The only sieve used is constant on p = 5 modulo 6. -/
namespace OMA.ElevenSquareDyadic

def divisors : List ℕ := [3,5,7,13,17,97,241,257,673]
def live (j d : ℕ) : Bool :=
  divisors.all fun ell => 2^(40+j)%ell != d%ell

private theorem small_periods : ∀ell∈divisors, 1<ell ∧ ell≤673 ∧ 2^48 ≡ 1 [MOD ell] := by
  decide +kernel

/-- A prime q with the indicated dyadic form passes every test, even as the exponent
of B varies. The equality avoids subtraction at all boundaries. -/
theorem live_of_prime {p j d q : ℕ} (res : p%6=5) (pr : q.Prime) (large : 673<q)
    (shape : q+d=2^(8*p+j)) : live j d=true := by
  apply List.all_eq_true.mpr
  intro ell h
  obtain ⟨el,eu,period⟩ := small_periods _ h
  apply bne_iff_ne.mpr
  intro eq
  have power : 2^(8*p+j) ≡ 2^(40+j) [MOD ell] := calc
    _ = (2^48)^(p/6) * 2^(40+j) := by
      rw [←pow_mul,←pow_add]
      congr 1
      omega
    _ ≡ 1^(p/6)*2^(40+j) [MOD ell] := (period.pow (p/6)).mul_right _
    _ = _ := by simp
  have collision : q+d ≡ 0+d [MOD ell] := by rw [shape,zero_add]; exact power.trans eq
  have dv := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' d collision)
  rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega

end OMA.ElevenSquareDyadic

/- The level-nine mass dichotomy directly for subsets of the possible normalized vertices. -/
namespace OMA.ElevenSquareDyadic
abbrev Vertex := ℕ × ℕ

def table : List Vertex :=
  [(9,481),(9,385),(9,265),(9,1),(8,129),(8,33),(8,3),
   (7,115),(7,97),(7,1),(6,57),(6,33),(5,25),(4,15),(4,3),
   (3,7),(3,1),(2,3),(1,1)]
def nodes : Finset Vertex := table.toFinset

def edge (child parent : Vertex) : Prop :=
  ∃ k ∈ Finset.Icc 1 9, parent = (child.1+k,2^k*child.2+1)

private theorem edge_check (u v : Vertex) :
    edge u v ↔ u.1<v.1 ∧ v.1≤u.1+9 ∧ v.2=2^(v.1-u.1)*u.2+1 := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨k1,k9⟩ := Finset.mem_Icc.mp hk
    simp
    omega
  · rintro ⟨lo,hi,d⟩
    exact ⟨v.1-u.1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Prod.ext (by simp; omega) d⟩

instance (u v : Vertex) : Decidable (edge u v) :=
  decidable_of_iff' _ (edge_check u v)

private def canAdd (A : Finset Vertex) (v : Vertex) : Bool :=
  decide (v.2=1 ∨ ∃u∈A, edge u v ∧ ∀w∈A, ¬edge u w)

private def selections : List Vertex → List (Finset Vertex)
  | [] => [∅]
  | v::xs => (selections xs).flatMap (fun A => if canAdd A v then [A,insert v A] else [A])

private theorem selections_complete (xs : List Vertex)
    (order : xs.Pairwise (fun v u => u.1≤v.1)) (S : Finset Vertex) (sub : S⊆xs.toFinset)
    (anc : ∀v∈S,v.2≠1 → ∃u∈S,edge u v)
    (unique : ∀u∈S,∀v∈S,∀w∈S,edge u v → edge u w → v=w) : S∈selections xs := by
  induction xs generalizing S with
  | nil =>
    have eq : S=∅ := Finset.subset_empty.mp (by simpa using sub)
    simp [selections,eq]
  | cons v xs ih =>
    obtain ⟨ord,tail⟩ := List.pairwise_cons.mp order
    have rep {u : Vertex} (hu : u∈S) (ne : u≠v) : u∈xs := by
      exact (List.mem_cons.mp (List.mem_toFinset.mp (sub hu))).resolve_left ne
    rw [selections]
    by_cases yes : v∈S
    · let A := S.erase v
      have ht : A⊆xs.toFinset := by
        intro u hu
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hu
        exact List.mem_toFinset.mpr (rep mem ne)
      have lifted : ∀u∈A,u.2≠1 → ∃c∈A,edge c u := by
        intro u hu nu
        obtain ⟨c,hc,hcu⟩ := anc u (Finset.mem_of_mem_erase hu) nu
        have lower := (edge_check c u).mp hcu |>.1
        have present := ord _ (List.mem_toFinset.mp (ht hu))
        have cv : c≠v := by rintro rfl; omega
        exact ⟨c,Finset.mem_erase.mpr ⟨cv,hc⟩,hcu⟩
      have sel := ih tail A ht lifted (fun u hu x hx y hy => unique u
        (Finset.mem_of_mem_erase hu) x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      have add : canAdd A v = true := by
        apply decide_eq_true
        by_cases root : v.2=1
        · exact Or.inl root
        · obtain ⟨u,hu,hv⟩ := anc v yes root
          have lt := (edge_check _ _).mp hv |>.1
          have uv : u≠v := by rintro rfl; omega
          refine Or.inr ⟨u,Finset.mem_erase.mpr ⟨uv,hu⟩,hv,?_⟩
          intro w hw ew
          have eq := unique _ hu _ yes _ (Finset.mem_of_mem_erase hw) hv ew
          exact (Finset.mem_erase.mp hw).1 eq.symm
      refine List.mem_flatMap.mpr ⟨A,sel,?_⟩
      simp [add,A,Finset.insert_erase yes]
    · have hs : S⊆xs.toFinset := fun u hu => List.mem_toFinset.mpr (rep hu (fun eq => yes (eq ▸ hu)))
      refine List.mem_flatMap.mpr ⟨S,ih tail S hs anc unique,?_⟩
      split <;> simp

private def mass (S : Finset Vertex) := ∑v∈S,2^(9-v.1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem table_sums : (selections table).all (fun S => decide (mass S ≤ 503 ∨ 512 ≤ mass S)) := by
  decide +kernel

theorem mass_gap_table {S : Finset (ℕ×ℕ)} (sub : S⊆nodes)
    (anc : ∀v∈S,v.2≠1 → ∃u∈S,edge u v)
    (unique : ∀u∈S,∀v∈S,∀w∈S,edge u v → edge u w → v=w) :
    (∑v∈S,2^(9-v.1))≤503 ∨ 512≤(∑v∈S,2^(9-v.1)) := by
  exact of_decide_eq_true (List.all_eq_true.mp table_sums _
    (selections_complete table (by decide +kernel) S sub anc unique))

end OMA.ElevenSquareDyadic

/- Prime factorizations and unique dyadic coordinates below the search threshold. -/

namespace OMA.ElevenSquarePhysical
open Finset ElevenSquareDyadic
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Distinct odd prime factors above the floor cannot occur together in the low band. -/
theorem next_form {U : Finset ℕ} {B q : ℕ} (big : 1024 ≤ B)
    (pr : ∀ t∈U, t.Prime ∧ t≠2) (lower : ∀ t∈U, B<t)
    (closed : ∀ r∈U,∀ t,t.Prime → t≠2 → t∣r+1 → t∈U)
    (square : ∀ r∈U,∀ t,t.Prime → t≠2 → ¬t^2∣r+1)
    (hq : q∈U) (near : q<1024*(B-1)) :
    (∃ e, q+1=2^e) ∨
    ∃ r∈U, ∃ k : ℕ, r<q ∧ k%2=1 ∧ q+1=2^k*r := by
  classical
  by_cases has : ∃ r, r.Prime ∧ r≠2 ∧ r∣q+1
  swap
  · exact Or.inl (two_pow_of_no_odd_prime (fun t hp ne dv => has ⟨t,hp,ne,dv⟩))
  obtain ⟨r,rp,r2,rd⟩ := has
  have inside := closed q hq r rp r2 rd
  have rlo := lower r inside
  have same (t : ℕ) (tp : t.Prime) (t2 : t≠2) (td : t∣q+1) : t=r := by
    by_contra different
    have tlo := lower t (closed q hq t tp t2 td)
    have both := (tp.coprime_iff_not_dvd.mpr fun h => different ((Nat.prime_dvd_prime_iff_eq tp rp).mp h)).mul_dvd_of_dvd_of_dvd td rd
    have le := Nat.le_of_dvd (by omega : 0<q+1) both
    have cap : 1024*(B-1) ≤ 1024*B := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have bound := Nat.mul_le_mul (show 1024≤t by omega) (show B+1≤r by omega)
    omega
  obtain ⟨k,j,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1≠0) same
  have small : j<2 := by
    by_contra! h
    exact square q hq r rp r2 (eq ▸ ((pow_dvd_pow r h).trans (dvd_mul_left _ _)))
  have jne : j≠0 := by
    rintro rfl
    rw [eq,pow_zero,mul_one] at rd
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow rd))
  have one : j=1 := by omega
  rw [one,pow_one] at eq
  have pos : 0<k := by
    by_contra! zero
    have k0 : k=0 := by omega
    rw [k0,pow_zero,one_mul] at eq
    have qo := (pr q hq).1.odd_of_ne_two (pr q hq).2
    have ro := rp.odd_of_ne_two r2
    obtain ⟨x,hx⟩ := qo
    obtain ⟨y,hy⟩ := ro
    omega
  have grows := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega))
  have below : r<q := by norm_num only [pow_one] at grows; omega
  have modone (t : ℕ) (ht : t∈U) : t%3=1 := by
    have tl := lower t ht
    have tp := (pr t ht).1
    have nz : t%3≠0 := by
      intro z
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three tp).mp (Nat.dvd_of_mod_eq_zero z)
      omega
    have nt : t%3≠2 := by
      intro bad
      have h3 := closed t ht 3 Nat.prime_three (by decide) (Nat.dvd_of_mod_eq_zero (by omega))
      have := lower 3 h3
      omega
    omega
  refine Or.inr ⟨r,inside,k,below,?_,eq⟩
  by_contra! even
  have k2 : k=2*(k/2) := by omega
  have modpow : 2^k ≡ 1 [MOD 3] := by
    calc 2^k = (2^2)^(k/2) := by rw [←pow_mul,←k2]
         _ ≡ 1^(k/2) [MOD 3] := (by decide : 2^2 ≡ 1 [MOD 3]).pow _
         _ = 1 := one_pow _
  have mul := modpow.mul (show r ≡ 1 [MOD 3] from modone r inside)
  change (2^k*r)%3=(1*1)%3 at mul
  rw [←eq] at mul
  have mq := modone q hq
  omega

/-- A low-band value uniquely determines its dyadic level and its positive offset. -/
theorem shape_unique {B q j d i u : ℕ} (bd : d<B) (bu : u<B)
    (x : q+d = 2^j*B) (y : q+u = 2^i*B) : (j,d)=(i,u) := by
  have eq : 2^j=2^i := by
    rcases lt_trichotomy (2^j) (2^i) with lt|h|gt
    · have le := Nat.mul_le_mul_right B (show 2^j+1≤2^i by omega)
      rw [Nat.add_mul,one_mul] at le
      omega
    · exact h
    · have le := Nat.mul_le_mul_right B (show 2^i+1≤2^j by omega)
      rw [Nat.add_mul,one_mul] at le
      omega
  have same := Nat.pow_right_injective (by decide : 1<2) eq
  rw [eq] at x
  have du : d=u := by omega
  exact Prod.ext same du

/-- A positive offset smaller than the dyadic scale puts every low value below level ten. -/
theorem shape_level {B q j d : ℕ} (b : 1024≤B) (near : q<1024*(B-1))
    (dlt : d<2^j) (eq : q+d=2^j*B) : j≤9 := by
  by_contra! large
  have pow := Nat.pow_le_pow_right (by decide : 0<2) (show 10≤j by omega)
  norm_num only [Nat.reducePow] at pow
  have le := Nat.mul_le_mul_right (B-1) pow
  have id : 2^j*B = 2^j*(B-1)+2^j := by
    nth_rw 1 [show B=B-1+1 by omega]
    ring
  omega

end OMA.ElevenSquarePhysical

/- Every prime below the dyadic cutoff lies at one of the explicitly certified vertices. -/
namespace OMA.ElevenSquarePhysical
open Finset ElevenSquareDyadic

private theorem vertex_info : ∀ v∈nodes, 1≤v.1 ∧ v.1≤9 ∧ 0<v.2 ∧ v.2<2^v.1 ∧ v.2≤512 := by
  decide +kernel

private theorem roots_checked : ∀ j∈range 10, 1≤j → live j 1=true → (j,1)∈nodes := by
  decide +kernel

private theorem edges_checked : ∀u∈nodes, ∀k∈range 10, k%2=1 →
    u.1+k≤9 → live (u.1+k) (2^k*u.2+1)=true → (u.1+k,2^k*u.2+1)∈nodes := by
  decide +kernel

/-- A coordinate carries either a Mersenne root or its actual ordinary predecessor. -/
theorem covered {U : Finset ℕ} {p B : ℕ} (base : B=2^(8*p)) (res : p%6=5) (big : 1024≤B)
    (pr : ∀ t∈U, t.Prime ∧ t≠2) (lower : ∀ t∈U, B<t)
    (closed : ∀ r∈U,∀ t,t.Prime → t≠2 → t∣r+1 → t∈U)
    (square : ∀ r∈U,∀ t,t.Prime → t≠2 → ¬t^2∣r+1) :
    ∀ q∈U, q<1024*(B-1) → ∃v∈nodes, q+v.2=2^v.1*B ∧
      (v.2=1 ∨ ∃u∈nodes, ∃r∈U, r+u.2=2^u.1*B ∧ edge u v) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq near
    have qlo := lower q hq
    have qp := (pr q hq).1
    rcases next_form big pr lower closed square hq near with mer|next
    · obtain ⟨e,qe⟩ := mer
      have eg : 8*p<e := by
        by_contra! bad
        have small := Nat.pow_le_pow_right (by decide : 0<2) bad
        omega
      let j := e-8*p
      have je : 8*p+j=e := by dsimp [j]; omega
      have pos : 1≤j := by dsimp [j]; omega
      have eq : q+1=2^j*B := by rw [base,←pow_add,Nat.add_comm j (8*p),je,qe]
      have dlt : 1<2^j := Nat.one_lt_pow (by omega) (by decide)
      have hi := shape_level big near dlt eq
      have ok := live_of_prime (j:=j) (d:=1) res qp (by omega) (by rw [je,qe])
      exact ⟨(j,1),roots_checked j (mem_range.mpr (by omega)) pos ok,eq,Or.inl rfl⟩
    · obtain ⟨r,hr,k,rq,odd,eq⟩ := next
      obtain ⟨u,hu,shape,_⟩ := ih r rq hr (by omega)
      obtain ⟨_,uj,ud,du,_⟩ := vertex_info u hu
      have kp : 0<k := by omega
      have pw : 1<2^k := Nat.one_lt_pow (by omega) (by decide)
      have dlt : 2^k*u.2+1<2^(u.1+k) := by
        rw [pow_add,mul_comm (2^u.1)]
        have m := Nat.mul_le_mul_left (2^k) (show u.2+1≤2^u.1 by omega)
        rw [Nat.mul_add,mul_one] at m
        omega
      have shaped : q+(2^k*u.2+1)=2^(u.1+k)*B := calc
        q+(2^k*u.2+1) = (q+1)+2^k*u.2 := by omega
        _ = 2^k*(r+u.2) := by rw [eq,Nat.mul_add]
        _ = 2^(u.1+k)*B := by rw [shape,pow_add]; ring
      have hi := shape_level big near dlt shaped
      have ok := live_of_prime (j:=u.1+k) (d:=2^k*u.2+1) res qp (by omega) (by
        rw [shaped,base,←pow_add,add_comm (u.1+k)])
      have mem := edges_checked u hu k (mem_range.mpr (by omega)) odd hi ok
      exact ⟨_,mem,shaped,Or.inr ⟨u,hu,r,hr,shape,⟨k,mem_Icc.mpr ⟨kp,by omega⟩,rfl⟩⟩⟩

private theorem value_shape {B : ℕ} (big : 1024≤B) {v : Vertex} (hv : v∈nodes) :
    (2^v.1*B-v.2)+v.2=2^v.1*B := by
  obtain ⟨_,_,_,_,cap⟩ := vertex_info v hv
  have mul := Nat.mul_le_mul_right B (Nat.one_le_pow v.1 2 (by decide))
  simp only [one_mul] at mul
  omega

private theorem shape_near {B q : ℕ} (big : 1024≤B) {v : Vertex} (hv : v∈nodes)
    (eq : q+v.2=2^v.1*B) : q<1024*(B-1) := by
  have j := (vertex_info v hv).2.1
  have mul := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0<2) j)
  norm_num only [Nat.reducePow] at mul
  omega

private theorem edge_eq {B : ℕ} {v u : Vertex} (h : edge u v) {q r : ℕ}
    (qv : q+v.2=2^v.1*B) (ru : r+u.2=2^u.1*B) : r∣q+1 := by
  obtain ⟨k,_,rfl⟩ := h
  change q + (2^k*u.2+1) = 2^(u.1+k)*B at qv
  have eq : q+(2^k*u.2+1)=2^k*r+2^k*u.2 := by
    rw [qv,←Nat.mul_add,ru,pow_add]; ring
  exact ⟨2^k, by rw [Nat.mul_comm]; omega⟩

def val (B : ℕ) (v : Vertex) : ℕ := 2^v.1*B-v.2

def selected (B : ℕ) (U : Finset ℕ) : Finset Vertex := nodes.filter (fun v => val B v∈U)

theorem near_eq_image {U : Finset ℕ} {p B : ℕ} (base : B=2^(8*p)) (res : p%6=5) (big : 1024≤B)
    (pr : ∀ t∈U, t.Prime ∧ t≠2) (lower : ∀ t∈U, B<t)
    (closed : ∀ r∈U,∀ t,t.Prime → t≠2 → t∣r+1 → t∈U)
    (square : ∀ r∈U,∀ t,t.Prime → t≠2 → ¬t^2∣r+1) :
    U.filter (fun q => q<1024*(B-1)) = (selected B U).image (val B) := by
  ext q
  constructor
  · intro h
    obtain ⟨hq,near⟩ := mem_filter.mp h
    obtain ⟨v,hv,shape,_⟩ := covered base res big pr lower closed square q hq near
    have same : val B v=q := by unfold val; omega
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,same ▸ hq⟩,same⟩
  · intro h
    obtain ⟨v,mem,rfl⟩ := mem_image.mp h
    obtain ⟨hv,hq⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨hq,shape_near big hv (value_shape big hv)⟩

theorem selected_gap {U : Finset ℕ} {p B : ℕ} (base : B=2^(8*p)) (res : p%6=5) (big : 1024≤B)
    (pr : ∀ t∈U, t.Prime ∧ t≠2) (lower : ∀ t∈U, B<t)
    (closed : ∀ r∈U,∀ t,t.Prime → t≠2 → t∣r+1 → t∈U)
    (unique : ∀t∈U,∀r∈U,∀s∈U,t∣r+1 → t∣s+1 → r=s)
    (square : ∀ r∈U,∀ t,t.Prime → t≠2 → ¬t^2∣r+1) :
    (∑ v∈selected B U, 2^(9-v.1))≤503 ∨ 512≤(∑ v∈selected B U, 2^(9-v.1)) := by
  apply mass_gap_table (filter_subset _ _)
  · intro v hv nonroot
    obtain ⟨listed,real⟩ := mem_filter.mp hv
    have shape : val B v+v.2=2^v.1*B := value_shape big listed
    obtain ⟨z,hz,zs,root|prev⟩ := covered base res big pr lower closed square _ real (shape_near big listed shape)
    · have a := (vertex_info v listed).2.2.2.2
      have b := (vertex_info z hz).2.2.2.2
      have same := shape_unique (by omega : v.2<B) (by omega : z.2<B) shape zs
      have zz : v=z := same
      exact (nonroot (zz ▸ root)).elim
    · have a := (vertex_info v listed).2.2.2.2
      have b := (vertex_info z hz).2.2.2.2
      have same : v=z := shape_unique (by omega) (by omega) shape zs
      obtain ⟨u,hu,r,hr,rs,link⟩ := prev
      have valr : val B u=r := by unfold val; omega
      exact ⟨u,mem_filter.mpr ⟨hu,valr ▸ hr⟩,same ▸ link⟩
  · intro u hu v hv z hz uv uz
    obtain ⟨uu,ur⟩ := mem_filter.mp hu
    obtain ⟨vv,vr⟩ := mem_filter.mp hv
    obtain ⟨zz,zr⟩ := mem_filter.mp hz
    have us : val B u+u.2=2^u.1*B := value_shape big uu
    have vs : val B v+v.2=2^v.1*B := value_shape big vv
    have zs : val B z+z.2=2^z.1*B := value_shape big zz
    have eq := unique _ ur _ vr _ zr (edge_eq uv vs us) (edge_eq uz zs us)
    rw [←eq] at zs
    have a := (vertex_info v vv).2.2.2.2
    have b := (vertex_info z zz).2.2.2.2
    exact shape_unique (by omega) (by omega) vs zs

open scoped Classical in
theorem near_mersenne_count {U : Finset ℕ} {p B : ℕ} (base : B=2^(8*p)) (res : p%6=5) (big : 1024≤B)
    (pr : ∀ t∈U, t.Prime ∧ t≠2) (lower : ∀ t∈U, B<t) :
    (U.filter (fun q => q<1024*(B-1) ∧ ∃ e:ℕ, q+1=2^e)).card ≤ 4 := by
  classical
  let roots : Finset ℕ := {1,3,7,9}
  have sub : U.filter (fun q => q<1024*(B-1) ∧ ∃ e:ℕ,q+1=2^e) ⊆ roots.image (fun j => 2^j*B-1) := by
    intro q hq
    obtain ⟨inside,near,e,qe⟩ := mem_filter.mp hq
    have qlo := lower q inside
    have eg : 8*p<e := by
      by_contra! bad
      have small := Nat.pow_le_pow_right (by decide : 0<2) bad
      omega
    let j := e-8*p
    have je : 8*p+j=e := by dsimp [j]; omega
    have pos : 1≤j := by dsimp [j]; omega
    have eq : q+1=2^j*B := by rw [base,←pow_add,Nat.add_comm j (8*p),je,qe]
    have hi := shape_level big near (Nat.one_lt_pow (by omega : j≠0) (by decide : 1<2)) eq
    have ok := live_of_prime (j:=j) (d:=1) res (pr q inside).1 (by omega) (by rw [qe,je])
    have choices : ∀j∈range 10, 1≤j → live j 1=true → j∈roots := by decide +kernel
    exact mem_image.mpr ⟨j,choices j (mem_range.mpr (by omega)) pos ok,by omega⟩
  exact (card_le_card sub).trans (card_image_le.trans (by decide : roots.card≤4))

end OMA.ElevenSquarePhysical

/- Exact physical values and level-nine weights for the surviving dyadic vertices. -/
namespace OMA.ElevenSquareWeight
open OMA.ElevenSquareDyadic Finset

def value (B : ℕ) (v : Vertex) : ℕ := 2^v.1*B-v.2

def units (B q : ℕ) : ℕ := ∑v∈nodes, if value B v=q then 2^(9-v.1) else 0

theorem node_bounds : ∀v∈nodes, v.1≤9 ∧ 0<v.2 ∧ v.2<2^v.1 := by decide +kernel

theorem value_add_offset {B : ℕ} (hB : 512<B) {v : Vertex} (hv : v∈nodes) :
    value B v+v.2=2^v.1*B := by
  have hd := (node_bounds v hv).2.2
  have mul := Nat.mul_le_mul_left (2^v.1) (show 1≤B by omega)
  simp only [Nat.mul_one] at mul
  exact Nat.sub_add_cancel (by omega)

theorem value_injective {B : ℕ} (hB : 512<B) {u v : Vertex}
    (hu : u∈nodes) (hv : v∈nodes) (eq : value B u=value B v) : u=v := by
  have bounded (v : Vertex) (h : v∈nodes) : v.2<B := by
    obtain ⟨level,_,d⟩:=node_bounds v h
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) level
    norm_num only [Nat.reducePow] at hpow
    omega
  have ux := value_add_offset hB hu
  have vx := value_add_offset hB hv
  have bu := bounded u hu
  have bv := bounded v hv
  have same : 2^u.1=2^v.1 := by
    rcases lt_trichotomy (2^u.1) (2^v.1) with lt|same|gt
    · have le := Nat.mul_le_mul_right B (show 2^u.1+1≤2^v.1 by omega)
      rw [Nat.add_mul,one_mul] at le
      omega
    · exact same
    · have le := Nat.mul_le_mul_right B (show 2^v.1+1≤2^u.1 by omega)
      rw [Nat.add_mul,one_mul] at le
      omega
  rw [same] at ux
  exact Prod.ext (Nat.pow_right_injective (by decide : 1<2) same) (by omega)

theorem units_value {B : ℕ} (hB : 512<B) {v : Vertex} (hv : v∈nodes) :
    units B (value B v)=2^(9-v.1) := by
  rw [units,Finset.sum_eq_single v]
  · simp
  · intro w hw ne
    exact if_neg (fun eq => ne (value_injective hB hw hv eq))
  · simp [hv]

theorem units_eq_zero {B q : ℕ} (hq : q∉nodes.image (value B)) : units B q=0 := by
  apply sum_eq_zero
  intro v hv
  exact if_neg (fun eq => hq (mem_image.mpr ⟨v,hv,eq⟩))

private theorem level_mul {v : Vertex} (hv : v∈nodes) : 2^(9-v.1)*2^v.1=512 := by
  rw [←pow_add,Nat.sub_add_cancel (node_bounds v hv).1]
  decide

theorem units_mul_le {B : ℕ} (hB : 512<B) (q : ℕ) : units B q*q≤512*B := by
  by_cases hq : q∈nodes.image (value B)
  · obtain ⟨v,hv,rfl⟩:=mem_image.mp hq
    rw [units_value hB hv]
    calc 2^(9-v.1)*value B v ≤ 2^(9-v.1)*(2^v.1*B) :=
           Nat.mul_le_mul_left _ (Nat.sub_le _ _)
         _ = 512*B := by rw [←Nat.mul_assoc,level_mul hv]
  · simp [units_eq_zero hq]

theorem mul_pred_le_units_succ {B : ℕ} (hB : 512<B) {v : Vertex} (hv : v∈nodes) :
    512*(B-1) ≤ units B (value B v)*(value B v+1) := by
  rw [units_value hB hv,←level_mul hv,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have eq := value_add_offset hB hv
  have d := (node_bounds v hv).2.2
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

theorem mul_pred_le_units_succ_of_mem {B q : ℕ} (hB : 512<B) (hq : q∈nodes.image (value B)) :
    512*(B-1) ≤ units B q*(q+1) := by
  obtain ⟨v,hv,rfl⟩:=mem_image.mp hq
  exact mul_pred_le_units_succ hB hv

theorem sum_image {B : ℕ} (hB : 512<B) {S : Finset Vertex} (sub : S⊆nodes) :
    (∑q∈S.image (value B), units B q)=∑v∈S,2^(9-v.1) := by
  rw [Finset.sum_image (fun u hu v hv => value_injective hB (sub hu) (sub hv))]
  exact sum_congr rfl (fun v hv => units_value hB (sub hv))

end OMA.ElevenSquareWeight

/- Dyadic mass and the contribution of the remaining prime forest to a geometric component. -/
namespace ElevenSquareDyadic
open scoped Classical
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem charge (T D : Finset ℕ) (g : ℕ → ℕ) (w V : ℕ → ℚ)
    (sub : D ⊆ T) (im : ∀ p ∈ D, g p ∈ T) (inj : Set.InjOn g D)
    (bound : ∀ p ∈ T, w p ≤ V p) (edge : ∀ p ∈ D, V p ≤ V (g p)-w (g p)) :
    ∑ p ∈ T, w p ≤ ∑ p ∈ T\D, V p := by
  classical
  have h₁ := sum_le_sum edge
  have h₂ : ∑ p ∈ D, (V (g p)-w (g p)) ≤ ∑ p ∈ T, (V p-w p) := by
    rw [←sum_image (f := fun p => V p-w p) inj]
    apply sum_le_sum_of_subset_of_nonneg
    · exact image_subset_iff.mpr im
    · intro p hp _; exact sub_nonneg.mpr (bound p hp)
  have h₃ := sum_sdiff sub (f := V)
  simp only [sum_sub_distrib] at h₁ h₂
  linarith

private def pot (Q p : ℕ) : ℚ := 2 / ((max Q p : ℕ) - 1 : ℚ)
private def tail (Q p : ℕ) : ℚ := if Q ≤ p then 1 / ((p:ℚ)+1) else 0

private theorem far_forest {Q : ℕ} (hQ : 2 ≤ Q) (T : Finset ℕ)
    (ord : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ T, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ T)
    (unique : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∑ p ∈ T, tail Q p ≤ ∑ p ∈ T.filter (fun p => ∃ k : ℕ, p+1=2^k), pot Q p := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let D := T.filter (fun p => g p ∈ T)
  have hV (p : ℕ) : 0 ≤ pot Q p := by
    have h : (2:ℕ) ≤ max Q p := hQ.trans (le_max_left ..)
    have hr : (2:ℚ) ≤ ((max Q p:ℕ):ℚ) := by exact_mod_cast h
    unfold pot; exact div_nonneg (by norm_num) (by linarith)
  have edge {p r : ℕ} (hr : 2 ≤ r) (e : 2*r ≤ p+1) : pot Q p ≤ pot Q r-tail Q r := by
    have rp : r ≤ p := by omega
    by_cases hh : Q ≤ r
    · simp only [pot, tail, if_pos hh, max_eq_right hh, max_eq_right (hh.trans rp)]
      have er : (2:ℚ)*r ≤ p+1 := by exact_mod_cast e
      have rr : (2:ℚ)≤r := by exact_mod_cast hr
      have h₁ : 2/((p:ℚ)-1) ≤ 1/((r:ℚ)-1) := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).2; linarith
      have h₂ : 1/((r:ℚ)+1) ≤ 1/((r:ℚ)-1) := by
        apply one_div_le_one_div_of_le (by linarith); linarith
      rw [show (2:ℚ)/((r:ℚ)-1)=1/(r-1:ℚ)+1/(r-1:ℚ) by ring]
      linarith
    · simp only [tail, if_neg hh, sub_zero, pot, max_eq_left (le_of_not_ge hh)]
      have h₁ : (Q:ℚ) ≤ ((max Q p:ℕ):ℚ) := by exact_mod_cast le_max_left Q p
      have h₂ : (2:ℚ) ≤ Q := by exact_mod_cast hQ
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have bound (p : ℕ) (hp : p∈T) : tail Q p ≤ pot Q p := by
    by_cases h : Q ≤ p
    · simp only [tail,pot,if_pos h,max_eq_right h]
      have hr : (2:ℚ) ≤ p := by exact_mod_cast (ord p hp).1.two_le
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2; linarith
    · simpa [tail,h] using hV p
  apply (charge T D g (tail Q) (pot Q) (filter_subset ..)
      (fun p hp => (mem_filter.mp hp).2) (by
        intro p hp r hr e
        exact unique (g p) (mem_filter.mp hp).2 p (mem_filter.mp hp).1 r (mem_filter.mp hr).1
          (hg p).1 (e ▸ (hg r).1)) bound (by
        intro p hp
        obtain ⟨hp,hgp⟩ := mem_filter.mp hp
        exact edge (ord _ hgp).1.two_le (two_mul_le (ord _ hgp).1 (ord _ hgp).2
          (ord _ hp).1 (ord _ hp).2 (hg p).1))).trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp; obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    refine mem_filter.mpr ⟨hp,two_pow_of_no_odd_prime ?_⟩
    have one : g p=1 := by
      by_contra notone
      obtain ⟨pr,odd,_⟩ := (hg p).2.2.1 notone
      exact hn (mem_filter.mpr ⟨hp,closed p hp _ pr odd (hg p).1⟩)
    intro c pr odd dvd
    exact notMem_empty c ((hg p).2.1 one c pr odd dvd)
  · exact fun p _ _ => hV p

private theorem dyad_sum (K : Finset ℕ) : (∑ k ∈ K,(1/2:ℚ)^k) ≤ 2 := by
  let n := K.sup id + 1
  have sub : K ⊆ range n := by
    intro x hx; apply mem_range.mpr
    have := le_sup (f:=id) hx
    change x ≤ K.sup id at this
    dsimp [n]; omega
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun k:ℕ => (1/2:ℚ)^k) sub (fun _ _ _ => by positivity)
  have eq := geom_sum_mul (1/2:ℚ) n
  have z : 0 ≤ (1/2:ℚ)^n := by positivity
  linarith

private theorem mers_far {A B : ℕ} (hB : B=2^A) (big : 1024≤B) (F : Finset ℕ)
    (spec : ∀ p ∈ F, 1024*(B-1) ≤ p ∧ ∃ e : ℕ, p+1=2^e) :
    ∑ p ∈ F, pot (1024*(B-1)) p ≤ 2/(512*((B:ℚ)-2)) := by
  classical
  have shape (p : ℕ) (hp : p∈F) : ∃ t : ℕ, p+1=1024*B*2^t := by
    obtain ⟨lo,e,he⟩:=spec p hp
    have high : A+10≤e := by
      by_contra! hn
      have exp : e≤A+9 := by omega
      have le := Nat.pow_le_pow_right (by decide : 0<2) exp
      rw [pow_add,←hB] at le
      norm_num at le; omega
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le high
    refine ⟨t,?_⟩; rw [he,ht,pow_add,pow_add,←hB]; ring
  let t (p:ℕ) : ℕ := if h : p∈F then (shape p h).choose else 0
  have ht (p : ℕ) (hp : p∈F) : p+1=1024*B*2^(t p) := by
    simpa [t,hp] using (shape p hp).choose_spec
  have inj : Set.InjOn t F := by
    intro p hp q hq eq; have a := ht p hp; rw [eq,←ht q hq] at a; omega
  let c : ℚ := 2/(1024*((B:ℚ)-2))
  have br : (1024:ℚ)≤B := by exact_mod_cast big
  have nc : 0≤c := by dsimp [c]; apply div_nonneg (by norm_num); linarith
  have point (p:ℕ) (hp:p∈F) : pot (1024*(B-1)) p ≤ c*(1/2:ℚ)^(t p) := by
    have pos : (1:ℚ)≤(2:ℚ)^(t p) := one_le_pow₀ (by norm_num)
    have e : (p:ℚ)+1=1024*(B:ℚ)*(2:ℚ)^(t p) := by exact_mod_cast ht p hp
    have d : 0 < (p:ℚ)-1 := by nlinarith [mul_le_mul_of_nonneg_left pos (by linarith : 0≤1024*(B:ℚ))]
    simp only [pot,max_eq_right (spec p hp).1,c,div_pow,one_pow]
    rw [div_mul_div_comm, mul_one]
    apply (div_le_div_iff₀ d (mul_pos (by linarith) (by positivity))).2
    nlinarith
  calc
    _ ≤ ∑ p ∈ F, c*(1/2:ℚ)^(t p) := sum_le_sum point
    _ = c* (∑ i ∈ F.image t,(1/2:ℚ)^i) := by rw [sum_image inj,mul_sum]
    _ ≤ c*2 := mul_le_mul_of_nonneg_left (dyad_sum _) nc
    _ = _ := by dsimp [c]; field_simp; ring

private theorem forest_tail {A B : ℕ} (hB : B=2^A) (big : 1024≤B) (U : Finset ℕ)
    (ord : ∀ p ∈ U, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ U, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ U)
    (unique : ∀ q ∈ U, ∀ p ∈ U, ∀ r ∈ U, q ∣ p+1 → q ∣ r+1 → p=r)
    (few : (U.filter (fun p => p<1024*(B-1) ∧ ∃ e : ℕ, p+1=2^e)).card≤4) :
    ∑ p ∈ U, tail (1024*(B-1)) p ≤ 6/(512*((B:ℚ)-2)) := by
  classical
  let Q := 1024*(B-1)
  let L := U.filter (fun p => ∃ e : ℕ, p+1=2^e)
  let N := L.filter (fun p => p<Q)
  let F := L.filter (fun p => ¬p<Q)
  have ncard : N.card ≤ 4 := by
    convert few using 2; ext p; simp [N,L,Q,and_comm,and_left_comm]
  have part : (∑ p ∈ N,pot Q p)+(∑ p ∈ F,pot Q p)=∑ p ∈ L,pot Q p :=
    sum_filter_add_sum_filter_not ..
  have castQ : (Q:ℚ)=1024*((B:ℚ)-1) := by
    dsimp [Q]; rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤B)]; norm_num
  have br : (1024:ℚ)≤B := by exact_mod_cast big
  have cpos : 0 < 512*((B:ℚ)-2) := by linarith
  have qpos : 0 < (Q:ℚ)-1 := by linarith
  have near : ∑ p ∈ N, pot Q p ≤ 4/(512*((B:ℚ)-2)) := by
    calc
      _ ≤ ∑ _ ∈ N, 1/(512*((B:ℚ)-2)) := by
        apply sum_le_sum; intro p hp
        rw [pot,max_eq_left (le_of_lt (mem_filter.mp hp).2)]
        apply (div_le_div_iff₀ qpos cpos).2; linarith
      _ = (N.card:ℚ)/(512*((B:ℚ)-2)) := by simp [div_eq_mul_inv]
      _ ≤ _ := by gcongr; exact_mod_cast ncard
  have far := mers_far hB big F (by
    intro p hp; obtain ⟨hL,hh⟩:=mem_filter.mp hp
    exact ⟨Nat.le_of_not_lt hh,(mem_filter.mp hL).2⟩)
  have root := far_forest (Q:=Q) (by dsimp [Q]; omega) U ord closed unique
  change _ ≤ ∑ p ∈ L, pot Q p at root
  change (∑ p ∈ F,pot Q p) ≤ _ at far
  have six : (6:ℚ)/(512*((B:ℚ)-2))=4/(512*((B:ℚ)-2))+2/(512*((B:ℚ)-2)) := by ring
  change _ ≤ 6/(512*((B:ℚ)-2)); rw [six]; linarith

private theorem weight_lower (U : Finset ℕ) : (1+∑ p ∈ U, 1/(p:ℚ)) ≤ ∏ p ∈ U, (1+1/(p:ℚ)) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have z : 0≤∑ p ∈ s,1/(p:ℚ) := sum_nonneg (fun _ _ => by positivity)
    have k : 0≤1/(a:ℚ) := by positivity
    nlinarith [mul_nonneg k z,mul_le_mul_of_nonneg_left ih k]

private theorem weight_complement (U : Finset ℕ) (pos : ∀ p ∈ U,0<p) :
    1 ≤ (∏ p ∈ U,(1+1/(p:ℚ)))⁻¹ + ∑ p ∈ U,1/((p:ℚ)+1) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ap : (0:ℚ)<a := by exact_mod_cast pos a (mem_insert_self ..)
    have sp (p : ℕ) (hp:p∈s) := pos p (mem_insert_of_mem hp)
    have ihh := ih sp
    have bigprod : 1 ≤ ∏ p ∈ s,(1+1/(p:ℚ)) := by
      apply one_le_prod
      intro p _
      exact le_add_of_nonneg_right (by positivity)
    have smallprod : (∏ p ∈ s,(1+1/(p:ℚ)))⁻¹ ≤ 1 := by
      rw [←one_div]; exact (div_le_iff₀ (zero_lt_one.trans_le bigprod)).2 (by linarith)
    have identity : (1+1/(a:ℚ))⁻¹=1-1/((a:ℚ)+1) := by field_simp; ring
    have nonneg : 0≤1/((a:ℚ)+1) := by positivity
    rw [prod_insert ha,sum_insert ha,mul_inv_rev,identity]
    nlinarith [mul_le_mul_of_nonneg_left smallprod nonneg]

/-- A nine-band mass gap excludes the exact weight of a free even geometric component. -/
theorem impossible {A B v : ℕ} (hB : B=2^A) (big : 1024≤B) (hv : 2≤v)
    (U : Finset ℕ) (units : ℕ → ℕ)
    (ord : ∀ p ∈ U, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ U, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ U)
    (unique : ∀ q ∈ U, ∀ p ∈ U, ∀ r ∈ U, q ∣ p+1 → q ∣ r+1 → p=r)
    (few : (U.filter (fun p => p<1024*(B-1) ∧ ∃ e : ℕ, p+1=2^e)).card≤4)
    (band : ∀ p ∈ U, p<1024*(B-1) → units p*p≤512*B ∧ 512*(B-1)≤units p*(p+1))
    (gap : (∑ p ∈ U.filter (fun p => p<1024*(B-1)),units p)≤503 ∨
        512≤(∑ p ∈ U.filter (fun p => p<1024*(B-1)),units p)) :
    (∏ p ∈ U, (1+1/(p:ℚ))) ≠ (1+1/(B:ℚ))/(1+1/(B:ℚ)^v) := by
  classical
  intro value
  let Q := 1024*(B-1)
  let N := U.filter (fun p=>p<Q)
  let M := ∑ p ∈ N,units p
  change M≤503 ∨ 512≤M at gap
  have br : (1024:ℚ)≤B := by exact_mod_cast big
  have bp : 0<(B:ℚ) := by linarith
  have bpv : 0<(B:ℚ)^v := by positivity
  have dr : 0<512*((B:ℚ)-2) := by linarith
  have castM : ∑ p ∈ N,(units p:ℚ)=(M:ℚ) := by simp [M]
  obtain lo|hi := gap
  · have head : ∑ p ∈ N,1/((p:ℚ)+1) ≤ (M:ℚ)/(512*((B:ℚ)-2)) := by
      rw [←castM,sum_div]
      apply sum_le_sum; intro p hp
      obtain ⟨hU,hh⟩:=mem_filter.mp hp
      have h := (band p hU hh).2
      have hn : (512:ℚ)*(B-1:ℚ) ≤ (units p:ℚ)*(p+1:ℚ) := by
        have h' := (Nat.cast_le.mpr h : ((512*(B-1):ℕ):ℚ)≤((units p*(p+1):ℕ):ℚ))
        push_cast [Nat.cast_sub (by omega : 1≤B)] at h'; exact h'
      apply (div_le_div_iff₀ (by positivity) dr).2; linarith
    have back := forest_tail hB big U ord closed unique few
    change (∑ p ∈ U,tail Q p) ≤ _ at back
    have part : (∑ p ∈ N,1/((p:ℚ)+1))+(∑ p ∈ U,tail Q p) = ∑ p ∈ U,1/((p:ℚ)+1) := by
      rw [show (∑ p ∈ U,tail Q p) = ∑ p ∈ U.filter (fun p=>¬p<Q),1/((p:ℚ)+1) by
        rw [sum_filter]; apply sum_congr rfl; intro x _; simp [tail]]
      exact sum_filter_add_sum_filter_not ..
    have ml : (M:ℚ)≤503 := by exact_mod_cast lo
    have total : (∑ p ∈ U,1/((p:ℚ)+1)) ≤ 509/(512*((B:ℚ)-2)) := by
      rw [←part,show (509:ℚ)/_=503/(512*((B:ℚ)-2))+6/(512*((B:ℚ)-2)) by ring]
      exact add_le_add (head.trans (div_le_div_of_nonneg_right ml dr.le)) back
    have lower := weight_complement U (fun p hp => (ord p hp).1.pos)
    rw [value,inv_div] at lower
    have prodle : (B:ℚ)^2 ≤ (B:ℚ)^v := pow_le_pow_right₀ (by linarith) hv
    have upper : 1/(B:ℚ)^v ≤ 1/(B:ℚ)^2 := one_div_le_one_div_of_le (by positivity) prodle
    have lowers : 1 ≤ (1+1/(B:ℚ)^2)/(1+1/(B:ℚ)) + 509/(512*((B:ℚ)-2)) := by
      apply lower.trans; exact add_le_add (div_le_div_of_nonneg_right (by linarith) (by positivity)) total
    have bp2 : 0 < (B:ℚ)-2 := by linarith
    field_simp [bp2] at lowers
    nlinarith [mul_nonneg (show (0:ℚ)≤B by positivity) (show (0:ℚ) ≤ (B:ℚ)-1024 by linarith)]
  · have he : (M:ℚ)/(512*(B:ℚ)) ≤ ∑ p ∈ N,1/(p:ℚ) := by
      rw [←castM,sum_div]; apply sum_le_sum; intro p hp
      obtain ⟨hU,hh⟩:=mem_filter.mp hp
      have h := (band p hU hh).1
      have h' : (units p:ℚ)*(p:ℚ)≤512*(B:ℚ) := by exact_mod_cast h
      apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast (ord p hU).1.pos)).2
      linarith
    have mh : (512:ℚ)≤M := by exact_mod_cast hi
    have hlow : 1/(B:ℚ) ≤ (M:ℚ)/(512*(B:ℚ)) := by
      apply (div_le_div_iff₀ bp (by positivity)).2; nlinarith [mul_le_mul_of_nonneg_right mh bp.le]
    have hsub : (∑ p ∈ N,1/(p:ℚ)) ≤ ∑ p ∈ U,1/(p:ℚ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
    have low := weight_lower U
    rw [value] at low
    have bad : 1+1/(B:ℚ) ≤ (1+1/(B:ℚ))/(1+1/(B:ℚ)^v) := by linarith
    have pos : 0 < 1/(B:ℚ)^v := by positivity
    have pos' : 0 < 1+1/(B:ℚ) := by positivity
    have := (le_div_iff₀ (by positivity : 0<1+1/(B:ℚ)^v)).mp bad
    nlinarith [mul_pos pos' pos]

end ElevenSquareDyadic

/-
# The zero-cost forest in the square multiplier case

The three private normalization lemmas below are reproduced from PR #49794,
which extends @studer's six-prime balance via the nine-prime cancellation from
PR #41536. Its public geometric-component and dyadic-weight results are used
below to construct the forest from the original unitary-perfect hypotheses.
-/

namespace OMA.ElevenSquareBand
open E11EightMod48
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem forced_subset {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (h8 : a%16=8) : ({7,17,67,83,331,661,257,43,11} : Finset ℕ) ⊆ P ∧ (∀ p∈P, ¬257 ∣ p+1) := by
  let s := 2*(a/16)+1
  have ha : a=8*s := by dsimp [s]; omega
  have odd : Odd s := ⟨a/16,rfl⟩
  have hd : 257∣2^a+1 := ⟨(fun u : ℕ => (2^(8*u)+1)/257) s,by rw [ha]; exact (ElevenEight.initial_form odd).symm.trans (Nat.mul_comm _ _)⟩
  obtain ⟨child,seed2,_,consumed,_,_,seed3,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have p67 := seed3 67 (by norm_num) (by decide) (by decide) (by decide)
  have p661 := seed3 661 (by norm_num) (by decide) (by decide) (by decide)
  have p331 := child 331 (by norm_num) (by decide) (by decide) _ p661 (by decide)
  have p83 := child 83 (by norm_num) (by decide) (by decide) _ p331 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p83 (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p67 (by decide)
  have p257 := seed2 257 (by norm_num) (by decide) (by decide) hd
  have p43 := child 43 (by norm_num) (by decide) (by decide) _ p257 (by decide)
  have p11 := child 11 (by norm_num) (by decide) (by decide) _ p43 (by decide)
  refine ⟨?_,consumed 257 (by norm_num) (by decide) (by decide) hd⟩
  simp [insert_subset_iff, *]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem saturated_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^18*∏ p ∈ R,(p+1) = 2^(a+1)*(3^6*257)*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 6 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*(3^6*257)*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
  have hnq (p : ℕ) (hp : p ∈ R) := (hR p hp).1.ne_zero
  have hnp : (∏ p ∈ R,p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd (p : ℕ) (_ : p ∈ R) : p+1 ≠ 0 := by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ R) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hR q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hz : ∑ q ∈ R, q.factorization 3 = 0 := sum_eq_zero hq0
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, show ((3^6*257 : ℕ).factorization 3) = 6 by decide +kernel, htwo, hz] at v
  simpa using v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (h8 : padicValNat 2 n % 16 = 8) :
    ∃ S R, ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^(padicValNat 2 n)+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^((padicValNat 2 n)+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨sub,consumed⟩ := forced_subset hP bal h8
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ ({7,17,67,83,331,661,257,43,11} : Finset ℕ)
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ) := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^18*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*(3^6*257)*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),(p+1)) = 24626369560117248 := by decide +kernel
    have den : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),p) = 17600441976049009 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^11)*((∏ p ∈ R,(p+1))*24626369560117248) =
      2^(padicValNat 2 n+1)*3^11*((∏ p ∈ R,p)*17600441976049009) at bal
    nlinarith only [bal]

  let a:=padicValNat 2 n
  let s:=2*(a/16)+1
  have ha : a=8*s := by dsimp [s,a] at *; omega
  have odd : Odd s := ⟨a/16,rfl⟩
  let S := (fun u : ℕ => (2^(8*u)+1)/257) s
  have ss : S*257=2^a+1 := by rw [ha]; exact ElevenEight.initial_form odd
  have no3 (p : ℕ) (hp : p∈R) : p≠3 := fun eq => (hR p hp).2.2 (mem_insert.mpr (Or.inl eq))
  refine ⟨S,R,⟨fun p hp => ⟨(hR p hp).1,(hR p hp).2.1,no3 p hp⟩,?_,?_,ss,?_,?_⟩⟩
  · apply disjoint_left.mpr
    intro p hp banned
    exact (hR p hp).2.2 ((show ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)=insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ) by decide +kernel) ▸ banned)
  · have five := EightPublicFive.five_dvd_unitary n hn unique he
    have prime : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,five,hn0⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,prime⟩,by decide⟩,by decide⟩
  · change (2^a+1)*2^18*(∏p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏p∈R,p) at E
    rw [←ss] at E
    nlinarith only [E]
  · exact saturated_three_budget (fun p hp => ⟨(hR p hp).1,no3 p hp⟩) E

/-- The late geometric factor in the prime-square case gives a finite closed
forest of odd primes with no ternary factors in their successors. -/
theorem square_forest {n p : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀q : ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (eleven : n.factorization 3=11)
    (pp : p.Prime) (large : 7≤p) (form : padicValNat 2 n=8*p^2) :
    ∃ U : Finset ℕ, (∀q∈U, q.Prime ∧ q≠2) ∧
      (∀r∈U,∀q, q.Prime → q≠2 → q∣r+1 → q∈U) ∧
      (∀q∈U,∀r∈U,∀s∈U, q∣r+1 → q∣s+1 → r=s) ∧
      (∀r∈U,∀q, q.Prime → q≠2 → ¬q^2∣r+1) ∧
      (∏q∈U,(1+1/(q:ℚ)))=(1+1/(2:ℚ)^(8*p))/(1+1/((2:ℚ)^(8*p))^p) ∧
      2^(8*p+1)-1∈U ∧ (∀r∈U, ¬3∣r+1) ∧
      (∀q∈U, q∣(2^(8*p^2)+1)/257 ∨ ∃r∈U,q∣r+1) := by
  classical
  have odd := pp.odd_of_ne_two (by omega)
  have h8 : padicValNat 2 n%16=8 := by
    obtain ⟨k,hk⟩ := odd.pow (n:=2)
    omega
  obtain ⟨S,R,H⟩ := saturated perfect repeated eleven h8
  have au : padicValNat 2 n=8*(p*p) := by simpa [pow_two] using form
  obtain ⟨D,src,tail⟩ := ElevenEight.split_shapes au odd odd H.2.2.2.1
  have ds : D∣S := src ▸ dvd_mul_left _ _
  have cs : (2^(8*p)+1)/257 ∣ S := src ▸ dvd_mul_right _ _
  obtain ⟨T,ct⟩ := ElevenEight.piece_exists H cs
  obtain ⟨U,du⟩ := ElevenEight.piece_exists H ds
  have no3 : ¬3∣S := by
    intro d
    have all : 3∣2^(padicValNat 2 n)+1 := H.2.2.2.1 ▸ d.mul_right 257
    have rem := Nat.mod_eq_zero_of_dvd all
    rw [form,pow_mul,Nat.add_mod,Nat.pow_mod] at rem
    norm_num at rem
  have free := ElevenEight.second_free H ct du src no3 large pp.two_le (ElevenEight.initial_form odd) tail
  obtain ⟨t,val⟩ := ElevenEight.piece_numeric H du ds no3
  obtain ⟨ord,close,unique,square,lo,hi,_⟩ := ElevenEight.piece_properties H du
  rw [free,pow_zero,one_mul] at val
  have sPos : 0<S := by have := H.2.2.2.1; by_contra! bad; simp_all
  have cr : 0<(D:ℚ) := by exact_mod_cast Nat.pos_of_dvd_of_pos ds sPos
  have div : (∏q∈U,(((q:ℚ)+1)/q))=(2:ℚ)^t/D := (eq_div_iff cr.ne').mpr val
  have low : D≤2^t := by
    change 1≤(∏q∈U,(((q:ℚ)+1)/q)) at lo
    rw [div] at lo
    exact_mod_cast (by simpa using (le_div_iff₀ cr).mp lo : (D:ℚ) ≤ 2^t)
  have high : 2^t≤2*D := by
    have upper : (∏q∈U,(((q:ℚ)+1)/q))≤2 := hi.trans (by norm_num)
    rw [div] at upper
    exact_mod_cast (div_le_iff₀ cr).mp upper
  have no3succ (r : ℕ) (hr : r∈U) : ¬3∣r+1 := by
    intro d
    have cost := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) d
    have one := Finset.single_le_sum (f:=fun x : ℕ => (x+1).factorization 3)
      (fun x _ => Nat.zero_le _) hr
    change (r+1).factorization 3≤(fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) U at one
    rw [free] at one
    exact (Nat.not_le_of_lt cost) one
  have mem := ElevenEight.free_mersenne H du ds no3 (show Even (8*p) from ⟨4*p,by omega⟩)
    (by omega) pp.two_le tail free
  refine ⟨U,fun q h => ⟨(ord q h).1,(ord q h).2.1⟩,?_,unique,?_,?_,mem,no3succ,?_⟩
  · intro r hr q qp nt d
    exact close r hr q qp nt (fun eq => no3succ r hr (eq ▸ d)) d
  · intro r hr q qp nt d2
    have d := (dvd_pow_self q (by decide : 2≠0)).trans d2
    exact square r hr q qp nt (fun eq => no3succ r hr (eq ▸ d)) d d2
  · rw [← EvenLayer.dyadic_value (by omega : 1≤8*p) pp.two_le tail low high,←div]
    apply prod_congr rfl
    intro q hq
    have nz : (q:ℚ)≠0 := by exact_mod_cast (ord q hq).1.ne_zero
    rw [add_div,div_self nz]
  · intro q hq
    rcases du.2.2.2 q hq with d | later
    · left
      have ss : S=(2^(8*p^2)+1)/257 := by
        rw [←form,←H.2.2.2.1,Nat.mul_div_cancel _ (by decide : 0<257)]
      exact ss ▸ d.trans ds
    · exact Or.inr later


end OMA.ElevenSquareBand

/- The finite-forest exclusion implies the exact square-multiplier target of PR #49794. -/
namespace OMA.ElevenSquareBand

/-- All concrete arithmetic and graph hypotheses available to a proof of the forest exclusion. -/
def ForestExclusion : Prop :=
  ∀ (p : ℕ), 7≤p → p%6=5 → 2^40≤(2:ℕ)^(8*p) →
    ∀ (U : Finset ℕ), (∀q∈U, q.Prime ∧ q≠2) →
      (∀r∈U,∀q, q.Prime → q≠2 → q∣r+1 → q∈U) →
      (∀q∈U,∀r∈U,∀s∈U, q∣r+1 → q∣s+1 → r=s) →
      (∀r∈U,∀q, q.Prime → q≠2 → ¬q^2∣r+1) →
      (∏q∈U,(1+1/(q:ℚ)))=(1+1/(2:ℚ)^(8*p))/(1+1/((2:ℚ)^(8*p))^p) →
      2^(8*p+1)-1∈U → (∀r∈U, ¬3∣r+1) → False

/-- The parameters below seven satisfying the congruence are at most five. -/
theorem registered_of_forest_exclusion (closed : ForestExclusion) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2.H2 := by
  refine ⟨8*5^2,?_⟩
  intro n p a exponent perfect repeated eleven _ _ _ _ _ pp mod3 _ form
  by_cases large : 7≤p
  · exfalso
    obtain ⟨U,ordinary,closure,unique,square,weight,leaf,zero,_⟩ :=
      square_forest perfect repeated eleven pp large (exponent.symm.trans form)
    have mod6 : p%6=5 := by
      obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
      omega
    exact closed p large mod6 (Nat.pow_le_pow_right (by decide) (by omega)) U
      ordinary closure unique square weight leaf zero
  · rw [form]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega : p≤5) 2)


end OMA.ElevenSquareBand

/- The finite dyadic certificate and its tail exclude the complete prime-square branch. -/
namespace OMA.ElevenSquareBand
open Finset

theorem no_square_forest : ForestExclusion := by
  classical
  intro p pl res high U ordinary closed unique noSquare weight _ _
  let B : ℕ := 2^(8*p)
  have big : 1024≤B := high.trans' (by decide : 1024≤(2:ℕ)^40)
  have base : B=2^(8*p) := rfl
  change (∏ q∈U, (1+1/(q:ℚ)))=(1+1/(2:ℚ)^(8*p))/(1+1/((2:ℚ)^(8*p))^p) at weight
  have castB : (B:ℚ)=(2:ℚ)^(8*p) := by simp [B]
  rw [←castB] at weight
  have bp : 0<(B:ℚ) := by exact_mod_cast (by omega : 0<B)
  have bound : ∀ q∈U, B<q := by
    intro q hq
    have pos : 0<(q:ℚ) := by exact_mod_cast (ordinary q hq).1.pos
    have le := Finset.prod_le_prod_of_subset_of_one_le (f:=fun x:ℕ => 1+1/(x:ℚ))
      (Finset.singleton_subset_iff.mpr hq)
      (fun i _ => by positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))
    rw [Finset.prod_singleton,weight] at le
    have denom : 1<1+1/(B:ℚ)^p := lt_add_of_pos_right _ (by positivity)
    have lt : (1+1/(B:ℚ))/(1+1/(B:ℚ)^p)<1+1/(B:ℚ) := div_lt_self (by positivity) denom
    by_contra! small
    have lower := one_div_le_one_div_of_le pos (Nat.cast_le.mpr small : (q:ℚ)≤B)
    linarith
  have few := ElevenSquarePhysical.near_mersenne_count base res big ordinary bound
  have image := ElevenSquarePhysical.near_eq_image base res big ordinary bound closed noSquare
  have b512 : 512<B := by omega
  have sub : ElevenSquarePhysical.selected B U ⊆ ElevenSquareDyadic.nodes := Finset.filter_subset _ _
  have eqsum : (∑ q∈U.filter (fun q => q<1024*(B-1)),ElevenSquareWeight.units B q) =
      ∑ v∈ElevenSquarePhysical.selected B U,2^(9-v.1) := by
    rw [image]
    exact ElevenSquareWeight.sum_image b512 sub
  have gap := ElevenSquarePhysical.selected_gap base res big ordinary bound closed unique noSquare
  rw [←eqsum] at gap
  apply _root_.ElevenSquareDyadic.impossible base big (by omega : 2≤p) U (ElevenSquareWeight.units B)
    ordinary closed unique few _ gap weight
  intro q hq low
  have mem : q∈U.filter (fun z => z<1024*(B-1)) := Finset.mem_filter.mpr ⟨hq,low⟩
  rw [image] at mem
  obtain ⟨v,hv,hval⟩ := Finset.mem_image.mp mem
  exact ⟨ElevenSquareWeight.units_mul_le b512 q,
    ElevenSquareWeight.mul_pred_le_units_succ_of_mem b512 (Finset.mem_image.mpr ⟨v,sub hv,hval⟩)⟩


/-- In the entire exponent-eleven class at binary level three, a multiplier
above the existing cutoff must be prime. -/
theorem multiplier_is_prime {n s : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀q:ℕ, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=3) (eleven : n.factorization 3=11)
    (form : padicValNat 2 n=8*s) (odd : Odd s) (bound : 262≤padicValNat 2 n) : s.Prime := by
  rcases E11EightMod48.ElevenEightBridge.unitary_multiplier_shape perfect repeated eleven form odd with one|prime|sq
  · omega
  · exact prime
  · obtain ⟨p,pp,mod3,hp,_⟩ := sq
    have large : 7≤p := by
      by_contra! small
      have small5 : p≤5 := by omega
      have le := Nat.pow_le_pow_left small5 2
      omega
    have mod6 : p%6=5 := by
      obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
      omega
    have newForm : padicValNat 2 n=8*p^2 := by rw [form,hp]
    obtain ⟨U,ordinary,closure,unique,square,weight,leaf,zero,_⟩ :=
      square_forest perfect repeated eleven pp large newForm
    exact (no_square_forest p large mod6 (Nat.pow_le_pow_right (by decide) (by omega))
      U ordinary closure unique square weight leaf zero).elim

end OMA.ElevenSquareBand

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2.H2 :=
  OMA.ElevenSquareBand.registered_of_forest_exclusion OMA.ElevenSquareBand.no_square_forest
