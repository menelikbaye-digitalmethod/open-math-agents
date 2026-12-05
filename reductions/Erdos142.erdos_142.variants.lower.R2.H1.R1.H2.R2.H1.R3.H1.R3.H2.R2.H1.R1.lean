import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2
/-! A putative counterexample to the dense block estimate forces nested ternary
branching in every near-extremal row. A local choice of digit at each branching
rank bounds the loss in a three-progression-free subset. Packing two copies of a
four-free set in two residue classes modulo three bounds the mass in each cylinder. Together
these give many reflected pairs of deep residues for every pair of rows.

The interval amplification factor two in triple length also appears in the proof
of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H1 by @kaleidoKurt (PR #46191).
The argument here uses residue copies for the cylinder estimate.

Credit: @sarrazola -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1
open Finset Erdos142

open scoped Classical


lemma roth_le_event (N : ℕ) : rothNumberNat N ≤ r 3 N := by
  obtain ⟨A,bounds,size,free⟩ := rothNumberNat_spec N
  let S := A.image (fun x => x+1)
  have ssub : S ⊆ Icc 1 N := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have xn := Finset.mem_range.mp (bounds hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have no := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (V:=S) (k:=3) (by decide)
  have fs : (S : Set ℕ).IsAPOfLengthFree 3 := by
    apply no
    rintro ⟨a,d,dp,all⟩
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp (all 0 (by decide))
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp (all 1 (by decide))
    obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp (all 2 (by decide))
    have mid : x=y := free hx hy hz (by omega)
    omega
  have sc : S.card = A.card := Finset.card_image_of_injective _ (fun a b e => Nat.add_right_cancel e)
  have st : S.card ≤ r 3 N := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard ssub fs
  omega

lemma four_bound_of_steps {M : ℕ} {B : Finset ℕ} (inside : B ⊆ range M)
    (no : ∀ a d : ℕ, 0 < d → ¬∀ k<4, a+k*d∈B) : B.card ≤ r 4 M := by
  let V := B.image (fun x => x+1)
  have sub : V ⊆ Icc 1 M := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (inside hy)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have vf : (V : Set ℕ).IsAPOfLengthFree 4 := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,dp,prog⟩
    obtain ⟨x,_,xpos⟩ := Finset.mem_image.mp (prog 0 (by decide))
    apply no x d dp
    intro k hk
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp (prog k hk)
    have : x+k*d = y := by omega
    rwa [this]
  have cap : V.card ≤ r 4 M := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard sub vf
  rwa [show V.card = B.card from Finset.card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he)] at cap

lemma mass_comparison {p M : ℕ} {B : Fin 4 → Finset ℕ} (p2 : 2≤p)
    (classes : ∀ j, B j ⊆ range M ∧ (p-1)*r 4 M ≤ p*(B j).card ∧
      ∀ a d : ℕ, 0<d → ¬∀ k<4, a+k*d∈B j) (j : Fin 4) :
    (∑ i, (B i).card) ≤ 8*(B j).card := by
  have lim := Finset.sum_le_sum (s:=univ) (g:=fun _ : Fin 4 => r 4 M)
    (fun i _ => four_bound_of_steps (classes i).1 (classes i).2.2)
  simp at lim
  have h := (classes j).2.1
  have pos : 0<p-1 := by omega
  have bound : r 4 M ≤ 2*(B j).card := by
    apply Nat.le_of_mul_le_mul_left (c:=p-1) _ pos
    apply h.trans
    nlinarith [Nat.mul_le_mul_right (B j).card (show p≤2*(p-1) by omega)]
  omega

/-- Two four-free residue copies at triple length. -/
lemma pack_two {A : Finset ℕ} {N : ℕ} (inside : A⊆range N)
    (no : ∀ a d : ℕ, 0<d → ¬∀ i<4, a+i*d∈A) :
    ∃ V⊆range (3*N), V.card=2*A.card ∧ ∀ a d : ℕ, 0<d → ¬∀ i<4, a+i*d∈V := by
  classical
  let X := A.image (fun a => 3*a)
  let Y := A.image (fun a => 3*a+1)
  let V := X∪Y
  have spec {x : ℕ} (hx : x∈V) : x/3∈A ∧ x%3<2 := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      simpa [Nat.mul_comm] using hy
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have a : (3*y+1)/3=y := by omega
      have b : (3*y+1)%3<2 := by omega
      exact ⟨by rw [a]; exact hy,b⟩
  refine ⟨V,?_,?_,?_⟩
  · intro x hx
    have := mem_range.mp (inside (spec hx).1)
    exact mem_range.mpr (by omega)
  · have dis : Disjoint X Y := Finset.disjoint_left.mpr (by
      intro x h₁ h₂
      obtain ⟨u,_,rfl⟩ := mem_image.mp h₁
      obtain ⟨w,_,eq⟩ := mem_image.mp h₂
      omega)
    change (X∪Y).card = _
    rw [card_union_of_disjoint dis,
      show X.card=A.card from card_image_of_injective _ (fun _ _ h => by omega),
      show Y.card=A.card from card_image_of_injective _ (fun _ _ h => by omega)]
    omega
  · intro a d dp ap
    have k₀ := (spec (ap 0 (by decide))).2
    have k₁ := (spec (ap 1 (by decide))).2
    have k₂ := (spec (ap 2 (by decide))).2
    simp only [zero_mul,add_zero,one_mul] at k₀ k₁
    have dv : 3∣d := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod] at k₁ k₂
      rw [Nat.mul_mod] at k₂
      have h₀ : a%3=0 ∨ a%3=1 := by omega
      have h₁ : d%3=0 ∨ d%3=1 ∨ d%3=2 := by omega
      rcases h₀ with e|e <;> rcases h₁ with s|s|s <;> simp_all
    obtain ⟨e,rfl⟩ := dv
    apply no (a/3) e (by omega)
    intro i hi
    have h := (spec (ap i hi)).1
    rwa [show i*(3*e)=(i*e)*3 by ring,Nat.add_mul_div_right _ _ (by decide)] at h

lemma pack_many {A : Finset ℕ} {N : ℕ} (inside : A⊆range N)
    (no : ∀ a d : ℕ, 0<d → ¬∀ i<4, a+i*d∈A) (v : ℕ) :
    2^v*A.card ≤ r 4 (3^v*N) := by
  have build (j : ℕ) : ∃ V⊆range (3^j*N), V.card=2^j*A.card ∧
      ∀ a d : ℕ, 0<d → ¬∀ i<4, a+i*d∈V := by
    induction j with
    | zero => exact ⟨A,by simpa,by simp,no⟩
    | succ j ih =>
      obtain ⟨V,sub,size,free⟩ := ih
      obtain ⟨W,ws,wc,wf⟩ := pack_two sub free
      refine ⟨W,?_,?_,wf⟩
      · simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ws
      · rw [wc,size,pow_succ]; ring
  obtain ⟨V,sub,size,free⟩ := build v
  rw [←size]
  exact four_bound_of_steps sub free

/-- Bound the size of every ternary residue fiber, including the final incomplete block. -/
lemma cylinder_bound {A : Finset ℕ} {M : ℕ} (inside : A⊆range M)
    (no : ∀ a d : ℕ, 0<d → ¬∀ i<4, a+i*d∈A) (v t : ℕ) :
    2^v*(A.filter (fun x => x%3^v=t)).card ≤ r 4 M+2^v := by
  classical
  let q := 3^v
  let L := M/q
  let U := (range L).filter (fun u => t+q*u∈A)
  have qp : 0<q := by dsimp [q]; positivity
  have nf : ∀ a d : ℕ, 0<d → ¬∀ i<4, a+i*d∈U := by
    intro a d dp run
    apply no (t+q*a) (q*d) (Nat.mul_pos qp dp)
    intro i hi
    have h := (mem_filter.mp (run i hi)).2
    convert h using 1; ring
  have bound := pack_many (show U⊆range L from filter_subset _ _) nf v
  have small : 3^v*L≤M := Nat.mul_div_le M q
  have lim : 2^v*U.card ≤ r 4 M := bound.trans (OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 4 small)
  let C := A.filter (fun x => x%q=t)
  let T := U.image fun y => t+q*y
  have sub : C ⊆ insert (t+q*L) T := by
    intro x hx
    obtain ⟨xa,rem⟩ := mem_filter.mp hx
    have xn := mem_range.mp (inside xa)
    have eq : t+q*(x/q)=x := rem ▸ Nat.mod_add_div x q
    have cap : x/q≤L := Nat.div_le_div_right (Nat.le_of_lt xn)
    rcases cap.eq_or_lt with eq'|lt
    · exact mem_insert.mpr (Or.inl (by rw [←eq']; exact eq.symm))
    · exact mem_insert_of_mem (mem_image.mpr ⟨x/q,mem_filter.mpr ⟨mem_range.mpr lt,by rw [eq]; exact xa⟩,eq⟩)
  have n := (card_le_card sub).trans (card_insert_le _ _)
  have u := Finset.card_image_le (s:=U) (f:=fun x => t+q*x)
  change T.card ≤ U.card at u
  have cells : C.card ≤ U.card+1 := by omega
  change 2^v*C.card ≤ _
  calc
    _ ≤ 2^v*(U.card+1) := Nat.mul_le_mul_left _ cells
    _ ≤ _ := by rw [Nat.mul_add,Nat.mul_one]; omega

lemma cylinder_sum_bound {A D : Finset ℕ} {M : ℕ} (inside : A⊆range M)
    (no : ∀ a d : ℕ, 0<d → ¬∀ i<4, a+i*d∈A) (sub : D⊆A) (v : ℕ) :
    2^v*D.card ≤ (D.image (fun x => x%3^v)).card * (r 4 M + 2^v) := by
  classical
  let f := fun x : ℕ => x%3^v
  let I := D.image f
  have per (m : ℕ) : 2^v*(D.filter (fun x => f x=m)).card ≤ r 4 M+2^v := by
    have incl : D.filter (fun x => f x=m) ⊆ A.filter (fun x => f x=m) := by
      intro x hx
      exact mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    exact (Nat.mul_le_mul_left (2^v) (card_le_card incl)).trans (cylinder_bound inside no v m)
  calc
    2^v*D.card = ∑ m∈I, 2^v*(D.filter (fun x => f x=m)).card := by
      rw [← Finset.mul_sum]
      exact congrArg (fun n => 2^v*n) (Finset.card_eq_sum_card_image f D)
    _ ≤ ∑ _m∈I, (r 4 M+2^v) := sum_le_sum (fun m _ => per m)
    _ = _ := by simp [I,f]

/-- Some reflection matches at least the average number of pairs. -/
lemma large_reflection {I J : Finset ℕ} {q : ℕ} (qp : 0<q)
    (ii : I⊆range q) (jj : J⊆range q) :
    ∃ t<2*q, I.card*J.card ≤ (2*q)*((I×ˢJ).filter (fun e => e.1+e.2=t)).card := by
  classical
  let U := I×ˢJ
  let F (t : ℕ) := (U.filter (fun e => e.1+e.2=t)).card
  let T := range (2*q)
  have ne : T.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image T F ne
  have into : (U : Set (ℕ×ℕ)).MapsTo (fun e => e.1+e.2) T := by
    intro e he
    have a := mem_range.mp (ii (mem_product.mp he).1)
    have b := mem_range.mp (jj (mem_product.mp he).2)
    exact mem_range.mpr (show e.1+e.2<2*q by omega)
  refine ⟨t,mem_range.mp ht,?_⟩
  calc
    I.card*J.card=U.card := (card_product _ _).symm
    _=∑ z∈T,F z := card_eq_sum_card_fiberwise into
    _≤∑ _∈T,F t := sum_le_sum maximal
    _=_ := by simp [T,F,U]

/-- Ternary extraction and simultaneous counts of reflected deep residues. -/
def H1 : Prop :=
  let Active (A : Finset ℕ) (x v : ℕ) : Prop :=
    ∃ a d : ℕ, 0<d ∧ a∈A ∧ a+d∈A ∧ a+2*d∈A ∧ d.factorization 3=v ∧
      a ≡ x [MOD 3^v]
  let path (A : Finset ℕ) (x L : ℕ) : Finset ℕ := by
    classical exact (range L).filter (Active A x)
  let Deep (A : Finset ℕ) (k x : ℕ) : Prop :=
    ∃ v, Active A x v ∧ k≤(path A x v).card
  let activeResidues (A : Finset ℕ) (k : ℕ) : Finset ℕ := by
    classical exact (A.filter (Deep A k)).image (fun x => x%3^k)
  let Reflected (A B : Finset ℕ) (k t : ℕ) : Finset (ℕ×ℕ) :=
    ((activeResidues A k)×ˢ(activeResidues B k)).filter (fun e => e.1+e.2=t)
  let NearRows (p M : ℕ) (B : Fin 4 → Finset ℕ) : Prop :=
    ∀ j, B j ⊆ range M ∧ (p-1)*r 4 M ≤ p*(B j).card ∧
      ∀ u d : ℕ, 0<d → ¬∀ i<4, u+i*d∈B j
  let mass (B : Fin 4 → Finset ℕ) : ℕ := ∑ j,(B j).card
  let Profile (M : ℕ) (B : Fin 4 → Finset ℕ) : Prop :=
    ∀ k, 9^k*mass B ≤ 4^k*M →
      (∀ j, ∃ D⊆B j, (B j).card < 2*D.card ∧ ∀ x∈D, Deep (B j) k x) ∧
      ∀ i j, ∃ t<2*3^k, 4^k < 128*3^k*(Reflected (B i) (B j) k t).card
  ∀ (p M : ℕ) (B : Fin 4 → Finset ℕ), 2≤p → NearRows p M B →
    4*M ≤ (mass B)^2 → 1024*(4*M)*(r 3 (4*M))^2 < (mass B)^3 → Profile M B

/-- The remaining integer incidence problem, after imposing all the verified residue constraints. -/
def H2 : Prop :=
  let Active (A : Finset ℕ) (x v : ℕ) : Prop :=
    ∃ a d : ℕ, 0<d ∧ a∈A ∧ a+d∈A ∧ a+2*d∈A ∧ d.factorization 3=v ∧
      a ≡ x [MOD 3^v]
  let path (A : Finset ℕ) (x L : ℕ) : Finset ℕ := by
    classical exact (range L).filter (Active A x)
  let Deep (A : Finset ℕ) (k x : ℕ) : Prop :=
    ∃ v, Active A x v ∧ k≤(path A x v).card
  let activeResidues (A : Finset ℕ) (k : ℕ) : Finset ℕ := by
    classical exact (A.filter (Deep A k)).image (fun x => x%3^k)
  let Reflected (A B : Finset ℕ) (k t : ℕ) : Finset (ℕ×ℕ) :=
    ((activeResidues A k)×ˢ(activeResidues B k)).filter (fun e => e.1+e.2=t)
  let NearRows (p M : ℕ) (B : Fin 4 → Finset ℕ) : Prop :=
    ∀ j, B j ⊆ range M ∧ (p-1)*r 4 M ≤ p*(B j).card ∧
      ∀ u d : ℕ, 0<d → ¬∀ i<4, u+i*d∈B j
  let mass (B : Fin 4 → Finset ℕ) : ℕ := ∑ j,(B j).card
  let Profile (M : ℕ) (B : Fin 4 → Finset ℕ) : Prop :=
    ∀ k, 9^k*mass B ≤ 4^k*M →
      (∀ j, ∃ D⊆B j, (B j).card < 2*D.card ∧ ∀ x∈D, Deep (B j) k x) ∧
      ∀ i j, ∃ t<2*3^k, 4^k < 128*3^k*(Reflected (B i) (B j) k t).card
  let rowIndex (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
  let Occupied (B : Fin 4 → Finset ℕ) (n : ℕ) : Prop := n/4 ∈ B (rowIndex n)
  let ReflectedRun (B : Fin 4 → Finset ℕ) : Prop :=
    ∃ a b c d : ℕ, a<b ∧ b<c ∧ c<d ∧ a+d=b+c ∧ d-a=3*(c-b) ∧ a%4≠b%4 ∧
      Occupied B a ∧ Occupied B b ∧ Occupied B c ∧ Occupied B d
  ∃ p K : ℕ, 2≤p ∧ ∀ (M : ℕ) (B : Fin 4 → Finset ℕ), 0<M → NearRows p M B →
    4*M ≤ (mass B)^2 → Profile M B →
    K*(4*M)*(r 3 (4*M))^2 < (mass B)^3 → ReflectedRun B

theorem profile_of_excess : H1 := by
  classical
  let Hit (m d : ℕ) : Prop := ∃ e : ℕ, d = e*m ∧ e%3 ≠ 0
  have omit_digit (A : Finset ℕ) (m : ℕ) (hm : 0 < m) :
      ∃ S ⊆ A, 2*A.card ≤ 3*S.card ∧
        ∀ x d, x ∈ S → x+d ∈ S → x+2*d ∈ S → ¬ Hit m d := by
    classical
    let f := fun x : ℕ => x/m%3
    obtain ⟨j,hj,small⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul (f:=f)
      (s:=A) (t:=range 3) (n:=A.card/3+1) (by rw [card_range]; omega)
    let S := A.filter (fun x => f x ≠ j)
    refine ⟨S, filter_subset _ _, ?_, ?_⟩
    · have partition := A.card_filter_add_card_filter_not (fun x => f x = j)
      dsimp [S]
      omega
    · intro x d hx hy hz hit
      obtain ⟨e,rfl,he⟩ := hit
      have e1 := (Finset.mem_filter.mp hx).2
      have e2 := (Finset.mem_filter.mp hy).2
      have e3 := (Finset.mem_filter.mp hz).2
      dsimp [f] at e1 e2 e3
      rw [Nat.add_mul_div_right _ _ hm] at e2
      rw [← Nat.mul_assoc,Nat.add_mul_div_right _ _ hm] at e3
      have j3 := Finset.mem_range.mp hj
      have first : x/m%3=0 ∨ x/m%3=1 ∨ x/m%3=2 := by omega
      have stride : e%3=1 ∨ e%3=2 := by omega
      rw [Nat.add_mod] at e2 e3
      rw [Nat.mul_mod] at e3
      rcases first with v|v|v <;> rcases stride with w|w <;>
        simp only [v,w] at e1 e2 e3 <;> norm_num at e1 e2 e3 <;> omega
  let scale (d : ℕ) := 3^d.factorization 3
  have hit_scale (d : ℕ) (dp : 0<d) : Hit (scale d) d := by
    refine ⟨ordCompl[3] d,?_,?_⟩
    · simpa only [scale,mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self d 3).symm
    · intro e
      exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) dp.ne' (Nat.dvd_of_mod_eq_zero e)
  let Captures (f : ℕ → ℕ) (x d : ℕ) : Prop :=
    f (x+d) = f x ∧ f (x+2*d) = f x ∧ Hit (f x) d
  have local_pass (A : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ x, 0 < f x) :
      ∃ S ⊆ A, 2*A.card ≤ 3*S.card ∧
        ∀ x d, x∈S → x+d∈S → x+2*d∈S → ¬Captures f x d := by
    classical
    let F := fun m => A.filter (fun x => f x=m)
    let I := A.image f
    have choices (m : ℕ) (hm : m∈I) := omit_digit (F m) m (by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hm
      exact pos x)
    choose T sub size avoid using choices
    let U := fun m => if h : m∈I then T m h else ∅
    have get (m : ℕ) (hm : m∈I) : U m = T m hm := dif_pos hm
    let S := I.biUnion U
    have incl {m : ℕ} (hm : m∈I) : U m ⊆ F m := by simpa [U,hm] using sub m hm
    have cell {x : ℕ} (hx : x∈S) : x∈U (f x) := by
      obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
      have eq := (mem_filter.mp (incl hm hx)).2
      simpa [eq] using hx
    have sa : S ⊆ A := by
      intro x hx
      obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp (incl hm hx)).1
    have dis : (I : Set ℕ).PairwiseDisjoint U := by
      intro m hm n hn ne
      apply Finset.disjoint_left.mpr
      intro x h₁ h₂
      exact ne ((mem_filter.mp (incl hm h₁)).2.symm.trans (mem_filter.mp (incl hn h₂)).2)
    refine ⟨S,sa,?_,?_⟩
    · change 2*A.card ≤ 3*(I.biUnion U).card
      rw [Finset.card_biUnion dis,Finset.card_eq_sum_card_image f A,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m hm
      rw [get m hm]
      exact size m hm
    · rintro x d hx hy hz ⟨ey,ez,hit⟩
      have h : f x∈I := Finset.mem_image_of_mem f (sa hx)
      have a := cell hx
      have b := cell hy
      have c := cell hz
      rw [ey] at b
      rw [ez] at c
      rw [get _ h] at a b c
      exact avoid _ h x d a b c hit
  have local_extract (D : Finset ℕ) (f : ℕ → ℕ → ℕ) (pos : ∀ i x, 0<f i x) (A : Finset ℕ) :
      ∃ S ⊆ A, 2^D.card*A.card ≤ 3^D.card*S.card ∧
        ∀ x d, x∈S → x+d∈S → x+2*d∈S → ∀ i∈D, ¬Captures (f i) x d := by
    classical
    induction D using Finset.induction_on generalizing A with
    | empty => exact ⟨A,Subset.rfl,by simp,by simp⟩
    | @insert i D hi ih =>
      obtain ⟨U,ua,us,uf⟩ := ih A
      obtain ⟨S,su,ss,sf⟩ := local_pass U (f i) (pos i)
      refine ⟨S,su.trans ua,?_,?_⟩
      · rw [card_insert_of_notMem hi,pow_succ,pow_succ]
        have s := Nat.mul_le_mul_left 2 us
        have t := Nat.mul_le_mul_left (3^D.card) ss
        nlinarith only [s,t]
      · intro x d hx hy hz j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact sf x d hx hy hz
        · exact uf x d (su hx) (su hy) (su hz) j hj
  let Active (A : Finset ℕ) (x v : ℕ) : Prop :=
    ∃ a d : ℕ, 0<d ∧ a∈A ∧ a+d∈A ∧ a+2*d∈A ∧ d.factorization 3=v ∧
      a ≡ x [MOD 3^v]
  let path (A : Finset ℕ) (x L : ℕ) : Finset ℕ := by
    classical exact (range L).filter (Active A x)
  have mem_path {A : Finset ℕ} {x L v : ℕ} :
      v∈path A x L ↔ v<L ∧ Active A x v := by
    classical simp [path]
  have active_congr {A : Finset ℕ} {x y v : ℕ} (xy : x ≡ y [MOD 3^v]) :
      Active A x v ↔ Active A y v := by
    unfold Active
    exact exists_congr (fun _ => exists_congr (fun _ => by
      constructor <;> rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
      · exact ⟨h₀,h₁,h₂,h₃,h₄,h₅.trans xy⟩
      · exact ⟨h₀,h₁,h₂,h₃,h₄,h₅.trans xy.symm⟩))
  have path_congr {A : Finset ℕ} {x y v : ℕ} (xy : x ≡ y [MOD 3^v]) :
      path A x v = path A y v := by
    classical
    ext i
    rw [mem_path,mem_path]
    constructor <;> rintro ⟨iv,act⟩
    · exact ⟨iv,(active_congr (xy.of_dvd (pow_dvd_pow 3 iv.le))).mp act⟩
    · exact ⟨iv,(active_congr (xy.of_dvd (pow_dvd_pow 3 iv.le))).mpr act⟩
  have path_grows {A : Finset ℕ} {x v w : ℕ} (vw : v<w) (act : Active A x v) :
      (path A x v).card < (path A x w).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro i hi
      exact mem_path.mpr ⟨(mem_path.mp hi).1.trans vw,(mem_path.mp hi).2⟩
    · intro eq
      have h := mem_path.mpr ⟨vw,act⟩
      rw [←eq] at h
      exact (Nat.lt_irrefl _) (mem_path.mp h).1
  let levelScale (A : Finset ℕ) (rank x : ℕ) : ℕ := by
    classical
    exact if h : ∃ v, Active A x v ∧ (path A x v).card=rank then 3^h.choose else 1
  have levelScale_of_active {A : Finset ℕ} {x v j : ℕ} (h : Active A x v)
      (rank : (path A x v).card=j) : levelScale A j x = 3^v := by
    classical
    have ex : ∃ v, Active A x v ∧ (path A x v).card=j := ⟨v,h,rank⟩
    dsimp only [levelScale]
    rw [dif_pos ex]
    congr 1
    rcases lt_trichotomy ex.choose v with lt|eq|gt
    · have := path_grows lt ex.choose_spec.1
      have := ex.choose_spec.2
      omega
    · exact eq
    · have := path_grows gt h
      have := ex.choose_spec.2
      omega
  have captures_at_rank {A : Finset ℕ} {x d : ℕ} (dp : 0<d)
      (hx : x∈A) (hy : x+d∈A) (hz : x+2*d∈A) :
      Captures (levelScale A (path A x (d.factorization 3)).card) x d := by
    let v := d.factorization 3
    have act : Active A x v := ⟨x,d,dp,hx,hy,hz,rfl,Nat.ModEq.refl _⟩
    have dv : 3^v ∣ d := Nat.ordProj_dvd d 3
    have xy : x ≡ x+d [MOD 3^v] := Nat.left_modEq_add_iff.mpr dv
    have xz : x ≡ x+2*d [MOD 3^v] := Nat.left_modEq_add_iff.mpr (dvd_mul_of_dvd_right dv _)
    have a := levelScale_of_active act rfl
    have b := levelScale_of_active ((active_congr xy).mp act) (congrArg Finset.card (path_congr xy).symm)
    have c := levelScale_of_active ((active_congr xz).mp act) (congrArg Finset.card (path_congr xz).symm)
    exact ⟨b.trans a.symm,c.trans a.symm,a ▸ hit_scale d dp⟩
  have extract_by_depth (A : Finset ℕ) (k : ℕ)
      (depth : ∀ x d, 0<d → x∈A → x+d∈A → x+2*d∈A →
        (path A x (d.factorization 3)).card < k) :
      ∃ S⊆A, 2^k*A.card ≤ 3^k*S.card ∧ ThreeAPFree (S : Set ℕ) := by
    classical
    have pos (j x : ℕ) : 0<levelScale A j x := by
      dsimp [levelScale]
      split <;> positivity
    obtain ⟨S,sa,ss,sf⟩ := local_extract (range k) (levelScale A) pos A
    refine ⟨S,sa,by simpa using ss,?_⟩
    have none (u d : ℕ) (dp : 0<d) (hx : u∈S) (hy : u+d∈S) (hz : u+2*d∈S) : False :=
      sf u d hx hy hz _ (mem_range.mpr (depth u d dp (sa hx) (sa hy) (sa hz)))
        (captures_at_rank dp (sa hx) (sa hy) (sa hz))
    intro x hx y hy z hz eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · have e : x+(y-x)=y := by omega
      have e' : x+2*(y-x)=z := by omega
      exact none x (y-x) (by omega) hx (by rw [e]; exact hy) (by rw [e']; exact hz)
    · have yz : z<y := by omega
      have e : z+(y-z)=y := by omega
      have e' : z+2*(y-z)=x := by omega
      exact none z (y-z) (by omega) hz (by rw [e]; exact hy) (by rw [e']; exact hx)
  have cubic_of_ternary_depth {A : Finset ℕ} {N k : ℕ} (inside : A⊆range N)
      (depth : ∀ x d, 0<d → x∈A → x+d∈A → x+2*d∈A →
        (path A x (d.factorization 3)).card < k)
      (budget : 9^k*A.card ≤ 4^k*N) : A.card^3 ≤ N*(r 3 N)^2 := by
    obtain ⟨S,sa,kept,free⟩ := extract_by_depth A k depth
    have cap := (free.le_rothNumberNat S (fun _ hx => mem_range.mp (inside (sa hx))) rfl).trans
      (roth_le_event N)
    have sq := Nat.pow_le_pow_left (kept.trans (Nat.mul_le_mul_left (3^k) cap)) 2
    have powers (b n : ℕ) : (b^n)^2 = (b^2)^n := by rw [← pow_mul,← pow_mul,mul_comm]
    rw [mul_pow,mul_pow,powers,powers] at sq
    norm_num at sq
    have a := Nat.mul_le_mul_right A.card sq
    have b := Nat.mul_le_mul_right ((r 3 N)^2) budget
    apply Nat.le_of_mul_le_mul_left (c:=4^k) _ (by positivity)
    nlinarith only [a,b]
  let Deep (A : Finset ℕ) (k x : ℕ) : Prop :=
    ∃ v, Active A x v ∧ k≤(path A x v).card
  have active_mono {A S : Finset ℕ} (sa : S⊆A) {x v : ℕ} (h : Active S x v) : Active A x v := by
    obtain ⟨u,d,dp,h₁,h₂,h₃,h₄,h₅⟩ := h
    exact ⟨u,d,dp,sa h₁,sa h₂,sa h₃,h₄,h₅⟩
  have many_deep {A : Finset ℕ} {k N : ℕ} (inside : A⊆range N)
      (budget : 9^k*A.card ≤ 4^k*N) (bad : 8*N*(r 3 N)^2 < A.card^3) :
      ∃ D⊆A, A.card < 2*D.card ∧ ∀ x∈D, Deep A k x := by
    classical
    let D := A.filter (Deep A k)
    let S := A.filter (fun x => ¬Deep A k x)
    have sa : S⊆A := filter_subset _ _
    refine ⟨D,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
    have sz : D.card+S.card=A.card := A.card_filter_add_card_filter_not (Deep A k)
    by_contra! h
    have loss : A.card ≤ 2*S.card := by omega
    have depth (u d : ℕ) (dp : 0<d) (hx : u∈S) (hy : u+d∈S) (hz : u+2*d∈S) :
        (path S u (d.factorization 3)).card < k := by
      have sub : path S u (d.factorization 3) ⊆ path A u (d.factorization 3) := by
        intro i hi
        exact mem_path.mpr ⟨(mem_path.mp hi).1,active_mono sa (mem_path.mp hi).2⟩
      have cap := card_le_card sub
      by_contra! ge
      exact (mem_filter.mp hx).2 ⟨_,⟨u,d,dp,sa hx,sa hy,sa hz,rfl,Nat.ModEq.refl _⟩,ge.trans cap⟩
    have cubic := cubic_of_ternary_depth (sa.trans inside) depth
      ((Nat.mul_le_mul_left _ (card_le_card sa)).trans budget)
    have loss3 := Nat.pow_le_pow_left loss 3
    nlinarith only [bad,cubic,loss3]
  have deep_each_row {p M k : ℕ} {B : Fin 4 → Finset ℕ} (p2 : 2≤p)
      (rows : ∀ j, B j ⊆ range M ∧ (p-1)*r 4 M ≤ p*(B j).card ∧
        ∀ u d : ℕ, 0<d → ¬∀ i<4, u+i*d∈B j)
      (budget : 9^k*(∑ j,(B j).card) ≤ 4^k*M)
      (bad : 1024*(4*M)*(r 3 (4*M))^2 < (∑ j,(B j).card)^3) (j : Fin 4) :
      ∃ D⊆B j, (B j).card < 2*D.card ∧ ∀ x∈D, Deep (B j) k x := by
    have mass := mass_comparison p2 rows j
    have upper := Nat.pow_le_pow_left mass 3
    have single := Finset.single_le_sum (s:=Finset.univ) (f:=fun i : Fin 4 => (B i).card)
      (fun i _ => Nat.zero_le _) (mem_univ j)
    have mono : r 3 M ≤ r 3 (4*M) :=
      OMA.R_Erdos142_erdos_142_variants_lower_R2.maxCard_monotone 3 (by omega)
    have comp := Nat.mul_le_mul_left (8*M) (Nat.pow_le_pow_left mono 2)
    apply many_deep (rows j).1 ((Nat.mul_le_mul_left _ single).trans budget)
    nlinarith only [bad,upper,comp]
  have deep_spread {p M k : ℕ} {B : Fin 4 → Finset ℕ} (p2 : 2≤p)
      (rows : ∀ j, B j ⊆ range M ∧ (p-1)*r 4 M ≤ p*(B j).card ∧
        ∀ u d : ℕ, 0<d → ¬∀ i<4, u+i*d∈B j)
      (dense : 4*M≤(∑ j,(B j).card)^2)
      (budget : 9^k*(∑ j,(B j).card) ≤ 4^k*M)
      (bad : 1024*(4*M)*(r 3 (4*M))^2 < (∑ j,(B j).card)^3) (j : Fin 4) :
      ∃ D⊆B j, (B j).card < 2*D.card ∧ (∀ x∈D, Deep (B j) k x) ∧
        2^k < 8*(D.image (fun x => x%3^k)).card := by
    obtain ⟨D,sub,mass,deep⟩ := deep_each_row p2 rows budget bad j
    refine ⟨D,sub,mass,deep,?_⟩
    let s := ∑ j, (B j).card
    let b := (B j).card
    let h := (D.image (fun x => x%3^k)).card
    have spread : 2^k*D.card ≤ h*(r 4 M+2^k) := cylinder_sum_bound (rows j).1 (rows j).2.2 sub k
    have near : r 4 M ≤ 2*b := by
      have pos : 0<p-1 := by omega
      apply Nat.le_of_mul_le_mul_left (c:=p-1) _ pos
      have part := (rows j).2.1
      change (p-1)*r 4 M ≤ p*b at part
      nlinarith [Nat.mul_le_mul_right b (show p≤2*(p-1) by omega)]
    have s_pos : 0<s := by
      change _ < s^3 at bad
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at bad
    have b_pos : 0<b := by
      have : s≤8*b := mass_comparison p2 rows j
      omega
    have eight : 4^k*(2^k*s) ≤ 4^k*M := by
      rw [←Nat.mul_assoc,←Nat.mul_pow]
      exact (Nat.mul_le_mul_right s (Nat.pow_le_pow_left (show 4*2≤9 by decide) k)).trans budget
    have two := Nat.le_of_mul_le_mul_left eight (by positivity : 0<4^k)
    have two' : 4*(2^k)*s ≤ s*s := by
      change 4*M ≤ s^2 at dense
      nlinarith only [two,dense]
    have small : 4*2^k ≤ s := Nat.le_of_mul_le_mul_right two' s_pos
    have sb : s≤8*b := mass_comparison p2 rows j
    have cap : r 4 M+2^k ≤ 4*b := by omega
    have whole := spread.trans (Nat.mul_le_mul_left h cap)
    have strict := Nat.mul_lt_mul_of_pos_left mass (by positivity : 0<2^k)
    change 2^k < 8*h
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    change b < 2*D.card at mass
    nlinarith only [whole,strict]
  let activeResidues (A : Finset ℕ) (k : ℕ) : Finset ℕ := by
    classical exact (A.filter (Deep A k)).image (fun x => x%3^k)
  let Reflected (A B : Finset ℕ) (k t : ℕ) : Finset (ℕ×ℕ) :=
    ((activeResidues A k)×ˢ(activeResidues B k)).filter (fun e => e.1+e.2=t)
  have activeResidues_inside (A : Finset ℕ) (k : ℕ) : activeResidues A k ⊆ range (3^k) := by
    classical
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  have paired_deep_residues {p M k : ℕ} {B : Fin 4 → Finset ℕ} (p2 : 2≤p)
      (rows : ∀ j, B j ⊆ range M ∧ (p-1)*r 4 M ≤ p*(B j).card ∧
        ∀ u d : ℕ, 0<d → ¬∀ i<4, u+i*d∈B j)
      (dense : 4*M≤(∑ j,(B j).card)^2)
      (budget : 9^k*(∑ j,(B j).card) ≤ 4^k*M)
      (bad : 1024*(4*M)*(r 3 (4*M))^2 < (∑ j,(B j).card)^3) (i j : Fin 4) :
      ∃ t<2*3^k, 4^k < 128*3^k*(Reflected (B i) (B j) k t).card := by
    classical
    have sizes (u : Fin 4) : 2^k < 8*(activeResidues (B u) k).card := by
      obtain ⟨D,sub,_,deep,big⟩ := deep_spread p2 rows dense budget bad u
      have inc : D.image (fun x => x%3^k) ⊆ activeResidues (B u) k := by
        apply Finset.image_mono
        intro x hx
        exact mem_filter.mpr ⟨sub hx,deep x hx⟩
      exact big.trans_le (Nat.mul_le_mul_left 8 (card_le_card inc))
    obtain ⟨t,tt,num⟩ := large_reflection (by positivity : 0<3^k)
      (activeResidues_inside (B i) k) (activeResidues_inside (B j) k)
    change _ ≤ (2*3^k)*(Reflected (B i) (B j) k t).card at num
    refine ⟨t,tt,?_⟩
    have prod := Nat.mul_lt_mul_of_pos_right (sizes i) (by positivity : 0<2^k)
    have prod' := Nat.mul_le_mul_left (8*(activeResidues (B i) k).card) (sizes j).le
    have last := Nat.mul_le_mul_left 64 num
    have powers : (2^k)*(2^k)=4^k := by rw [←Nat.mul_pow]
    nlinarith only [prod,prod',last,powers]
  intro p M B p2 rows dense bad k cost
  exact ⟨deep_each_row p2 rows cost bad,paired_deep_residues p2 rows dense cost bad⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2.H1 := by
  classical
  let mass (B : Fin 4 → Finset ℕ) : ℕ := ∑ j,(B j).card
  let rowIndex (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
  let Occupied (B : Fin 4 → Finset ℕ) (n : ℕ) : Prop := n/4 ∈ B (rowIndex n)
  let ReflectedRun (B : Fin 4 → Finset ℕ) : Prop :=
    ∃ a b c d : ℕ, a<b ∧ b<c ∧ c<d ∧ a+d=b+c ∧ d-a=3*(c-b) ∧ a%4≠b%4 ∧
      Occupied B a ∧ Occupied B b ∧ Occupied B c ∧ Occupied B d
  let MixedFree (B : Fin 4 → Finset ℕ) : Prop :=
    ∀ (j : Fin 4 → Fin 4) (u : Fin 4 → ℕ), j 0 ≠ j 1 → (∀ i, u i ∈ B (j i)) →
      (j 0).val+4*u 0+((j 2).val+4*u 2) = 2*((j 1).val+4*u 1) →
      (j 1).val+4*u 1+((j 3).val+4*u 3) = 2*((j 2).val+4*u 2) → False
  have mixed_iff_no_reflected (B : Fin 4 → Finset ℕ) : MixedFree B ↔ ¬ReflectedRun B := by
    constructor
    · intro mixed h
      obtain ⟨a,b,c,d,ab,bc,cd,sum,gap,neq,ha,hb,hc,hd⟩ := h
      let pts : Fin 4 → ℕ := ![a,b,c,d]
      have coords (i : Fin 4) : (rowIndex (pts i)).val+4*(pts i/4)=pts i := Nat.mod_add_div _ _
      apply mixed (fun i => rowIndex (pts i)) (fun i => pts i/4)
      · exact fun eq => neq (congrArg Fin.val eq)
      · intro i; fin_cases i <;> assumption
      · simp only [coords]; change a+c=2*b; omega
      · simp only [coords]; change b+d=2*c; omega
    · intro no j u different mem ha hb
      let x := fun i => (j i).val+4*u i
      have rem (i : Fin 4) : x i % 4 = (j i).val := by dsimp [x]; have := (j i).isLt; omega
      have occ (i : Fin 4) : Occupied B (x i) := by
        have e : rowIndex (x i)=j i := Fin.ext (rem i)
        have div : x i / 4 = u i := by dsimp [x]; have := (j i).isLt; omega
        change x i/4∈B (rowIndex (x i))
        rw [e,div]; exact mem i
      have neq : x 0%4≠x 1%4 := fun h => different (Fin.ext ((rem 0).symm.trans (h.trans (rem 1))))
      change x 0+x 2=2*x 1 at ha
      change x 1+x 3=2*x 2 at hb
      apply no
      by_cases lt : x 0<x 1
      · exact ⟨x 0,x 1,x 2,x 3,lt,by omega,by omega,by omega,by omega,neq,occ 0,occ 1,occ 2,occ 3⟩
      · have gt : x 1<x 0 := by omega
        have rev : x 3%4≠x 2%4 := by omega
        exact ⟨x 3,x 2,x 1,x 0,by omega,by omega,gt,by omega,by omega,rev,occ 3,occ 2,occ 1,occ 0⟩
  rintro cert ⟨p,K,p2,incidence⟩
  refine ⟨p,max K 1024,p2,?_⟩
  intro M B pos rows mixed dense
  by_contra! excess
  have lower (L : ℕ) (le : L ≤ max K 1024) : L*(4*M)*(r 3 (4*M))^2 < (mass B)^3 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)).trans_lt excess
  have profile := cert p M B p2 rows dense (lower _ (le_max_right _ _))
  exact (mixed_iff_no_reflected B).mp mixed
    (incidence M B pos rows dense profile (lower _ (le_max_left _ _)))

theorem from_reflections (h : H2) : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2.H1 := main profile_of_excess h


end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1

