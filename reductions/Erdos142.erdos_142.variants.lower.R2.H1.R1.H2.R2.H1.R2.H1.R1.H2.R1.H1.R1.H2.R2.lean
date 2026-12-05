import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib

/-! A proper four-progression-free digit box stays proper when doubled. Centered layers then transfer independent sets to its scalar image. The four-term interval criterion follows the merged progression-multiplicity reduction. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R2
open Finset
open scoped BigOperators Classical

private theorem no_four_start {A : Set ℕ} (hA : A.IsAPOfLengthFree 4) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ A := by
  rintro ⟨a,d,hd,hterms⟩
  let f := fun i : ℕ => a + i*d
  let T : Finset ℕ := (Finset.range 4).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have ht : (T:Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext x
    simp [T,f]
  have hc : T.card=4 := by simp [T,Finset.card_image_of_injective _ hf]
  have sub : (T:Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  exact absurd (hA _ sub ⟨a,d,by simp [hc],ht⟩) (by decide)

private theorem increasing_impossible {P : Set ℕ} (hf : P.IsAPOfLengthFree 4)
    {u v w z : ℕ} (hu : u∈P) (hv : v∈P) (hw : w∈P) (hz : z∈P)
    (e : u+w=v+v) (g : v+z=w+w) (lt : u<v) : False := by
  apply (no_four_start hf)
  refine ⟨u,v-u,by omega,?_⟩
  intro i hi
  interval_cases i <;> first
    | simpa using hu
    | exact (show u+1*(v-u)=v by omega).symm ▸ hv
    | exact (show u+2*(v-u)=w by omega).symm ▸ hw
    | exact (show u+3*(v-u)=z by omega).symm ▸ hz

private theorem four_constant {P : Set ℕ} (hf : P.IsAPOfLengthFree 4)
    {u v w z : ℕ} (hu : u∈P) (hv : v∈P) (hw : w∈P) (hz : z∈P)
    (e : u+w=v+v) (g : v+z=w+w) : u=v ∧ w=v := by
  rcases lt_trichotomy u v with h|h|h
  · exact (increasing_impossible hf hu hv hw hz e g h).elim
  · omega
  · exact (increasing_impossible hf hz hw hv hu (by omega) (by omega) (by omega)).elim

private theorem four_digits {a b : ℕ} (ha : a<5) (hb : b<5) :
    ∃ u v w z : ℕ, u<3 ∧ v<3 ∧ w<3 ∧ z<3 ∧
      u+w+b=v+v+a ∧ v+z+a=w+w+b := by
  by_cases le : b≤a
  · let c := a-b
    exact ⟨c/2,0,(c+1)/2,c%2,by dsimp [c]; omega,by decide,
      by dsimp [c]; omega,by omega,by dsimp [c]; omega,by dsimp [c]; omega⟩
  · let c := b-a
    exact ⟨c%2,(c+1)/2,0,c/2,by omega,by dsimp [c]; omega,by decide,
      by dsimp [c]; omega,by dsimp [c]; omega,by dsimp [c]; omega⟩

private theorem double_proper {r b : ℕ} (f : (Fin r → ℕ) →+ ℕ)
    (proper : Set.InjOn f (Behrend.box r 3 : Set (Fin r → ℕ)))
    (free : (((Behrend.box r 3).image (fun x => b+f x) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4) :
    Set.InjOn f (Behrend.box r 5 : Set (Fin r → ℕ)) := by
  intro a ha c hc eq
  choose u v w z hu hv hw hz e g using fun i => four_digits
    (Behrend.mem_box.mp ha i) (Behrend.mem_box.mp hc i)
  have mu := Behrend.mem_box.mpr hu
  have mv := Behrend.mem_box.mpr hv
  have mw := Behrend.mem_box.mpr hw
  have mz := Behrend.mem_box.mpr hz
  have first : u+w+c=v+v+a := funext e
  have second : v+z+a=w+w+c := funext g
  have e1 := congrArg f first
  have e2 := congrArg f second
  simp only [map_add,eq] at e1 e2
  have inside (x : Fin r → ℕ) (hx : x∈Behrend.box r 3) :
      b+f x ∈ (Behrend.box r 3).image (fun y => b+f y) := Finset.mem_image_of_mem _ hx
  obtain ⟨uv,wv⟩ := four_constant free (inside u mu) (inside v mv) (inside w mw) (inside z mz)
    (by omega) (by omega)
  have U : u=v := proper mu mv (Nat.add_left_cancel uv)
  have W : w=v := proper mw mv (Nat.add_left_cancel wv)
  rw [U,W] at first
  exact (add_left_cancel first).symm

private theorem model_size {r b N : ℕ} (f : (Fin r → ℕ) →+ ℕ)
    (inj : Set.InjOn f (Behrend.box r 5 : Set (Fin r → ℕ)))
    (range : (Behrend.box r 3).image (fun x => b+f x) ⊆ Icc 1 N) : 5^r ≤ 2*N := by
  let g := fun x : Fin r → ℕ => (b+b)+f x
  have ig : Set.InjOn g (Behrend.box r 5 : Set (Fin r → ℕ)) := fun _ hx _ hy h =>
    inj hx hy (Nat.add_left_cancel h)
  have sub : (Behrend.box r 5).image g ⊆ Icc 1 (2*N) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    let y := fun i : Fin r => x i / 2
    let z := fun i : Fin r => (x i+1)/2
    have Y : y∈Behrend.box r 3 := Behrend.mem_box.mpr fun i => by
      have h := Behrend.mem_box.mp hx i
      dsimp [y]; omega
    have Z : z∈Behrend.box r 3 := Behrend.mem_box.mpr fun i => by
      have h := Behrend.mem_box.mp hx i
      dsimp [z]; omega
    have sum : x=y+z := by funext i; change x i = x i / 2 + (x i+1)/2; omega
    have cy := Finset.mem_Icc.mp (range (Finset.mem_image_of_mem _ Y))
    have cz := Finset.mem_Icc.mp (range (Finset.mem_image_of_mem _ Z))
    change 1 ≤ b+f y ∧ b+f y ≤ N at cy
    change 1 ≤ b+f z ∧ b+f z ≤ N at cz
    apply Finset.mem_Icc.mpr
    change 1 ≤ b+b+f x ∧ b+b+f x ≤ 2*N
    rw [sum,map_add]
    omega
  have count := Finset.card_le_card sub
  rwa [Finset.card_image_of_injOn ig,Behrend.card_box,Nat.card_Icc 1 (2*N)] at count

private theorem layer_rigid {r k : ℕ} {x y z : Fin r → ℕ}
    (hx : x∈Behrend.box r 3) (hy : y∈Behrend.box r 3) (hz : z∈Behrend.box r 3)
    (ex : (Finset.univ.filter fun i => x i=1).card = k)
    (ey : (Finset.univ.filter fun i => y i=1).card = k)
    (eq : x+z=y+y) : x=y := by
  have coord (i : Fin r) : x i+z i=y i+y i := congrFun eq i
  have sub : (Finset.univ.filter fun i => x i=1) ⊆ (Finset.univ.filter fun i => y i=1) := by
    intro i hi
    have val := (Finset.mem_filter.mp hi).2
    have h := coord i
    have hl := Behrend.mem_box.mp hz i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have same := Finset.eq_of_subset_of_card_le sub (ey.trans ex.symm).le
  funext i
  have h := coord i
  have X := Behrend.mem_box.mp hx i
  have Y := Behrend.mem_box.mp hy i
  have Z := Behrend.mem_box.mp hz i
  by_contra ne
  have yi : y i=1 := by omega
  have mem : i ∈ Finset.univ.filter (fun j => y j=1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,yi⟩
  rw [←same] at mem
  exact ne ((Finset.mem_filter.mp mem).2.trans yi.symm)

private theorem positive_share {a b : ℕ} (p : 0<a) (q : a≤2*b) : 0<b := by omega

private theorem share_bound {a w v N : ℕ} (h : a≤2*w) (c : w^3≤7*N*v^2) :
    a^3 ≤ 56*N*v^2 := calc
  _ ≤ (2*w)^3 := Nat.pow_le_pow_left h 3
  _ = 8*w^3 := by ring
  _ ≤ 8*(7*N*v^2) := Nat.mul_le_mul_left 8 c
  _ = _ := by ring

private theorem extract_model (layer : ∀ (N r : ℕ) (W : Finset (Fin r → ℕ)), W ⊆ Behrend.box r 3 → W.Nonempty → 5^r ≤ 2*N →
    ∃ k : ℕ, let V := W.filter (fun x => (Finset.univ.filter fun i => x i=1).card=k)
             V.Nonempty ∧ W.card^3 ≤ 7*N*V.card^2) {A : Finset ℕ} {N r b : ℕ}
    (ha : A.Nonempty) (f : (Fin r → ℕ) →+ ℕ)
    (proper : Set.InjOn f (Behrend.box r 3 : Set (Fin r → ℕ)))
    (range : (Behrend.box r 3).image (fun x => b+f x) ⊆ Icc 1 N)
    (free : (((Behrend.box r 3).image (fun x => b+f x) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4)
    (share : A.card ≤ 2*(A ∩ (Behrend.box r 3).image (fun x => b+f x)).card) :
    ∃ B ⊆ A, B.Nonempty ∧ (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∉B) ∧
      A.card^3 ≤ 56*N*B.card^2 := by
  classical
  let g := fun x : Fin r → ℕ => b+f x
  let W := (Behrend.box r 3).filter (fun x => g x∈A)
  have cover : A ∩ (Behrend.box r 3).image g ⊆ W.image g := by
    intro x hx
    obtain ⟨mem,img⟩ := Finset.mem_inter.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp img
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv,mem⟩)
  have hw : A.card ≤ 2*W.card := share.trans
    (Nat.mul_le_mul_left 2 ((Finset.card_le_card cover).trans Finset.card_image_le))
  have Wpos := Finset.card_pos.mp (positive_share (Finset.card_pos.mpr ha) hw)
  have inj := double_proper f proper free
  obtain ⟨k,non,size⟩ := layer N r W (Finset.filter_subset _ _) Wpos (model_size f inj range)
  let V := W.filter (fun x => (Finset.univ.filter fun i => x i=1).card=k)
  have hV (x : Fin r → ℕ) (hx : x∈V) :
      x∈Behrend.box r 3 ∧ g x∈A ∧ (Finset.univ.filter fun i => x i=1).card=k := by
    obtain ⟨hm,eq⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2,eq⟩
  have ig : Set.InjOn g (V : Set (Fin r → ℕ)) := fun x hx y hy eq =>
    proper (hV _ hx).1 (hV _ hy).1 (Nat.add_left_cancel eq)
  refine ⟨V.image g,?_,Finset.Nonempty.image non g,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (hV _ hx).2.1
  · intro a t ht h0 h1 h2
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp h0
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp h1
    obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp h2
    change b+f x=a at ex
    change b+f y=a+t at ey
    change b+f z=a+2*t at ez
    have boxsum {u v : Fin r → ℕ} (mu : u ∈ Behrend.box r 3) (mv : v ∈ Behrend.box r 3) :
        u+v ∈ Behrend.box r 5 := Behrend.mem_box.mpr fun i => by
      have hu := Behrend.mem_box.mp mu i
      have hv := Behrend.mem_box.mp mv i
      change u i+v i<5
      omega
    have sums : f (x+z)=f (y+y) := by rw [map_add,map_add]; omega
    have coords := inj (boxsum (hV _ hx).1 (hV _ hz).1) (boxsum (hV _ hy).1 (hV _ hy).1) sums
    have xy := layer_rigid (hV _ hx).1 (hV _ hy).1 (hV _ hz).1 (hV _ hx).2.2 (hV _ hy).2.2 coords
    rw [xy] at ex
    omega
  · rw [Finset.card_image_of_injOn ig]
    exact share_bound hw size

/-- A centered digit layer in a finite subset of the ternary grid. -/
def H1 : Prop :=
  ∀ (N r : ℕ) (W : Finset (Fin r → ℕ)), W ⊆ Behrend.box r 3 → W.Nonempty → 5^r ≤ 2*N →
    ∃ k : ℕ, let V := W.filter (fun x => (Finset.univ.filter fun i => x i=1).card=k)
             V.Nonempty ∧ W.card^3 ≤ 7*N*V.card^2

/-- The case in which no proper four-free ternary box in the ambient interval carries half the set. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    let S := (A ×ˢ A).image (fun p => p.1+p.2)
    S.card^2 ≤ N*A.card → N^3 < A.card^4 →
    (∀ D : Finset (ZMod (2*N+1)), ThreeAPFree (D : Set (ZMod (2*N+1))) →
      N*D.card^2 < A.card*(2*N+1)^2) →
    N*A.card^3 < S.card^2 * (∑ t ∈ Icc 1 N, (A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A)).card^2) →
    (∀ m : ℕ, 0 < m → m ≤ N → ∀ D : Finset (ZMod m), ThreeAPFree (D : Set (ZMod m)) →
      A.card*m^2 ≤ N*D.card^2 →
      ∃ P : Finset (Finset ℕ), (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
        (∀ e ∈ P, ∃ a t : ℕ, 0 < t ∧ m ∣ t ∧ a ∈ A ∧ a+t ∈ A ∧ a+2*t ∈ A ∧
          e = {a,a+t,a+2*t}) ∧ A.card < 6*P.card) →
    (∀ m : ℕ, 0 < m → m ≤ N → ∀ D : Finset (ZMod m),
      ThreeAPFree (D : Set (ZMod m)) → A.card*m^2 ≤ N*D.card^2 →
      m^2 < N*A.card) →
    ¬ (∃ (r b : ℕ) (f : (Fin r → ℕ) →+ ℕ), let U := Behrend.box r 3
        let P := U.image (fun x => b+f x)
        Set.InjOn f (U : Set (Fin r → ℕ)) ∧ P ⊆ Icc 1 N ∧
          (P : Set ℕ).IsAPOfLengthFree 4 ∧ A.card ≤ 2*(A ∩ P).card) →
    ∃ B ⊆ A, B.Nonempty ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∉ B) ∧
      A.card^3 ≤ L*N*B.card^2

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro layer ⟨K,rest⟩
  refine ⟨max 56 K,?_⟩
  intro N A hN sub free flat rich S small dense cyclic moment matchings low
  by_cases model : (∃ (r b : ℕ) (f : (Fin r → ℕ) →+ ℕ), let U := Behrend.box r 3
        let P := U.image (fun x => b+f x)
        Set.InjOn f (U : Set (Fin r → ℕ)) ∧ P ⊆ Icc 1 N ∧
          (P : Set ℕ).IsAPOfLengthFree 4 ∧ A.card ≤ 2*(A ∩ P).card)
  · obtain ⟨r,b,f,inj,range,freeP,share⟩ := model
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (hN.trans rich)
    have non : A.Nonempty := ⟨p.1,(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩
    obtain ⟨B,ba,bn,bfree,sz⟩ := extract_model layer non f inj range freeP share
    exact ⟨B,ba,bn,bfree,sz.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _)))⟩
  · obtain ⟨B,ba,bn,bfree,sz⟩ := rest N A hN sub free flat rich small dense cyclic moment matchings low model
    exact ⟨B,ba,bn,bfree,sz.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))⟩

private theorem centered_scalar (r : ℕ) : 2*(r+1)^2*3^r ≤ 7*5^r := by
  by_cases small : r<3
  · interval_cases r <;> decide
  have lo : 3≤r := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  clear small lo
  induction j with
  | zero => decide
  | succ j ih =>
    let d := 3+j
    have growth : 3*(d+2)^2 ≤ 5*(d+1)^2 := by
      dsimp [d]
      calc
        _ ≤ 3*(3+j+2)^2 + (2*j^2+10*j+5) := Nat.le_add_right _ _
        _ = _ := by ring
    change 2*((d+1)+1)^2*3^(d+1) ≤ 7*5^(d+1)
    calc
      _ = (2*3^d)*(3*(d+2)^2) := by rw [pow_succ (3:ℕ) d]; ring
      _ ≤ (2*3^d)*(5*(d+1)^2) := Nat.mul_le_mul_left _ growth
      _ = 5*(2*(d+1)^2*3^d) := by ring
      _ ≤ 5*(7*5^d) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (5:ℕ) d]; ring

theorem centered_count : H1 := by
  classical
  intro N r W sub non cap
  let coord := fun x : Fin r → ℕ => (Finset.univ.filter fun i => x i=1).card
  let V := fun k : ℕ => W.filter (fun x => coord x=k)
  let I := Finset.range (r+1)
  have into : ∀ x ∈ W, coord x ∈ I := by
    intro x hx
    have le := Finset.card_le_card (Finset.filter_subset (fun i : Fin r => x i=1) Finset.univ)
    simpa [coord,I,Nat.lt_succ_iff] using le
  have ni : I.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k,hk,maximal⟩ := I.exists_max_image (fun j => (V j).card) ni
  have total : W.card ≤ (r+1)*(V k).card := calc
    _ = ∑ j ∈ I, (V j).card := Finset.card_eq_sum_card_fiberwise (f := coord) (fun x hx => into x hx)
    _ ≤ ∑ _j ∈ I, (V k).card := Finset.sum_le_sum (fun j hj => maximal j hj)
    _ = _ := by simp [I]
  have nz : (V k).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! zero
    have bad : (V k).card=0 := by omega
    rw [bad,mul_zero] at total
    exact (Nat.not_le_of_gt (Finset.card_pos.mpr non)) total
  refine ⟨k,nz,?_⟩
  have amax : W.card ≤ 3^r := (Finset.card_le_card sub).trans_eq Behrend.card_box
  have s := centered_scalar r
  have h : 2*W.card^3 ≤ 2*(7*N*(V k).card^2) := calc
    _ = 2*(W.card*W.card^2) := by ring
    _ ≤ 2*(3^r*((r+1)*(V k).card)^2) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul amax (Nat.pow_le_pow_left total 2))
    _ = (2*(r+1)^2*3^r)*(V k).card^2 := by ring
    _ ≤ (7*5^r)*(V k).card^2 := Nat.mul_le_mul_right _ s
    _ ≤ (7*(2*N))*(V k).card^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h (by decide : 0<2)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R2
