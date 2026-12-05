import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2

/-! A count of simple primes via ternary routing and Cunningham chains of the second kind.
Credit to @cipherianable for the parent residue decomposition and the merged single-source lemmas. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1


/-- A residue hit in a prime chain can only be the sieving prime itself. -/
lemma residue_block {r b L : ℕ} (hr : r.Prime) (large : r<b)
    (terms : ∀ j<L, (2^j*(b-1)+1).Prime)
    (cover : ∀ u : Fin r, u.val ≠ 0 → ∃ j : Fin L, (2^j.val*u.val+1)%r=0) :
    (b-1)%r=0 := by
  by_contra bad
  obtain ⟨j,hit⟩ := cover ⟨(b-1)%r,Nat.mod_lt _ hr.pos⟩ bad
  change (2^j.val*((b-1)%r)+1)%r=0 at hit
  have hmod : (2^j.val*(b-1)+1)%r=0 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hit
  have same := (Nat.prime_dvd_prime_iff_eq hr (terms j j.isLt)).mp
    (Nat.dvd_of_mod_eq_zero hmod)
  have pos : 0 < 2^j.val := by positivity
  have ge := Nat.le_mul_of_pos_left (b-1) pos
  omega

/-- Thirty-six large prime vertices in a doubling run force the entire odd modulus. -/
lemma wheel {b : ℕ} (large : 37 < b)
    (terms : ∀ j<36, (2^j*(b-1)+1).Prime) :
    (b-1)%14576705=0 := by
  let idx5 : Fin 5 → Fin 4 := fun u => ([0,2,1,3,0] : List (Fin 4))[u.val]!
  have tab5 : ∀ u : Fin 5, u.val ≠ 0 → (2^(idx5 u).val*u.val+1)%5=0 := by decide
  have h5 := Nat.dvd_of_mod_eq_zero (residue_block (r:=5) (b:=b) (L:=4) (by norm_num) (by omega)
    (fun j hj => terms j (by omega)) (fun u hu => ⟨idx5 u,tab5 u hu⟩))
  let idx11 : Fin 11 → Fin 10 := fun u => ([0,5,4,7,3,1,6,8,2,9,0] : List (Fin 10))[u.val]!
  have tab11 : ∀ u : Fin 11, u.val ≠ 0 → (2^(idx11 u).val*u.val+1)%11=0 := by decide
  have h11 := Nat.dvd_of_mod_eq_zero (residue_block (r:=11) (b:=b) (L:=10) (by norm_num) (by omega)
    (fun j hj => terms j (by omega)) (fun u hu => ⟨idx11 u,tab11 u hu⟩))
  have d55 : 55 ∣ b-1 := (show Nat.Coprime 5 11 by decide).mul_dvd_of_dvd_of_dvd h5 h11
  let idx13 : Fin 13 → Fin 12 := fun u => ([0,6,5,2,4,9,1,7,3,10,8,11,0] : List (Fin 12))[u.val]!
  have tab13 : ∀ u : Fin 13, u.val ≠ 0 → (2^(idx13 u).val*u.val+1)%13=0 := by decide
  have h13 := Nat.dvd_of_mod_eq_zero (residue_block (r:=13) (b:=b) (L:=12) (by norm_num) (by omega)
    (fun j hj => terms j (by omega)) (fun u hu => ⟨idx13 u,tab13 u hu⟩))
  have d715 : 715 ∣ b-1 := (show Nat.Coprime 55 13 by decide).mul_dvd_of_dvd_of_dvd d55 h13
  let idx19 : Fin 19 → Fin 18 := fun u => ([0,9,8,14,7,11,13,3,6,1,10,15,12,4,2,16,5,17,0] : List (Fin 18))[u.val]!
  have tab19 : ∀ u : Fin 19, u.val ≠ 0 → (2^(idx19 u).val*u.val+1)%19=0 := by decide
  have h19 := Nat.dvd_of_mod_eq_zero (residue_block (r:=19) (b:=b) (L:=18) (by norm_num) (by omega)
    (fun j hj => terms j (by omega)) (fun u hu => ⟨idx19 u,tab19 u hu⟩))
  have d13585 : 13585 ∣ b-1 := (show Nat.Coprime 715 19 by decide).mul_dvd_of_dvd_of_dvd d715 h19
  let idx29 : Fin 29 → Fin 28 := fun u => ([0,14,13,9,12,20,8,2,11,4,19,17,7,24,1,15,10,21,3,5,18,25,16,22,6,26,23,27,0] : List (Fin 28))[u.val]!
  have tab29 : ∀ u : Fin 29, u.val ≠ 0 → (2^(idx29 u).val*u.val+1)%29=0 := by decide
  have h29 := Nat.dvd_of_mod_eq_zero (residue_block (r:=29) (b:=b) (L:=28) (by norm_num) (by omega)
    (fun j hj => terms j (by omega)) (fun u hu => ⟨idx29 u,tab29 u hu⟩))
  have d393965 : 393965 ∣ b-1 := (show Nat.Coprime 13585 29 by decide).mul_dvd_of_dvd_of_dvd d13585 h29
  let idx37 : Fin 37 → Fin 36 := fun u => ([0,18,17,28,16,31,27,22,15,2,30,24,26,7,21,5,14,11,1,19,29,32,23,3,25,8,6,12,20,33,4,9,13,34,10,35,0] : List (Fin 36))[u.val]!
  have tab37 : ∀ u : Fin 37, u.val ≠ 0 → (2^(idx37 u).val*u.val+1)%37=0 := by decide
  have h37 := Nat.dvd_of_mod_eq_zero (residue_block (r:=37) (b:=b) (L:=36) (by norm_num) (by omega)
    (fun j hj => terms j (by omega)) (fun u hu => ⟨idx37 u,tab37 u hu⟩))
  have d14576705 : 14576705 ∣ b-1 := (show Nat.Coprime 393965 37 by decide).mul_dvd_of_dvd_of_dvd d393965 h37
  exact Nat.mod_eq_zero_of_dvd d14576705

/-- Unroll a path until its first exceptional vertex, or produce a whole prime block. -/
lemma unroll {A D : Finset ℕ}
    (pos : ∀ p∈A, 1≤p)
    (step : ∀ p∈A, p∉D → ∃ r∈A, p+1=2*r)
    (L p : ℕ) (hp : p∈A) :
    (∃ b∈D, ∃ j<L, p=2^j*(b-1)+1) ∨
    (∃ b∈A, p=2^L*(b-1)+1 ∧ ∀ j≤L, 2^j*(b-1)+1 ∈ A) := by
  induction L generalizing p with
  | zero =>
    right
    have eq : 2^0*(p-1)+1=p := by simp; have := pos p hp; omega
    exact ⟨p,hp,eq.symm,fun j hj => by
      obtain rfl : j=0 := by omega
      rwa [eq]⟩
  | succ L ih =>
    by_cases hd : p∈D
    · left
      exact ⟨p,hd,0,by omega, by simp; have := pos p hp; omega⟩
    obtain ⟨r,hr,edge⟩ := step p hp hd
    rcases ih r hr with ⟨b,hb,j,hj,form⟩ | ⟨b,hb,form,terms⟩
    · left
      refine ⟨b,hb,j+1,by omega,?_⟩
      rw [pow_succ]; nlinarith only [edge,form]
    · right
      have form' : p=2^(L+1)*(b-1)+1 := by rw [pow_succ]; nlinarith only [edge,form]
      refine ⟨b,hb,form',fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le hj with lt|rfl
      · exact terms j (by omega)
      · simpa only [← form'] using hp

set_option maxRecDepth 5000 in
private lemma small_table : ∀ u : Fin 38, ∃ j : Fin 4, ¬(2^j.val*(u.val-1)+1).Prime := by decide

/-- A charge per path endpoint accounts for every prime outside the sparse progression. -/
lemma wheel_count {A D : Finset ℕ} (L : ℕ) (long : 36≤L) (pr : ∀ p∈A, p.Prime)
    (step : ∀ p∈A, p∉D → ∃ r∈A, p+1=2*r) :
    let G := A.filter (fun b => 37<b ∧ (b-1)%14576705=0 ∧
      ∀ j∈Finset.range (L+1), 2^j*(b-1)+1∈A)
    A.card ≤ L*D.card+G.card := by
  classical
  let G := A.filter (fun b => 37<b ∧ (b-1)%14576705=0 ∧
      ∀ j∈Finset.range (L+1), 2^j*(b-1)+1∈A)
  let E := (D ×ˢ Finset.range L).image (fun t : ℕ × ℕ => 2^t.2*(t.1-1)+1)
  let W := G.image (fun b => 2^L*(b-1)+1)
  have inE {b j p : ℕ} (hb : b∈D) (hj : j<L) (eq : p=2^j*(b-1)+1) : p∈E :=
    Finset.mem_image.mpr ⟨(b,j),Finset.mem_product.mpr ⟨hb,Finset.mem_range.mpr hj⟩,eq.symm⟩
  have inc : A ⊆ E ∪ W := by
    intro p hp
    rcases unroll (fun x hx => (pr x hx).one_le) step L p hp with
      ⟨b,hb,j,hj,eq⟩ | ⟨b,hb,eq,path⟩
    · exact Finset.mem_union_left _ (inE hb hj eq)
    · by_cases small : b<38
      · obtain ⟨j,non⟩ := small_table ⟨b,small⟩
        exact (non (pr _ (path j (by have := j.isLt; omega)))).elim
      have hit := wheel (by omega : 37<b) (fun j hj => pr _ (path j (by omega)))
      apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,?_,eq.symm⟩)
      exact Finset.mem_filter.mpr ⟨hb,by omega,hit,fun j hj => path j (by have := Finset.mem_range.mp hj; omega)⟩
  have ce : E.card ≤ D.card*L := by
    simpa only [Finset.card_product,Finset.card_range] using Finset.card_image_le (s:=D ×ˢ Finset.range L) (f:=fun t : ℕ × ℕ => 2^t.2*(t.1-1)+1)
  have cw : W.card≤G.card := Finset.card_image_le
  have bound : E.card ≤ L*D.card := by
    rwa [Nat.mul_comm]
  exact ((Finset.card_le_card inc).trans (Finset.card_union_le ..)).trans (Nat.add_le_add bound cw)

/-- Distinct parents have disjoint child sets, so branching away from exits costs an exit. -/
lemma forest_count (L : ℕ) (long : 36≤L) {A X : Finset ℕ} (hX : X⊆A) (C : ℕ → Finset ℕ)
    (sub : ∀ p∈A, C p ⊆ A)
    (unique : ∀ p∈A, ∀ q∈A, ∀ r∈C p, r∈C q → p=q)
    (child : ∀ p∈A, p∉X → (C p).Nonempty)
    (single : ∀ p∈A, p∉X → ∀ r, C p={r} → p+1=2*r)
    (pr : ∀ p∈A, p.Prime) :
    A.card ≤ L*(2*X.card)+(A.filter (fun b => 37<b ∧ (b-1)%14576705=0 ∧
      ∀ j∈Finset.range (L+1), 2^j*(b-1)+1∈A)).card := by
  classical
  let I := A \ X
  let B := I.filter (fun p => 2≤(C p).card)
  have ofI {p : ℕ} (hp : p∈I) := Finset.mem_sdiff.mp hp
  have dis : (I : Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq ne
    exact Finset.disjoint_left.mpr (fun _ hr hs => ne (unique _ (ofI hp).1 _ (ofI hq).1 _ hr hs))
  have union_sub : I.biUnion C ⊆ A := by
    intro r hr
    obtain ⟨p,hp,mem⟩ := Finset.mem_biUnion.mp hr
    exact sub _ (ofI hp).1 mem
  have deg := Finset.card_le_card union_sub
  rw [Finset.card_biUnion dis] at deg
  have weight : ∑ p∈I, (1+(if 2≤(C p).card then 1 else 0) : ℕ) ≤ ∑ p∈I, (C p).card := by
    apply Finset.sum_le_sum
    intro p hp
    have one := Finset.card_pos.mpr (child _ (ofI hp).1 (ofI hp).2)
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_boole] at weight
  change I.card+B.card ≤ _ at weight
  have cx := Finset.card_sdiff_add_card_eq_card hX
  change I.card+X.card=A.card at cx
  have cb : B.card≤X.card := by omega
  let D := X ∪ B
  have cd := Finset.card_union_le X B
  have step : ∀ p∈A, p∉D → ∃ r∈A, p+1=2*r := by
    intro p hp hd
    have hx : p∉X := fun h => hd (Finset.mem_union_left _ h)
    have hi : p∈I := Finset.mem_sdiff.mpr ⟨hp,hx⟩
    have hnb : ¬2≤(C p).card := fun h => hd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩))
    have one := Finset.card_pos.mpr (child _ hp hx)
    obtain ⟨r,eq⟩ := Finset.card_eq_one.mp (by omega : (C p).card=1)
    exact ⟨r,sub p hp (by simp [eq]),single p hp hx r eq⟩
  have h := wheel_count L long pr step
  change D.card≤X.card+B.card at cd
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left L (by omega)) _)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

/-- A squarefree odd part congruent to one modulo three has a second distinct
prime divisor congruent to two whenever it has a first. -/
lemma second_prime {k r : ℕ} (square : Squarefree k) (mod : k%3=1)
    (hr : r∈k.primeFactors) (res : r%3=2) :
    ∃ s∈k.primeFactors, s%3=2 ∧ s≠r := by
  have div := Nat.dvd_of_mem_primeFactors hr
  have eq := Nat.mul_div_cancel' div
  have em := congrArg (fun z : ℕ => z%3) eq
  change (r*(k/r))%3=k%3 at em
  rw [Nat.mul_mod,res,mod] at em
  have rem : (k/r)%3=2 := by omega
  obtain ⟨s,pr,d,m⟩ := exists_prime_mod3 (k/r) rem
  have ds : s∣k := d.trans ⟨r,by simpa only [Nat.mul_comm] using eq.symm⟩
  refine ⟨s,Nat.mem_primeFactors.mpr ⟨pr,ds,by omega⟩,m,?_⟩
  rintro rfl
  exact Nat.squarefree_iff_prime_squarefree.mp square s pr (eq ▸ mul_dvd_mul_left s d)

/-- Apply the finite forest count to the actual odd parts of shifted primes. -/
lemma odd_forest (L : ℕ) (long : 36≤L) {P : Finset ℕ} {m : ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (h3 : 3∉P)
    (E : (2^m+1)*(1+3^7)*∏p∈P,(p+1)=2^(m+1)*3^7*∏p∈P,p) :
    let A := P.filter (fun p => p%12=1)
    let U := A.filter (fun p => (∃ q∈((p+1)/2).primeFactors, q%24=7) ∧
      ∀ q∈((p+1)/2).primeFactors, q%12=1 ∨ q%24=7)
    let J := A.filter (fun p => ∃ r∈((p+1)/2).primeFactors, r%3=2)
    J.card≤2 ∧ A.card+(L*2)*J.card ≤ L*(2*(U.card+5))+(A.filter (fun b => 37<b ∧ (b-1)%14576705=0 ∧
      ∀ j∈Finset.range (L+1), 2^j*(b-1)+1∈A)).card := by
  classical
  let A := P.filter (fun p => p%12=1)
  let U := A.filter (fun p => (∃ q∈((p+1)/2).primeFactors, q%24=7) ∧
      ∀ q∈((p+1)/2).primeFactors, q%12=1 ∨ q%24=7)
  let F := fun p : ℕ => ((p+1)/2).primeFactors
  let X := A.filter (fun p => ∃ r∈F p, r∉A)
  let C := fun p => (F p) ∩ A
  let S := P.filter (fun p => p%3=2)
  obtain ⟨src,_,uniq,_,_,sq,core,core_block⟩ := facts hP (prime_dvd_prime_pow (z:=3) (by norm_num)) E
  have inA {p : ℕ} (h : p∈A) : p∈P ∧ p%12=1 := Finset.mem_filter.mp h
  have ns {r : ℕ} (hr : r∈P) : r∉({3}:Finset ℕ) := by
    simpa only [Finset.mem_singleton] using (fun eq => h3 (eq ▸ hr) : r≠3)
  have info {p r : ℕ} (hp : p∈A) (hr : r∈F p) :
      r∈P ∧ r∣p+1 := by
    obtain ⟨mem,mod⟩ := inA hp
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hr
    have half : (p+1)/2 ∣ p+1 := ⟨2,by omega⟩
    have h2 : r≠2 := by rintro rfl; omega
    have hthree : r≠3 := by rintro rfl; omega
    exact ⟨src _ prime h2 (by simpa using hthree) p mem (div.trans half),div.trans half⟩
  have square {p : ℕ} (hp : p∈A) : Squarefree ((p+1)/2) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r prime double
    obtain ⟨mem,mod⟩ := inA hp
    have lower := (hP p mem).1.two_le
    have div : r∣(p+1)/2 := (dvd_mul_right r r).trans double
    have hr := info hp (Nat.mem_primeFactors.mpr ⟨prime,div,by omega⟩)
    exact sq r prime (hP r hr.1).2 (ns hr.1) p mem (double.trans ⟨2,by omega⟩)
  have equal {p : ℕ} (hp : p∈A) (nx : p∉X) : C p=F p := by
    apply Finset.inter_eq_left.mpr
    intro r hr
    by_contra non
    exact nx (Finset.mem_filter.mpr ⟨hp,r,hr,non⟩)
  have child {p : ℕ} (hp : p∈A) (nx : p∉X) : (C p).Nonempty := by
    rw [equal hp nx]
    obtain ⟨mem,mod⟩ := inA hp
    have lower := (hP p mem).1.two_le
    obtain ⟨r,pr,div⟩ := Nat.exists_prime_and_dvd (by omega : (p+1)/2≠1)
    exact ⟨r,Nat.mem_primeFactors.mpr ⟨pr,div,by omega⟩⟩
  have single {p : ℕ} (hp : p∈A) (nx : p∉X) (r : ℕ) (eq : C p={r}) : p+1=2*r := by
    rw [equal hp nx] at eq
    have prod := Nat.prod_primeFactors_of_squarefree (square hp)
    change ∏ q∈F p, q = (p+1)/2 at prod
    rw [eq,Finset.prod_singleton] at prod
    have := (inA hp).2
    omega
  have counted := forest_count L long (Finset.filter_subset _ _ : X⊆A) C
    (fun _ _ => Finset.inter_subset_right)
    (fun p hp q hq r hr hs => by
      obtain ⟨mem,d⟩ := info hp (Finset.mem_inter.mp hr).1
      exact uniq r (hP r mem).1 (hP r mem).2 (ns mem) p (inA hp).1 q (inA hq).1 d
        (info hq (Finset.mem_inter.mp hs).1).2)
    (fun _ hp nx => child hp nx) (fun _ hp nx => single hp nx)
    (fun p hp => (hP p (inA hp).1).1)
  have hS : S.card≤7 := by
    by_contra! lower
    apply budget_kernel3 hP h3 E (Finset.filter_subset _ _ : S⊆P)
    have prod : 3^S.card ∣ ∏p∈S,(p+1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
    exact ((pow_dvd_pow 3 (show 7+1≤S.card by omega)).trans prod).trans (dvd_mul_left _ _)
  have f547 : 547∈P := core 547 (by norm_num) (by decide) (by decide) (by decide)
  have f137 : 137∈P := src 137 (by norm_num) (by decide) (by decide) 547 f547 (by decide)
  have f23 : 23∈P := src 23 (by norm_num) (by decide) (by decide) 137 f137 (by decide)
  have s137 : 137∈S := Finset.mem_filter.mpr ⟨f137,by decide⟩
  have s23 : 23∈S := Finset.mem_filter.mpr ⟨f23,by decide⟩
  let V := (S.erase 23).erase 137
  have vcount : V.card+2=S.card := by
    have a := Finset.card_erase_add_one s23
    have b := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨(by decide : 137≠23),s137⟩)
    change ((S.erase 23).erase 137).card+2=S.card
    omega
  let route := fun p z : ℕ => z=p ∨ (z%24=19 ∧ z∣p+1)
  have lift {p z r : ℕ} (ha : p∈A) (hz : z∈P) (rs : r∈S)
      (path : route p z) (div : r∣z+1) : r∈V := by
    have mod := (inA ha).2
    have n23 : r≠23 := by
      rintro rfl
      have eq := uniq 23 (by norm_num) (by decide) (by decide) z hz 137 f137 div (by decide)
      rcases path with h|⟨h,_⟩ <;> omega
    have n137 : r≠137 := by
      rintro rfl
      have eq := uniq 137 (by norm_num) (by decide) (by decide) z hz 547 f547 div (by decide)
      rcases path with h|⟨_,edge⟩
      · omega
      · exact core_block 547 (by norm_num) (by decide) (by decide) (by decide) p (inA ha).1 (eq ▸ edge)
    exact Finset.mem_erase.mpr ⟨n137,Finset.mem_erase.mpr ⟨n23,rs⟩⟩
  have route_exists : ∀ p∈X \ U, ∃ z∈P, ∃ r∈V, route p z ∧ r∣z+1 := by
    intro p hp
    obtain ⟨hx,nu⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ha,outside⟩ := Finset.mem_filter.mp hx
    have witness : ∃ q∈F p, q%12≠1 ∧ q%24≠7 := by
      by_contra! no
      have profile : ∀ q∈F p, q%12=1 ∨ q%24=7 := by
        intro q hq
        exact or_iff_not_imp_left.mpr (no q hq)
      obtain ⟨q,hq,non⟩ := outside
      have not1 : q%12≠1 := fun h => non (Finset.mem_filter.mpr ⟨(info ha hq).1,h⟩)
      exact nu (Finset.mem_filter.mpr ⟨ha,⟨q,hq,no q hq not1⟩,profile⟩)
    obtain ⟨q,hq,not1,not7⟩ := witness
    obtain ⟨mem,div⟩ := info ha hq
    by_cases mod3 : q%3=2
    · have path : route p p := Or.inl rfl
      exact ⟨p,(inA ha).1,q,lift ha (inA ha).1 (Finset.mem_filter.mpr ⟨mem,mod3⟩) path div,path,div⟩
    have odd := Nat.odd_iff.mp ((hP q mem).1.odd_of_ne_two (hP q mem).2)
    have n3 : ¬3∣q := fun d => ns mem (Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q mem).1).mp d).symm)
    have mod19 : q%24=19 := by omega
    obtain ⟨r,pr,d,res⟩ := exists_prime_mod3 ((q+1)/4) (by omega)
    have edge := d.trans (show (q+1)/4∣q+1 from ⟨4,by omega⟩)
    have r2 : r≠2 := by rintro rfl; omega
    have rmem := src r pr r2 (by simp only [Finset.mem_singleton]; omega) q mem edge
    have path : route p q := Or.inr ⟨mod19,div⟩
    exact ⟨q,mem,r,lift ha mem (Finset.mem_filter.mpr ⟨rmem,res⟩) path edge,path,edge⟩
  let Y := X \ U
  let J := A.filter (fun p => ∃ r∈F p, r%3=2)
  let W := fun p => V.filter (fun r => ∃ z∈P, route p z ∧ r∣z+1)
  have ha {t : ℕ} (ht : t∈Y) : t∈A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1
  have jy : J⊆Y := by
    intro p hp
    obtain ⟨hpa,r,hr,res⟩ := Finset.mem_filter.mp hp
    have non : r∉A := fun h => by have := (inA h).2; omega
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hpa,r,hr,non⟩,?_⟩
    intro hu
    rcases (Finset.mem_filter.mp hu).2.2 r hr with h|h <;> omega
  have dis : (Y : Set ℕ).PairwiseDisjoint W := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro r hr hs
    obtain ⟨rv,z,hz,path,edge⟩ := Finset.mem_filter.mp hr
    obtain ⟨_,w,hw,path',edge'⟩ := Finset.mem_filter.mp hs
    have rm : r∈P := (Finset.mem_filter.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase rv))).1
    have same := uniq r (hP r rm).1 (hP r rm).2 (ns rm) z hz w hw edge edge'
    have pm := (inA (ha hp)).2
    have qm := (inA (ha hq)).2
    apply ne
    rcases path with a|⟨a,da⟩ <;> rcases path' with b|⟨b,db⟩
    · omega
    · omega
    · omega
    · exact uniq z (hP z hz).1 (hP z hz).2 (ns hz) _ (inA (ha hp)).1 _ (inA (ha hq)).1 da (same ▸ db)
  have total := Finset.card_le_card (show Y.biUnion W⊆V by
    intro r hr
    obtain ⟨_,_,mem⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp mem).1)
  rw [Finset.card_biUnion dis] at total
  have two {p : ℕ} (hp : p∈J) : 2≤(W p).card := by
    obtain ⟨hpa,r,hr,res⟩ := Finset.mem_filter.mp hp
    have mod := (inA hpa).2
    obtain ⟨s,hs,res',ne⟩ := second_prime (square hpa) (by omega) hr res
    have good {t : ℕ} (ht : t∈F p) (rt : t%3=2) : t∈W p := by
      obtain ⟨mem,div⟩ := info hpa ht
      have path : route p p := Or.inl rfl
      exact Finset.mem_filter.mpr ⟨lift hpa (inA hpa).1 (Finset.mem_filter.mpr ⟨mem,rt⟩) path div,
        p,(inA hpa).1,path,div⟩
    have sub : ({s,r}:Finset ℕ)⊆W p := Finset.insert_subset (good hs res') (Finset.singleton_subset_iff.mpr (good hr res))
    simpa only [Finset.card_pair ne] using Finset.card_le_card sub
  have weight : ∑ p∈Y, (1+(if p∈J then 1 else 0) : ℕ) ≤ ∑ p∈Y, (W p).card := by
    apply Finset.sum_le_sum
    intro p hp
    by_cases hj : p∈J
    · simpa only [if_pos hj] using two hj
    obtain ⟨z,hz,r,hr,path,edge⟩ := route_exists p hp
    have mem : r∈W p := Finset.mem_filter.mpr ⟨hr,z,hz,path,edge⟩
    have one := Finset.card_pos.mpr ⟨r,mem⟩
    simp only [if_neg hj,Nat.add_zero]
    omega
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_boole] at weight
  have restrict : Y.filter (fun p => p∈J)=J := by
    ext p
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨jy h,h⟩⟩
  rw [restrict] at weight
  have pack := weight.trans total
  change (X \ U).card+J.card ≤ V.card at pack
  have hx := Finset.card_le_card (show X⊆(X \ U)∪U by
    intro p hp
    by_cases h : p∈U
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,h⟩))
  have hu := Finset.card_union_le (X \ U) U
  have jle := Finset.card_le_card jy
  change J.card≤(X \ U).card at jle
  refine ⟨by change J.card≤2; omega,?_⟩
  have bound : X.card+J.card≤U.card+5 := by omega
  change A.card+(L*2)*J.card≤L*(2*(U.card+5))+(A.filter _).card
  calc
    _ ≤ (L*(2*X.card)+(A.filter _).card)+(L*2)*J.card := Nat.add_le_add_right counted _
    _ = L*(2*(X.card+J.card))+(A.filter _).card := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left L (Nat.mul_le_mul_left 2 bound)) _

set_option maxRecDepth 6000 in
/-- An odd support saturating all five available places in the routing argument.
The binary balance fails at every exponent. -/
lemma sharp_odd_support :
    let P : Finset ℕ := {5,11,19,23,37,47,127,137,443,547,761,16741,41641}
    let A := P.filter (fun p => p%12=1)
    let D := A.filter (fun p => ∃ r∈P, r%3=2 ∧ r∣p+1)
    let T := (1+3^7)*∏p∈P,(p+1)
    let N := 3^7*∏p∈P,p
    (∀ p∈P, p.Prime) ∧ A={37,16741,41641} ∧ D={16741,41641} ∧
    (P.filter (fun r => r%3=2 ∧ r≠23 ∧ r≠137))={5,11,47,443,761} ∧
    (∀ p∈A, ∀ r∈P, r%24=7 → ¬r∣p+1) ∧
    16741+1=2*11*761 ∧ 41641+1=2*47*443 ∧ 37+1=2*19 ∧ 19+1=4*5 ∧
    T*(16741*41641)=2^30*N ∧
    ∀ m : ℕ, (2^m+1)*T≠2^(m+1)*N := by
  dsimp only
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,?_⟩
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  intro m
  rw [pow_succ 2 m]
  change (2^m+1)*314914283194295191219438123745280 ≠ 2^m*2*204453728909390167006995823374945
  generalize 2^m=t
  by_cases h : t≤3 <;> omega

/-- Boundary vertices with a simple successor congruent to seven modulo twenty-four. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    padicValNat 2 n % 2 ^ 21 = 2 ^ 20 →
    547 ∣ n → 137 ∣ n → 23 ∣ n →
    (n.primeFactors.filter (fun p => p%12=1 ∧
      (∃ q∈((p+1)/2).primeFactors, q%24=7) ∧
      ∀ q∈((p+1)/2).primeFactors, q%12=1 ∨ q%24=7)).card ≤ B

/-- Large bases of long prime chains, in the residue class forced by the finite sieve. -/
def H2 : Prop :=
  ∃ L B : ℕ, 36≤L ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    padicValNat 2 n % 2 ^ 21 = 2 ^ 20 →
    547 ∣ n → 137 ∣ n → 23 ∣ n →
    (n.primeFactors.filter (fun b => b%12=1 ∧ 37<b ∧ (b-1)%14576705=0 ∧
      ∀ j∈Finset.range (L+1), 2^j*(b-1)+1∈n.primeFactors)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2.H1 := by
  rintro ⟨B,hB⟩ ⟨L,K,long,hK⟩
  refine ⟨L*(2*(B+5))+K,?_⟩
  intro n hn hS he h20 d547 d137 d23
  have hn0 := hn.2.ne'
  have d3 : 3∣n := (dvd_pow_self 3 (by decide : 2≠0)).trans ((hS 3).mpr rfl).2.2
  have mem3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,hn0⟩
  have simple : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬2≤n.factorization r := fun ge =>
      h3 ((hS r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn0).mpr ge⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge upper)) pos
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  let A := P.filter (fun p => p%12=1)
  have subP {p : ℕ} (hp : p∈P) : p∈n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have subA {p : ℕ} (hp : p∈A) : p∈n.primeFactors ∧ p%12=1 :=
    ⟨subP (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  have eqA : n.primeFactors.filter (fun p => p%12=1)=A := by
    ext p
    simp only [Finset.mem_filter,A,P,Finset.mem_erase,Finset.mem_singleton]
    constructor
    · rintro ⟨mem,res⟩
      exact ⟨⟨⟨by rintro rfl; norm_num at res,mem⟩,by rintro rfl; norm_num at res⟩,res⟩
    · rintro ⟨⟨⟨_,mem⟩,_⟩,res⟩
      exact ⟨mem,res⟩
  obtain ⟨pr,eq⟩ := kernel_balance_one hn mem3 (by decide) simple
  rw [he] at eq
  have counted := odd_forest L long pr (by simp [P] : 3∉P) eq
  have boundary : (A.filter (fun p => (∃ q∈((p+1)/2).primeFactors, q%24=7) ∧
      ∀ q∈((p+1)/2).primeFactors, q%12=1 ∨ q%24=7)).card ≤ B := by
    apply (Finset.card_le_card _).trans (hB n hn hS he h20 d547 d137 d23)
    intro p hp
    obtain ⟨ha,profile⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(subA ha).1,(subA ha).2,profile⟩
  have chains : (A.filter (fun b => 37<b ∧ (b-1)%14576705=0 ∧
      ∀ j∈Finset.range (L+1), 2^j*(b-1)+1∈A)).card ≤ K := by
    apply (Finset.card_le_card _).trans (hK n hn hS he h20 d547 d137 d23)
    intro b hb
    obtain ⟨ha,large,mod,run⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨(subA ha).1,(subA ha).2,large,mod,fun j hj => (subA (run j hj)).1⟩
  rw [eqA]
  exact (Nat.le_add_right _ _).trans (counted.2.trans (Nat.add_le_add (Nat.mul_le_mul_left L
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right boundary 5))) chains))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1
