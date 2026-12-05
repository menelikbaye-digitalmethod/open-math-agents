import OMAStatements.S_mo_314068

/-! The translate-intersection counts distinguish any two finite abelian groups,
and they recognize every finite cyclic group among arbitrary finite groups.
The proof recovers the element-order distribution from the one-loss column
and the entry at (3,2), then uses the finite abelian structure theorem.
For arbitrary finite groups, the two-vertex and three-vertex entries force numerical
constraints on involutions, commuting pairs and elements of orders three and four.
The one-loss entry before the least prime divisor recovers its element-order count.
The orbit-segment lemmas incorporate the earlier proof of hypothesis H3.
Credit: @Oceanswave. -/

/-!
The table also recognizes generalized dihedral groups with odd-order rotation
subgroup among all finite groups. For a group of order 2n, with n odd, the
pair count detects whether precisely n elements are involutions. Burnside
transfer then supplies a normal index-two rotation subgroup. Every element
outside it is a reflection, acting on the rotations by inversion. In an
even-sized subset a reflection cannot move exactly one point out. This lets
the even rows of the one-loss column recover the rotation subgroup's element
orders inductively, and hence the subgroup and the whole group up to isomorphism.
-/

/-!
For groups of odd prime exponent p, one entry at (p²−1,1) and the group
order determine the number of order-p² subgroups. Count the nonidentity
translations that fix each p²-element subset. A stabilizer has order
1, p or p², and the subsets with stabilizer order p² are precisely cosets
of order-p² subgroups. Each independent pair in an elementary abelian
group spans exactly one such subgroup. Equality of the subgroup counts
forces all independent pairs in the comparison group to lie in a subgroup
of order p² and hence to commute. More generally, among groups of the same odd prime
exponent, this one entry determines the total number of noncommuting pairs.
Together with the least-prime element
count and abelian recognition, this recognizes all finite elementary
abelian groups among arbitrary finite groups.
-/

namespace GroupRecognitionProof
open OMA.S_mo_314068
variable {G : Type} [Group G] [DecidableEq G]
private def shift (g : G) (A : Finset G) := A.image (g * ·)
private def orbitSegment (g x : G) (r : ℕ) := (Finset.range r).image (fun j => g^j*x)

theorem shift_size (g : G) (A : Finset G) : (shift g A).card=A.card :=
  Finset.card_image_of_injective A (fun _ _ h => mul_left_cancel h)

theorem prefix_size (g x : G) {r : ℕ} (hr : r ≤ orderOf g) :
    (orbitSegment g x r).card=r := by
  unfold orbitSegment
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj eq
  exact pow_injOn_Iio_orderOf (Finset.mem_range.mp hi |>.trans_le hr)
    (Finset.mem_range.mp hj |>.trans_le hr) (mul_right_cancel eq)

theorem start_mem (g x : G) {r : ℕ} (hr : 0<r) : x ∈ orbitSegment g x r :=
  Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hr,by simp⟩

theorem whole_stable [Finite G] (g x : G) :
    shift g (orbitSegment g x (orderOf g)) = orbitSegment g x (orderOf g) := by
  apply Finset.eq_of_subset_of_card_le _ (shift_size _ _).ge
  rintro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
  have hk' := Finset.mem_range.mp hk
  by_cases last : k+1=orderOf g
  · rw [← mul_assoc, ← pow_succ',last,pow_orderOf_eq_one,one_mul]
    exact start_mem _ _ (orderOf_pos g)
  · exact Finset.mem_image.mpr ⟨k+1,Finset.mem_range.mpr (by omega),by rw [pow_succ',mul_assoc]⟩

theorem prefix_subset {g x : G} {U : Finset G} (stable : shift g U=U)
    (hx : x∈U) (r : ℕ) : orbitSegment g x r ⊆ U := by
  have allk (k : ℕ) : g^k*x∈U := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ',mul_assoc,← stable]
      exact Finset.mem_image_of_mem _ ih
  intro y hy
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
  exact allk k

theorem stable_card [Finite G] (g : G) (U : Finset G) (stable : shift g U=U) :
    orderOf g ∣ U.card := by
  classical
  by_cases empty : U=∅
  · simp [empty]
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let C := orbitSegment g x (orderOf g)
  have sub : C ⊆ U := prefix_subset stable hx _
  have size : C.card=orderOf g := prefix_size g x le_rfl
  have stable' : shift g (U \ C)=U \ C := by
    rw [shift,Finset.image_sdiff _ _ (fun _ _ h => mul_left_cancel h)]
    exact congrArg₂ (· \ ·) stable (whole_stable g x)
  have smaller : (U \ C).card < U.card := by
    rw [Finset.card_sdiff_of_subset sub,size]
    have bound := Finset.card_le_card sub
    have hp : 0<orderOf g := orderOf_pos g
    omega
  have ih := stable_card g (U \ C) stable'
  have part := Finset.card_sdiff_add_card_eq_card sub
  rw [← part,size]
  exact dvd_add ih dvd_rfl
termination_by U.card

theorem loss_iff (g : G) (A : Finset G) :
    (shift g A ∩ A).card+1=A.card ↔ (A \ shift g A).card=1 := by
  have h := Finset.card_inter_add_card_sdiff A (shift g A)
  rw [Finset.inter_comm] at h
  omega

theorem prefix_loss (g x : G) {r : ℕ} (hr : 0<r) (bound : r<orderOf g) :
    orbitSegment g x r \ shift g (orbitSegment g x r) = {x} := by
  ext y
  rw [Finset.mem_sdiff,Finset.mem_singleton]
  constructor
  · rintro ⟨hy,hn⟩
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    cases k with
    | zero => simp
    | succ k =>
      exfalso
      apply hn
      refine Finset.mem_image.mpr ⟨g^k*x, Finset.mem_image.mpr ⟨k,?_,rfl⟩,?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp hk))
      · rw [pow_succ',mul_assoc]
  · rintro rfl
    refine ⟨start_mem _ _ hr,?_⟩
    rintro h
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    have hk' := Finset.mem_range.mp hk
    have same : g^(k+1)*y = g^0*y := by simpa only [pow_succ',mul_assoc,pow_zero,one_mul] using eq
    have absurd : k+1=0 := pow_injOn_Iio_orderOf (show k+1 < orderOf g by omega)
      (show 0 < orderOf g by omega) (mul_right_cancel same)
    omega

private theorem partial_orbit [Finite G] (g : G) (A : Finset G)
    (loss : (A \ shift g A).card=1) :
    ∃ C : Finset G, shift g C=C ∧ shift g (A\C)=A\C ∧
      (A∩C).card<C.card ∧ 0<(A∩C).card ∧ C.card=orderOf g := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp loss
  have only : x ∈ A \ shift g A := hx ▸ Finset.mem_singleton_self _
  obtain ⟨xA,absent⟩ := Finset.mem_sdiff.mp only
  let C := orbitSegment g x (orderOf g)
  have xC : x∈C := start_mem _ _ (orderOf_pos g)
  have full : shift g C=C := whole_stable g x
  have inj : Function.Injective (g * ·) := fun _ _ eq => mul_left_cancel eq
  have stable : shift g (A \ C) = A \ C := by
    symm
    apply Finset.eq_of_subset_of_card_le _ (shift_size _ _).le
    rw [shift,Finset.image_sdiff _ _ inj]
    change A \ C ⊆ shift g A \ shift g C
    rw [full]
    intro y hy
    obtain ⟨yA,out⟩ := Finset.mem_sdiff.mp hy
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,out⟩
    by_contra missing
    have hy' : y ∈ A \ shift g A := Finset.mem_sdiff.mpr ⟨yA,missing⟩
    rw [hx,Finset.mem_singleton] at hy'
    exact out (hy' ▸ xC)
  have strict : (A ∩ C).card < C.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,?_⟩
    intro eq
    have sub : C ⊆ A := eq ▸ Finset.inter_subset_left
    have shifted : shift g C ⊆ shift g A := Finset.image_subset_image sub
    exact absent (shifted (full.symm ▸ xC))
  have pos : 0 < (A ∩ C).card := Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨xA,xC⟩⟩
  have cardC : C.card = orderOf g := prefix_size _ _ le_rfl
  exact ⟨C,full,stable,strict,pos,cardC⟩

/-- A translated subset that loses exactly one point is partial in exactly one
orbit of left multiplication. Its size cannot be a multiple of the orbit length. -/
theorem order_not_dvd_of_one_loss [Finite G] (g : G) (A : Finset G)
    (loss : (A \ shift g A).card=1) : ¬ orderOf g ∣ A.card := by
  obtain ⟨C,_,stable,strict,pos,cardC⟩ := partial_orbit g A loss
  have dvd := stable_card g _ stable
  intro hm
  have total := Finset.card_sdiff_add_card_inter A C
  have part : orderOf g ∣ (A ∩ C).card := (Nat.dvd_add_right dvd).mp (total.symm ▸ hm)
  exact (cardC ▸ strict).not_ge (Nat.le_of_dvd pos part)



/-- If a translate loses just one point and has order larger than the subset,
the subset is one consecutive segment of its orbit. Its starting point is
the unique member missing from the translate. -/
theorem segment_of_loss [Finite G] {g : G} {A : Finset G}
    (short : A.card < orderOf g) (loss : (A \ shift g A).card=1) :
    ∃ x : G, A=orbitSegment g x A.card ∧ A \ shift g A={x} := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp loss
  have mx : x∈A := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self _)).1
  have gap : ∃ j ≤ A.card, g^j*x ∉ A := by
    by_contra! full
    have sub : orbitSegment g x (A.card+1) ⊆ A := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      exact full j (by have := Finset.mem_range.mp hj;omega)
    have b := Finset.card_le_card sub
    rw [prefix_size g x (by omega)] at b
    omega
  obtain ⟨j,hj,miss⟩ := gap
  have some : ∃ n : ℕ, g^n*x ∉ A := ⟨j,miss⟩
  let r := Nat.find some
  have mr : g^r*x ∉ A := Nat.find_spec some
  have rsmall : r≤A.card := (Nat.find_min' some miss).trans hj
  have pre : orbitSegment g x r ⊆ A := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact not_not.mp (Nat.find_min some (Finset.mem_range.mp hi))
  have rp : 0<r := by
    by_contra! z
    have r0 : r=0 := by omega
    simpa [r0,mx] using mr
  let B := orbitSegment g x r
  have stable : shift g (A \ B)=A \ B := by
    symm
    apply Finset.eq_of_subset_of_card_le _ (shift_size _ _).le
    intro y hy
    obtain ⟨my,out⟩ := Finset.mem_sdiff.mp hy
    have shifted : y ∈ shift g A := by
      by_contra absent
      have inDiff := Finset.mem_sdiff.mpr ⟨my,absent⟩
      rw [hx,Finset.mem_singleton] at inDiff
      exact out (inDiff ▸ start_mem g x rp)
    obtain ⟨z,mz,zeq⟩ := Finset.mem_image.mp shifted
    refine Finset.mem_image.mpr ⟨z,Finset.mem_sdiff.mpr ⟨mz,?_⟩,zeq⟩
    intro zB
    obtain ⟨k,hk,ek⟩ := Finset.mem_image.mp zB
    have kl := Finset.mem_range.mp hk
    have eq : g^(k+1)*x=y := by rw [pow_succ',mul_assoc,ek,zeq]
    by_cases endpt : k+1=r
    · rw [endpt] at eq
      exact mr (eq ▸ my)
    · exact out (Finset.mem_image.mpr ⟨k+1,Finset.mem_range.mpr (by omega),eq⟩)
  have div := stable_card g (A \ B) stable
  have size := Finset.card_le_card (Finset.sdiff_subset (s := A) (t := B))
  have zero : (A \ B).card=0 := by
    by_contra! nz
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div
    omega
  have equal : A=B := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp zero)) pre
  have len : A.card=r := by rw [equal];exact prefix_size g x (by omega)
  exact ⟨x,by rw [len];exact equal,hx⟩



theorem inv_loss (g : G) (A : Finset G) :
    (A \ shift g⁻¹ A).card=(A \ shift g A).card := by
  have eq : shift g (shift g⁻¹ A)=A := by
    unfold shift
    rw [Finset.image_image]
    simpa only [Function.comp_def,mul_inv_cancel_left,Finset.image_id']
  have img : shift g (A \ shift g⁻¹ A)=shift g A \ A := by
    rw [shift,Finset.image_sdiff _ _ (fun _ _ h => mul_left_cancel h)]
    change _=shift g A \ A
    rw [show (shift g⁻¹ A).image (g*·)=A from eq]
    rfl
  have H := shift_size g (A \ shift g⁻¹ A)
  rw [img] at H
  have h1 := Finset.card_sdiff_add_card_inter (shift g A) A
  have h2 := Finset.card_sdiff_add_card_inter A (shift g A)
  rw [Finset.inter_comm] at h1
  rw [shift_size] at h1
  omega

private theorem short_power {g x : G} {m j : ℕ} (hm : 2 ≤ m) (sep : m+2 ≤ orderOf g)
    (hj : j < m) (loss : (orbitSegment g x m \ shift (g^j) (orbitSegment g x m)).card=1) : j=1 := by
  classical
  let A := orbitSegment g x m
  by_cases zero : j=0
  · simpa [zero,shift] using loss
  by_contra ne
  have large : 2 ≤ j := by omega
  have missing (l : ℕ) (lp : 0 < l) (lu : l ≤ 2) : g^(j-l)*x ∈ A \ shift (g^j) A := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j-l,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
    intro mem
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp mem
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    have kl := Finset.mem_range.mp hk
    have p : g^(j+k)=g^(j-l) := mul_right_cancel (by simpa [pow_add,mul_assoc] using eq : g^(j+k)*x=g^(j-l)*x)
    have vanish : g^(l+k)=1 := by
      apply mul_left_cancel (a := g^(j-l))
      rw [← pow_add,mul_one,show j-l+(l+k)=j+k by omega,p]
    have div := orderOf_dvd_of_pow_eq_one vanish
    have := Nat.le_of_dvd (show 0 < l+k by omega) div
    omega
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp loss
  have h1 := missing 1 (by decide) (by decide)
  have h2 := missing 2 (by decide) (by decide)
  change A \ shift (g^j) A={a} at ha
  rw [ha,Finset.mem_singleton] at h1 h2
  have same := pow_injOn_Iio_orderOf (show j-1<orderOf g by omega) (show j-2<orderOf g by omega) (mul_right_cancel (h1.trans h2.symm))
  omega

/-- A segment of at least two elements occupying all but at least two elements of an orbit has
exactly two one-loss translations, the forward step and its inverse. -/
theorem witness_unique {g h x : G} {m : ℕ} (hm : 2 ≤ m) (sep : m+2 ≤ orderOf g)
    (loss : (orbitSegment g x m \ shift h (orbitSegment g x m)).card=1) : h=g ∨ h=g⁻¹ := by
  let A := orbitSegment g x m
  have sz : A.card=m := prefix_size g x (by omega)
  have L : (shift h A ∩ A).card+1=A.card := (loss_iff _ _).mpr loss
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<(shift h A ∩ A).card by omega)
  obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
  obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨b,mb,ey⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
  have al := Finset.mem_range.mp ma
  have bl := Finset.mem_range.mp mb
  have rel : h*g^a=g^b := mul_right_cancel (by rw [mul_assoc,eq,ey] : h*g^a*x=g^b*x)
  rcases le_total a b with ab|ba
  · have e : h=g^(b-a) := by
      apply mul_right_cancel (b := g^a)
      rw [rel,← pow_add,Nat.sub_add_cancel ab]
    have j := short_power (x := x) hm sep (show b-a < m by omega) (e ▸ loss)
    left
    simpa [j] using e
  · have e : h⁻¹=g^(a-b) := by
      have rel' : h⁻¹*g^b=g^a := by rw [← rel,inv_mul_cancel_left]
      apply mul_right_cancel (b := g^b)
      rw [rel',← pow_add,Nat.sub_add_cancel ba]
    have il : (A \ shift h⁻¹ A).card=1 := (inv_loss h A).trans loss
    have j := short_power (x := x) hm sep (show a-b < m by omega) (e ▸ il)
    right
    have same : h⁻¹=g := by simpa [j] using e
    simpa using congrArg Inv.inv same


private noncomputable def rootCount (X : Type) [Group X] (n : ℕ) :=
  Nat.card {x : X // x^n=1}

theorem root_filter (X : Type) [Group X] [Fintype X] [DecidableEq X] (n : ℕ) :
    rootCount X n=(Finset.univ.filter (fun x : X => x^n=1)).card := by
  classical
  rw [rootCount,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem roots_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) (n : ℕ) :
    rootCount X n = rootCount Y n := by
  apply Nat.card_congr
  exact e.toEquiv.subtypeEquiv (fun x => by
    change x^n=1 ↔ (e x)^n=1
    rw [← map_pow,← map_one e]
    exact e.injective.eq_iff.symm)

private theorem roots_pi {ι : Type} [Fintype ι] (X : ι → Type) [∀ i, Group (X i)]
    [∀ i, Fintype (X i)] (n : ℕ) :
    rootCount (∀ i, X i) n=∏ i, rootCount (X i) n := by
  classical
  let e : {f : ∀ i, X i // f^n=1} ≃ (∀ i, {x : X i // x^n=1}) :=
    { toFun := fun f i => ⟨f.1 i,congrFun f.2 i⟩
      invFun := fun g => ⟨fun i => (g i).1,funext (fun i => (g i).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold rootCount
  rw [Nat.card_congr e,Nat.card_pi]

private theorem cyclic_roots (X : Type) [Group X] [Fintype X] [DecidableEq X] [IsCyclic X]
    {p a j : ℕ} (hp : p.Prime) (hc : Nat.card X=p^a) :
    rootCount X (p^j)=p^(min a j) := by
  classical
  obtain ⟨g,eg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic X)
  rw [hc] at eg
  let b := min a j
  let h := g^(p^(a-b))
  have ba : b ≤ a := min_le_left .. 
  have bj : b ≤ j := min_le_right ..
  have split : p^(a-b)*p^b=p^a := by rw [← pow_add,Nat.sub_add_cancel ba]
  have oh : orderOf h=p^b := by
    dsimp [h]
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (eg ▸ pow_dvd_pow p (Nat.sub_le ..)),eg,← split]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
  have sub : ∀ k : Fin (p^b), (h^k.val)^(p^j)=1 := by
    intro k
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    rw [(orderOf_dvd_iff_pow_eq_one).mp (show orderOf h ∣ p^j by rw [oh];exact pow_dvd_pow p bj),one_pow]
  have inj : Function.Injective (fun k : Fin (p^b) => (⟨h^k.val,sub k⟩ : {x : X // x^(p^j)=1})) := by
    intro k l E
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (show k.val<orderOf h by rw [oh];exact k.isLt) (show l.val<orderOf h by rw [oh];exact l.isLt)
    exact congrArg Subtype.val E
  have lower : p^b ≤ rootCount X (p^j) := by
    simpa [rootCount,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective _ inj
  apply le_antisymm _ lower
  change rootCount X (p^j) ≤ p^(min a j)
  rcases le_total a j with aj|ja
  · rw [min_eq_left aj,root_filter,← hc,Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  · rw [min_eq_right ja,root_filter]
    exact IsCyclic.card_pow_eq_one_le (pow_pos hp.pos _)


private abbrev cyclic (p n : ℕ) := Multiplicative (ZMod (p^n))

private theorem min_step {ι : Type} [Fintype ι] (a : ι → ℕ) (j : ℕ) :
    (∑ i, min (a i) (j+1)) = (∑ i, min (a i) j)+(Finset.univ.filter (fun i => j < a i)).card := by
  classical
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

private theorem count_step {ι : Type} [Fintype ι] (a : ι → ℕ) (j : ℕ) :
    (Finset.univ.filter (fun i => j < a i)).card=(Finset.univ.filter (fun i => a i=j+1)).card+
      (Finset.univ.filter (fun i => j+1 < a i)).card := by
  classical
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

private theorem match_exponents {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → ℕ) (b : κ → ℕ) (apos : ∀ i, 0<a i) (bpos : ∀ i, 0<b i)
    (he : ∀ j, (∑ i, min (a i) j)=∑ i, min (b i) j) :
    ∃ e : ι ≃ κ, ∀ i, a i=b (e i) := by
  classical
  have tails (j : ℕ) : (Finset.univ.filter (fun i => j<a i)).card=(Finset.univ.filter (fun i => j<b i)).card := by
    have h := he (j+1)
    rw [min_step,min_step,he j] at h
    omega
  have fibers (k : ℕ) : Fintype.card {i // a i=k}=Fintype.card {i // b i=k} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    cases k with
    | zero =>
      have A : ∀ i, a i ≠ 0 := fun i => (apos i).ne'
      have B : ∀ i, b i ≠ 0 := fun i => (bpos i).ne'
      simp [A,B]
    | succ j =>
      have eq := tails j
      rw [count_step a j,count_step b j,tails (j+1)] at eq
      omega
  let localEquiv (k : ℕ) := Fintype.equivOfCardEq (fibers k)
  let e := (Equiv.sigmaFiberEquiv a).symm.trans ((Equiv.sigmaCongrRight localEquiv).trans (Equiv.sigmaFiberEquiv b))
  refine ⟨e,fun i => ?_⟩
  exact ((localEquiv (a i) ⟨i,rfl⟩).2).symm


private noncomputable def longCount (X : Type) [Group X] [Fintype X] [DecidableEq X] (m : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset X)).filter (fun A => A.card=m ∧
    ∃ g : X, m+2 ≤ orderOf g ∧ (A \ shift g A).card=1)).card

theorem long_count [Fintype G] {m : ℕ} (hm : 2 ≤ m) :
    2*longCount G m=Fintype.card G*(Finset.univ.filter (fun g : G => m+2 ≤ orderOf g)).card := by
  classical
  let D := Finset.univ.filter (fun g : G => m+2 ≤ orderOf g)
  let B := (Finset.univ : Finset (Finset G)).filter (fun A => A.card=m ∧ ∃ g : G, m+2 ≤ orderOf g ∧ (A \ shift g A).card=1)
  let W (A : Finset G) := Finset.univ.filter (fun g : G => (A \ shift g A).card=1)
  have wc {A : Finset G} (hA : A∈B) : (W A).card=2 := by
    obtain ⟨sz,g,lg,l⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨x,seg,_⟩ := segment_of_loss (by omega : A.card < orderOf g) l
    rw [sz] at seg
    have neq : g ≠ g⁻¹ := by
      intro h
      have pow : g^2=1 := by rw [sq];nth_rw 2 [h];exact mul_inv_cancel g
      have lim := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one pow)
      omega
    have eq : W A={g,g⁻¹} := by
      ext h
      simp only [W,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro l'
        rw [seg] at l'
        exact witness_unique hm lg l'
      · rintro (rfl|rfl)
        · exact l
        · exact (inv_loss g A).trans l
    simp [eq,neq]
  have two : (B.sigma W).card=2*longCount G m := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _A ∈ B, 2 := Finset.sum_congr rfl (fun _ h => wc h)
      _ = _ := by simp [B,longCount,Nat.mul_comm]
  let f (p : G × G) : (A : Finset G) × G := ⟨orbitSegment p.2 p.1 m,p.2⟩
  have bij : ((Finset.univ : Finset G) ×ˢ D).card=(B.sigma W).card := by
    apply Finset.card_bij (fun p _ => f p)
    · rintro ⟨x,g⟩ hp
      have large := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      change m+2 ≤ orderOf g at large
      have gt : m < orderOf g := by omega
      have l := prefix_loss g x (show 0 < m by omega) gt
      have sz := prefix_size g x gt.le
      have one : (orbitSegment g x m \ shift g (orbitSegment g x m)).card=1 := by rw [l,Finset.card_singleton]
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,sz,g,large,one⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩⟩
    · rintro ⟨x,g⟩ hp ⟨y,h⟩ hq e
      have gh : g=h := congrArg (fun v : (A : Finset G) × G => v.2) e
      subst h
      have E : orbitSegment g x m=orbitSegment g y m := congrArg Sigma.fst e
      have large := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      change m+2 ≤ orderOf g at large
      have gt : m < orderOf g := by omega
      have L := prefix_loss g x (show 0 < m by omega) gt
      rw [E,prefix_loss g y (by omega) gt] at L
      exact Prod.ext (Finset.singleton_injective L.symm) rfl
    · rintro ⟨A,g⟩ he
      obtain ⟨hB,hW⟩ := Finset.mem_sigma.mp he
      have sz : A.card=m := ((Finset.mem_filter.mp hB).2).1
      have l : (A \ shift g A).card=1 := (Finset.mem_filter.mp hW).2
      obtain ⟨g₀,lg₀,l₀⟩ := ((Finset.mem_filter.mp hB).2).2
      change m+2 ≤ orderOf g₀ at lg₀
      change (A \ shift g₀ A).card=1 at l₀
      obtain ⟨x₀,E₀,_⟩ := segment_of_loss (by omega : A.card < orderOf g₀) l₀
      rw [sz] at E₀
      have sg := witness_unique hm lg₀ (E₀ ▸ l)
      have lg : m+2 ≤ orderOf g := by rcases sg with v|v <;> simpa [v] using lg₀
      obtain ⟨x,eq,_⟩ := segment_of_loss (by omega : A.card < orderOf g) l
      rw [sz] at eq
      refine ⟨(x,g), Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(show m+2 ≤ orderOf g by omega)⟩⟩,?_⟩
      change (⟨orbitSegment g x m,g⟩ : (T : Finset G) × G)=⟨A,g⟩
      rw [← eq]
  rw [← two,← bij,Finset.card_product,Finset.card_univ]



private noncomputable def shortCount (X : Type) [Group X] [Fintype X] [DecidableEq X] (m : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset X)).filter (fun A => A.card=m ∧
    ∃ g : X, orderOf g < m ∧ (A \ shift g A).card=1)).card

private noncomputable def rep {X : Type} [Group X] (K : Subgroup X) [K.Normal] (q : X ⧸ K) : X :=
  Classical.choose (QuotientGroup.mk'_surjective K q)
private theorem rep_spec {X : Type} [Group X] (K : Subgroup X) [K.Normal] (q : X ⧸ K) :
    QuotientGroup.mk' K (rep K q)=q := Classical.choose_spec (QuotientGroup.mk'_surjective K q)

private noncomputable def coords {X : Type} [Group X] (K : Subgroup X) [K.Normal] : X ≃ (X ⧸ K) × K where
  toFun x := ⟨QuotientGroup.mk' K x,⟨x/(rep K (QuotientGroup.mk' K x)), by
    apply (QuotientGroup.eq_one_iff (N := K) _).mp
    change QuotientGroup.mk' K (x/rep K (QuotientGroup.mk' K x))=1
    rw [map_div,rep_spec];simp⟩⟩
  invFun u := u.2.val*rep K u.1
  left_inv x := by simp
  right_inv := by
    rintro ⟨q,k⟩
    have e : QuotientGroup.mk' K (k.val*rep K q)=q := by rw [map_mul,rep_spec];simp
    apply Prod.ext
    · exact e
    · apply Subtype.ext
      change k.val*rep K q/rep K (QuotientGroup.mk' K (k.val*rep K q))=k.val
      rw [e,mul_div_cancel_right]

private theorem coords_mul {X : Type} [Group X] (K : Subgroup X) [K.Normal] (k : K) (x : X) :
    coords K (k.val*x)=((coords K x).1,k*(coords K x).2) := by
  have e : QuotientGroup.mk' K (k.val*x)=QuotientGroup.mk' K x := by rw [map_mul];simp
  apply Prod.ext
  · exact e
  · apply Subtype.ext
    change k.val*x/rep K (QuotientGroup.mk' K (k.val*x))=k.val*(x/rep K (QuotientGroup.mk' K x))
    rw [e]
    exact mul_div_assoc _ _ _

private theorem equivariant_relabel {X Y : Type} [Group X] [Group Y] [Fintype X] [Fintype Y]
    (K : Subgroup X) (L : Subgroup Y) [K.Normal] [L.Normal] (e : K ≃* L) (sz : Nat.card X=Nat.card Y) :
    ∃ f : X ≃ Y, ∀ k : K, ∀ x : X, f (k.val*x)=(e k).val*f x := by
  classical
  have es := Nat.card_congr e.toEquiv
  have a := K.card_eq_card_quotient_mul_card_subgroup
  have b := L.card_eq_card_quotient_mul_card_subgroup
  have qsz : Nat.card (X ⧸ K)=Nat.card (Y ⧸ L) := by
    rw [sz,b,es] at a
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos a).symm
  let q : (X ⧸ K) ≃ (Y ⧸ L) := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using qsz)
  let f := (coords K).trans ((q.prodCongr e.toEquiv).trans (coords L).symm)
  refine ⟨f,fun k x => ?_⟩
  apply (coords L).injective
  rw [coords_mul]
  change (coords L) ((coords L).symm _) = _
  rw [Equiv.apply_symm_apply]
  change (q ((coords K (k.val*x)).1),e ((coords K (k.val*x)).2)) = ((coords L (f x)).1,e k*(coords L (f x)).2)
  have fx : coords L (f x)=(q (coords K x).1,e (coords K x).2) := (coords L).apply_symm_apply _
  rw [fx,coords_mul]
  simp

private theorem sdiff_transport {X Y : Type} [Group X] [Group Y] [DecidableEq X] [DecidableEq Y]
    (f : X ≃ Y) {g : X} {h : Y} (mul : ∀ x, f (g*x)=h*f x) (A : Finset X) :
    ((A.map f.toEmbedding) \ shift h (A.map f.toEmbedding)).card=(A \ shift g A).card := by
  have shiftEq : shift h (A.map f.toEmbedding)=(shift g A).map f.toEmbedding := by
    simp only [shift,Finset.map_eq_image,Finset.image_image,Equiv.toEmbedding_apply,Function.comp_def,mul]
  rw [shiftEq,← Finset.map_sdiff,Finset.card_map]

/-- Transport every subset with a one-point loss using the subgroup containing its witnesses. -/
theorem short_transport_losses {X Y : Type} [Group X] [Group Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (K : Subgroup X) (L : Subgroup Y) [K.Normal] [L.Normal] (e : K ≃* L)
    {m : ℕ} (sx : ∀ g : X, orderOf g < m → ∀ A : Finset X, A.card=m → (A \ shift g A).card=1 → g∈K) (sy : ∀ g : Y, orderOf g < m → ∀ B : Finset Y, B.card=m → (B \ shift g B).card=1 → g∈L)
    (sz : Nat.card X=Nat.card Y) : shortCount X m=shortCount Y m := by
  classical
  obtain ⟨f,act⟩ := equivariant_relabel K L e sz
  have move {A : Finset X} (szA : A.card=m) :
      (∃ g : X, orderOf g < m ∧ (A \ shift g A).card=1) ↔
      ∃ h : Y, orderOf h < m ∧ (A.map f.toEmbedding \ shift h (A.map f.toEmbedding)).card=1 := by
    constructor
    · rintro ⟨g,hg,h⟩
      let k : K := ⟨g,sx g hg A szA h⟩
      refine ⟨(e k).val,?_,(sdiff_transport f (act k) A).trans h⟩
      simpa only [Subgroup.orderOf_coe,e.orderOf_eq] using (show orderOf k < m from by simpa [k] using hg)
    · rintro ⟨h,hh,hn⟩
      let l : L := ⟨h,sy h hh _ (by simpa using szA) hn⟩
      let k := e.symm l
      have leq : e k=l := e.apply_symm_apply l
      refine ⟨k.val,?_,?_⟩
      · simpa [k,l] using hh
      · have H := sdiff_transport f (act k) A
        rw [leq] at H
        exact H.symm.trans hn
  unfold shortCount
  apply Finset.card_bij (fun A _ => A.map f.toEmbedding)
  · intro A ha
    obtain ⟨eq,h⟩ := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using eq,(move eq).mp h⟩
  · intro A _ B _ h
    exact Finset.map_injective _ h
  · intro B h
    let A := B.map f.symm.toEmbedding
    have eq : A.map f.toEmbedding=B := by simp [A,Finset.map_map]
    obtain ⟨szB,hB⟩ := (Finset.mem_filter.mp h).2
    refine ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [A] using szB,(move (by simpa [A] using szB)).mpr (eq.symm ▸ hB)⟩,eq⟩

/-- Short witnesses depend only on the group they inhabit and the number of
its cosets in the ambient group. -/
theorem short_transport {X Y : Type} [Group X] [Group Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (K : Subgroup X) (L : Subgroup Y) [K.Normal] [L.Normal] (e : K ≃* L)
    {m : ℕ} (sx : ∀ g : X, orderOf g < m → g∈K) (sy : ∀ g : Y, orderOf g < m → g∈L)
    (sz : Nat.card X=Nat.card Y) : shortCount X m=shortCount Y m := by
  exact short_transport_losses K L e (fun g h _ _ _ => sx g h) (fun g h _ _ _ => sy g h) sz

private theorem split_primary (X : Type) [CommGroup X] [Fintype X] :
    ∃ (ι : Type) (_ : Fintype ι) (q a : ι → ℕ), (∀ i, (q i).Prime) ∧ (∀ i, 0<a i) ∧
      Nonempty (X ≃* (∀ i, cyclic (q i) (a i))) := by
  classical
  obtain ⟨ι,fi,q,hq,a,⟨addEq⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive X)
  let e : X ≃* (∀ i,cyclic (q i) (a i)) := MulEquiv.toAdditive.symm <| addEq.trans <|
    (DirectSum.addEquivProd _).trans (MulEquiv.piMultiplicative _).toAdditiveRight
  let J := {i : ι // 0<a i}
  let reduce : (∀ i,cyclic (q i) (a i)) ≃* (∀ i : J,cyclic (q i.val) (a i.val)) :=
    { toFun := fun f i => f i.val
      invFun := fun f i => if h : 0<a i then f ⟨i,h⟩ else 1
      left_inv := by
        intro f
        funext i
        dsimp
        split_ifs with h
        · rfl
        · have z : a i=0 := by omega
          have sub : Subsingleton (cyclic (q i) (a i)) := by
            change Subsingleton (Multiplicative (ZMod ((q i)^(a i))))
            rw [z,pow_zero]
            infer_instance
          exact sub.elim _ _
      right_inv := fun f => funext fun i => by dsimp;rw [dif_pos i.property]
      map_mul' := fun _ _ => rfl }
  exact ⟨J,inferInstance,fun i => q i.val,fun i => a i.val,fun i => hq i.val,fun i => i.property,⟨e.trans reduce⟩⟩

private theorem primary_root_sum {ι : Type} [Fintype ι] (q a : ι → ℕ)
    (hq : ∀ i, (q i).Prime) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    rootCount (∀ i, cyclic (q i) (a i)) (p^j)=p^(∑ i : {i // q i=p},min (a i.val) j) := by
  classical
  letI : ∀ i, NeZero ((q i)^(a i)) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  have sum : (∑ i : {i // q i=p},min (a i.val) j) = ∑ i ∈ Finset.univ.filter (fun i => q i=p),min (a i) j := by
    simpa only [Finset.subtype_univ] using (Finset.univ.sum_subtype_eq_sum_filter (fun i => min (a i) j) (p := fun i => q i=p))
  rw [roots_pi,sum,Finset.sum_filter,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  have card : Nat.card (cyclic (q i) (a i))=(q i)^(a i) := by simp [cyclic,Nat.card_eq_fintype_card]
  by_cases eq : q i=p
  · rw [if_pos eq]
    apply cyclic_roots _ hp
    simpa only [eq] using card
  · rw [if_neg eq,pow_zero,root_filter]
    have cop : ((q i)^(a i)).Coprime (p^j) := ((Nat.coprime_primes (hq i) hp).2 eq).pow _ _
    have one (x : cyclic (q i) (a i)) (hx : x^(p^j)=1) : x=1 := by
      apply orderOf_eq_one_iff.mp
      apply Nat.dvd_one.mp
      rw [← cop.gcd_eq_one]
      apply Nat.dvd_gcd _ (orderOf_dvd_iff_pow_eq_one.mpr hx)
      exact (orderOf_dvd_natCard x).trans card.dvd
    have singleton : Finset.univ.filter (fun x : cyclic (q i) (a i) => x^(p^j)=1)={1} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨one x,fun e => by simp [e]⟩
    rw [singleton,Finset.card_singleton]

/-- Primary torsion counts determine the whole finite abelian group. -/
theorem iso_of_prime_roots {X Y : Type} [CommGroup X] [CommGroup Y] [Fintype X] [Fintype Y]
    (roots : ∀ p : ℕ, p.Prime → ∀ j : ℕ, rootCount X (p^j)=rootCount Y (p^j)) : Nonempty (X ≃* Y) := by
  classical
  obtain ⟨ι,fi,q,a,hq,ha,⟨f⟩⟩ := split_primary X
  obtain ⟨κ,fk,r,b,hr,hb,⟨g⟩⟩ := split_primary Y
  have matchP (p : ℕ) : ∃ e : {i // q i=p} ≃ {i // r i=p}, ∀ i, a i.val = b (e i).val := by
    by_cases prime : p.Prime
    · apply match_exponents (fun i : {i // q i=p} => a i.val) (fun i : {i // r i=p} => b i.val) (fun i => ha i.val) (fun i => hb i.val)
      intro j
      have eq := roots p prime j
      rw [roots_equiv f,roots_equiv g,primary_root_sum q a hq prime,primary_root_sum r b hr prime] at eq
      exact Nat.pow_right_injective prime.two_le eq
    · letI : IsEmpty {i // q i=p} := ⟨fun i => prime (i.property ▸ hq i.val)⟩
      letI : IsEmpty {i // r i=p} := ⟨fun i => prime (i.property ▸ hr i.val)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _,fun i => isEmptyElim i⟩
  choose localEq exps using matchP
  let e := (Equiv.sigmaFiberEquiv q).symm.trans ((Equiv.sigmaCongrRight localEq).trans (Equiv.sigmaFiberEquiv r))
  have primeEq : q=(fun i => r (e i)) := funext fun i => ((localEq (q i) ⟨i,rfl⟩).2).symm
  have expEq : a=(fun i => b (e i)) := funext fun i => exps (q i) ⟨i,rfl⟩
  let reindex : (∀ i, cyclic (r i) (b i)) ≃* (∀ i, cyclic (r (e i)) (b (e i))) :=
    { (Equiv.piCongrLeft (fun i => cyclic (r i) (b i)) e).symm with map_mul' := fun _ _ => rfl }
  rw [primeEq,expEq] at f
  exact ⟨(f.trans reindex.symm).trans g.symm⟩


private def horizon : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (horizon n) (n+1)

private theorem horizon_pos (n : ℕ) : 0 < horizon n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

private theorem divides_horizon {r n : ℕ} (rp : 0<r) (le : r≤n) : r ∣ horizon n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : r=n+1
    · subst r; exact Nat.dvd_lcm_right _ _
    · exact (ih (by omega)).trans (Nat.dvd_lcm_left _ _)

private theorem horizon_bound {p j n : ℕ} (hp : p.Prime) (h : p^j ∣ horizon n) : p^j ≤ max 1 n := by
  induction n with
  | zero => exact Nat.le_of_dvd (by decide) h
  | succ n ih =>
    have H := (hp.pow_dvd_iff_le_factorization (horizon_pos (n+1)).ne').mp h
    rw [horizon,Nat.factorization_lcm (horizon_pos n).ne' (Nat.succ_ne_zero n),Finsupp.sup_apply] at H
    rcases le_max_iff.mp H with a|b
    · have lo := ih ((hp.pow_dvd_iff_le_factorization (horizon_pos n).ne').mpr a)
      omega
    · have d := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr b
      have B := Nat.le_of_dvd (Nat.succ_pos n) d
      omega

private def torsion (X : Type) [CommGroup X] (n : ℕ) : Subgroup X := (powMonoidHom n).ker

private theorem torsion_roots (X : Type) [CommGroup X] (d n : ℕ) :
    rootCount (torsion X d) n=rootCount X (Nat.gcd d n) := by
  have den (x : X) : x^(Nat.gcd d n)=1 ↔ x^d=1 ∧ x^n=1 := by
    simp only [← orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff]
  apply Nat.card_congr
  exact {
    toFun := fun x => ⟨x.1.val,(den _).2 ⟨x.1.property,congrArg Subtype.val x.2⟩⟩
    invFun := fun y => ⟨⟨y.val,((den _).1 y.2).1⟩,Subtype.ext ((den _).1 y.2).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- The known counts of roots at smaller orders determine all the short
witnesses simultaneously, including the overlaps between different witnesses. -/
theorem short_of_roots {X Y : Type} [CommGroup X] [CommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : ℕ} (hm : 2 ≤ m) (size : Nat.card X=Nat.card Y)
    (old : ∀ r : ℕ, r < m → rootCount X r=rootCount Y r) : shortCount X m=shortCount Y m := by
  classical
  let d := horizon (m-1)
  have same (p : ℕ) (hp : p.Prime) (j : ℕ) : rootCount (torsion X d) (p^j)=rootCount (torsion Y d) (p^j) := by
    rw [torsion_roots,torsion_roots]
    obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p^j))
    have div : p^k ∣ d := eq ▸ Nat.gcd_dvd_left d (p^j)
    have bound := horizon_bound hp div
    apply old
    rw [eq]
    omega
  obtain ⟨e⟩ := iso_of_prime_roots same
  apply short_transport (torsion X d) (torsion Y d) e _ _ size
  all_goals
    intro g hg
    change g^d=1
    exact orderOf_dvd_iff_pow_eq_one.mp (divides_horizon (orderOf_pos g) (by omega))


private theorem whole_stable_power [Finite G] (g x : G) (j : ℕ) :
    shift (g^j) (orbitSegment g x (orderOf g))=orbitSegment g x (orderOf g) := by
  let C := orbitSegment g x (orderOf g)
  induction j with
  | zero => change shift (g^0) C=C;rw [pow_zero];unfold shift;simp only [one_mul,Finset.image_id']
  | succ j ih =>
    change shift (g^(j+1)) C=C
    have eq : shift (g^(j+1)) C=shift g (shift (g^j) C) := by
      unfold shift
      rw [Finset.image_image,pow_succ']
      simp only [Function.comp_def,mul_assoc]
    rw [eq,ih,whole_stable]

private theorem missing_one [Finite G] {g x : G} {m : ℕ} (ord : orderOf g=m+1) :
    orbitSegment g x m=orbitSegment g x (orderOf g) \ {g^m*x} := by
  have missing : g^m*x ∉ orbitSegment g x m := by
    rintro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    have jl := Finset.mem_range.mp hj
    have := pow_injOn_Iio_orderOf (show j<orderOf g by omega) (show m < orderOf g by omega) (mul_right_cancel eq)
    omega
  rw [ord]
  have eq : orbitSegment g x (m+1)=insert (g^m*x) (orbitSegment g x m) := by
    unfold orbitSegment
    rw [Finset.range_add_one,Finset.image_insert]
  rw [eq]
  ext y
  simp only [Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_insert]
  exact ⟨fun h => ⟨Or.inr h,fun e => missing (e ▸ h)⟩,fun h => h.1.resolve_left h.2⟩

private theorem missing_power_loss [Finite G] {g x : G} {m j : ℕ}
    (ord : orderOf g=m+1) (notOne : g^j≠1) :
    (orbitSegment g x m \ shift (g^j) (orbitSegment g x m)).card=1 := by
  let C := orbitSegment g x (orderOf g)
  let last := g^m*x
  have mem : last∈C := Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (by omega),rfl⟩
  have fix : shift (g^j) C=C := whole_stable_power g x j
  have both : g^j*last∈C := fix ▸ Finset.mem_image_of_mem _ mem
  have ne : g^j*last≠last := fun h => notOne (mul_right_cancel (h.trans (one_mul _).symm))
  rw [missing_one ord]
  change ((C \ {last}) \ shift (g^j) (C \ {last})).card=1
  have eq : shift (g^j) (C \ {last})=C \ {g^j*last} := by
    unfold shift
    rw [Finset.image_sdiff _ _ (fun _ _ h => mul_left_cancel h),Finset.image_singleton]
    exact congrArg (· \ {g^j*last}) fix
  rw [eq]
  have diff : (C \ {last}) \ (C \ {g^j*last})={g^j*last} := by
    ext y
    simp only [Finset.mem_sdiff,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨yc,_⟩,h⟩
      by_contra inequality
      exact h ⟨yc,inequality⟩
    · rintro rfl
      simp [both,ne]
  rw [diff,Finset.card_singleton]

private theorem missing_witness [Finite G] {g h x : G} {m : ℕ} (hm : 2 ≤ m) (ord : orderOf g=m+1)
    (loss : (orbitSegment g x m \ shift h (orbitSegment g x m)).card=1) :
    h ∈ Subgroup.zpowers g ∧ h≠1 := by
  let A := orbitSegment g x m
  have sz : A.card=m := prefix_size g x (by omega)
  have L := (loss_iff h A).mpr loss
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (shift h A ∩ A).card by omega)
  obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨b,_,ey⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
  have rel : h*g^a=g^b := mul_right_cancel (by rw [mul_assoc,eq,ey] : h*g^a*x=g^b*x)
  have he : h=g^b/(g^a) := by rw [← rel,mul_div_cancel_right]
  refine ⟨he ▸ (Subgroup.zpowers g).div_mem ((Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers g) _) ((Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers g) _),?_⟩
  rintro rfl
  simp [shift] at loss


private theorem missing_iff [Finite G] {g h x : G} {m : ℕ} (hm : 2 ≤ m) (ord : orderOf g=m+1) :
    (orbitSegment g x m \ shift h (orbitSegment g x m)).card=1 ↔ h∈Subgroup.zpowers g ∧ h≠1 := by
  constructor
  · exact missing_witness hm ord
  · rintro ⟨member,ne⟩
    have natMem := (mem_powers_iff_mem_zpowers).mpr member
    obtain ⟨j,ej⟩ := natMem
    change g^j=h at ej
    subst h
    exact missing_power_loss ord ne

private theorem missing_short [Finite G] {g x : G} {m : ℕ} (hm : 3 ≤ m) (ord : orderOf g=m+1)
    (composite : ¬(m+1).Prime) :
    ∃ h : G, orderOf h < m ∧ (orbitSegment g x m \ shift h (orbitSegment g x m)).card=1 := by
  obtain ⟨k,div,large,proper⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ m+1)).mp composite
  have div' : k ∣ orderOf g := ord ▸ div
  let h := g^(orderOf g/k)
  have eh : orderOf h=k := orderOf_pow_orderOf_div (orderOf_pos g).ne' div'
  have lt : k < m := by
    have nk : k ≠ m := by
      intro ek
      rw [ek] at div
      have d : m ∣ 1 := by simpa using Nat.dvd_sub div (dvd_refl m)
      have := Nat.dvd_one.mp d
      omega
    omega
  refine ⟨h,eh ▸ lt,missing_power_loss ord ?_⟩
  intro h1
  change h=1 at h1
  rw [h1,orderOf_one] at eh
  omega

private theorem missing_card [Fintype G] {g x : G} {m : ℕ} (hm : 2 ≤ m) (ord : orderOf g=m+1) :
    (Finset.univ.filter (fun h : G => (orbitSegment g x m \ shift h (orbitSegment g x m)).card=1)).card=m := by
  classical
  let C := (Subgroup.zpowers g).carrier.toFinset
  have eq : Finset.univ.filter (fun h : G => (orbitSegment g x m \ shift h (orbitSegment g x m)).card=1) = C.erase 1 := by
    ext h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,missing_iff hm ord]
    simpa [C,and_comm] 
  have size : C.card=orderOf g := by
    dsimp [C]
    rw [Set.toFinset_card]
    exact Fintype.card_zpowers
  have inside : (1 : G) ∈ C := by simp [C]
  rw [eq,Finset.card_erase_of_mem inside,size,ord]
  omega

private noncomputable def exactCount (X : Type) [Group X] [Fintype X] (r : ℕ) := by
  classical
  exact (Finset.univ.filter (fun x : X => orderOf x=r)).card

private theorem roots_sum (X : Type) [Group X] [Fintype X] [DecidableEq X] {n : ℕ} (hn : 0<n) :
    rootCount X n=∑ r ∈ n.divisors,exactCount X r := by
  classical
  rw [root_filter]
  symm
  change (∑ r ∈ n.divisors,(Finset.univ.filter (fun x : X => orderOf x=r)).card)=_
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp [Nat.mem_divisors,hn.ne',orderOf_dvd_iff_pow_eq_one]

private theorem roots_in_generator {X : Type} [Group X] [Fintype X] [DecidableEq X]
    (g : X) {d : ℕ} (ord : orderOf g=d)
    (bound : (Finset.univ.filter (fun x : X => x^d=1)).card ≤ d)
    {x : X} (hx : x^d=1) : x∈Subgroup.zpowers g := by
  classical
  let K := Subgroup.zpowers g
  have incl : (K : Set X).toFinset ⊆ Finset.univ.filter (fun y : X => y^d=1) := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have mem : y∈K := Set.mem_toFinset.mp hy
    have dv := orderOf_dvd_natCard (⟨y,mem⟩ : K)
    rw [Subgroup.orderOf_mk,Nat.card_zpowers,ord] at dv
    exact orderOf_dvd_iff_pow_eq_one.mp dv
  have card : (K : Set X).toFinset.card=d := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card]
    exact (Nat.card_zpowers g).trans ord
  have eq := Finset.eq_of_subset_of_card_le incl (card ▸ bound)
  exact Set.mem_toFinset.mp (eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)

private theorem normal_generator {X : Type} [Group X] [Fintype X] [DecidableEq X]
    (g : X) {d : ℕ} (ord : orderOf g=d)
    (bound : (Finset.univ.filter (fun x : X => x^d=1)).card ≤ d) :
    (Subgroup.zpowers g).Normal := by
  constructor
  intro a ha b
  apply roots_in_generator g ord bound
  have dv := orderOf_dvd_natCard (⟨a,ha⟩ : Subgroup.zpowers g)
  rw [Subgroup.orderOf_mk,Nat.card_zpowers,ord] at dv
  rw [conj_pow,orderOf_dvd_iff_pow_eq_one.mp dv,mul_one,mul_inv_cancel]

private theorem combine {X : Type} [Group X] [Finite X] (g h : X)
    [ng : (Subgroup.zpowers g).Normal] [nh : (Subgroup.zpowers h).Normal]
    (cop : (orderOf g).Coprime (orderOf h)) :
    orderOf (g*h)=orderOf g*orderOf h ∧ (Subgroup.zpowers (g*h)).Normal := by
  classical
  let A := Subgroup.zpowers g
  let B := Subgroup.zpowers h
  have dis : Disjoint A B := Subgroup.disjoint_of_coprime_natCard (by simpa [A,B] using cop)
  have central := Subgroup.commutator_eq_bot_iff_le_centralizer.mp (Subgroup.commutator_eq_bot_of_disjoint dis)
  have comm : Commute g h := (central (Subgroup.mem_zpowers g) h (Subgroup.mem_zpowers h)).symm
  have ord := comm.orderOf_mul_eq_mul_orderOf_of_coprime cop
  refine ⟨ord,?_⟩
  let K := A ⊔ B
  have incA : A ≤ K := le_sup_left
  have incB : B ≤ K := le_sup_right
  have le : Subgroup.zpowers (g*h) ≤ K := Subgroup.zpowers_le_of_mem
    (K.mul_mem (incA (Subgroup.mem_zpowers g)) (incB (Subgroup.mem_zpowers h)))
  let f (v : A × B) : K := ⟨v.1.val*v.2.val,K.mul_mem (incA v.1.property) (incB v.2.property)⟩
  have sur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨a,ha,b,hb,eq⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext eq⟩
  have size := Nat.card_le_card_of_surjective f sur
  rw [Nat.card_prod,Nat.card_zpowers,Nat.card_zpowers,← ord,← Nat.card_zpowers] at size
  have eq : Subgroup.zpowers (g*h)=K := Subgroup.eq_of_le_of_card_ge le size
  rw [eq]
  exact Subgroup.sup_normal A B

/-- Assemble the normal cyclic primary subgroups into a normal cyclic carrier. -/
theorem assemble {X : Type} [Group X] [Finite X] {D : ℕ} (pos : 0<D)
    (primary : ∀ p j : ℕ, p.Prime → p^j ∣ D →
      ∃ g : X, orderOf g=p^j ∧ (Subgroup.zpowers g).Normal) :
    ∃ g : X, orderOf g=D ∧ (Subgroup.zpowers g).Normal := by
  have go (d : ℕ) : d∣D → ∃ g : X, orderOf g=d ∧ (Subgroup.zpowers g).Normal := by
    induction d using Nat.recOnPrimeCoprime with
    | zero => intro dz;simp at dz;omega
    | prime_pow p j hp => exact primary p j hp
    | coprime a b _ _ cop ia ib =>
      intro dv
      obtain ⟨g,ag,ng⟩ := ia ((dvd_mul_right a b).trans dv)
      obtain ⟨h,bh,nh⟩ := ib ((dvd_mul_left b a).trans dv)
      letI := ng
      letI := nh
      have both := combine g h (by simpa [ag,bh] using cop)
      exact ⟨g*h,by simpa [ag,bh] using both.1,both.2⟩
  exact go D dvd_rfl


private theorem cyclic_carrier (Z : Type) [Group Z] [Fintype Z] [DecidableEq Z]
    {m : ℕ} (hm : 2 ≤ m)
    (existsOrd : ∀ d : ℕ, 0<d → d < m → d∣Fintype.card Z → ∃ g : Z, orderOf g=d)
    (bound : ∀ d : ℕ, 0<d → d < m → (Finset.univ.filter (fun z : Z => z^d=1)).card ≤ d) :
    ∃ g : Z, orderOf g=Nat.gcd (Fintype.card Z) (horizon (m-1)) ∧
      (Subgroup.zpowers g).Normal ∧ (∀ z : Z, orderOf z < m → z∈Subgroup.zpowers g) := by
  let D := Nat.gcd (Fintype.card Z) (horizon (m-1))
  have dp : 0<D := Nat.gcd_pos_of_pos_left _ Fintype.card_pos
  have dG : D∣Fintype.card Z := Nat.gcd_dvd_left ..
  have dh : D∣horizon (m-1) := Nat.gcd_dvd_right ..
  obtain ⟨g,og,ng⟩ := assemble (X := Z) dp (by
    intro p j prime dv
    have small := horizon_bound prime (dv.trans dh)
    have pos := pow_pos prime.pos j
    obtain ⟨y,oy⟩ := existsOrd (p^j) pos (by omega) (dv.trans dG)
    exact ⟨y,oy,normal_generator y oy (bound _ pos (by omega))⟩)
  refine ⟨g,og,ng,?_⟩
  intro z small
  let d := orderOf z
  have dz : d∣D := Nat.dvd_gcd (orderOf_dvd_card (x := z))
    (divides_horizon (orderOf_pos z) (by omega))
  have yord : orderOf (g^(orderOf g/d))=d :=
    orderOf_pow_orderOf_div (orderOf_pos g).ne' (og.symm ▸ dz)
  have mem := roots_in_generator (g^(orderOf g/d)) yord (bound _ (orderOf_pos z) small)
    (pow_orderOf_eq_one z)
  exact (Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers g _)) mem

/-- Short-witness counts agree with a cyclic group when all smaller element counts agree. -/
theorem short_against_cyclic {X Y : Type} [Group X] [Group Y] [IsCyclic Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {m : ℕ} (hm : 2 ≤ m)
    (sz : Fintype.card X=Fintype.card Y)
    (known : ∀ d : ℕ, d < m → exactCount X d=exactCount Y d) : shortCount X m=shortCount Y m := by
  classical
  have roots {d : ℕ} (pos : 0<d) (small : d < m) : rootCount X d=rootCount Y d := by
    rw [roots_sum X pos,roots_sum Y pos]
    apply Finset.sum_congr rfl
    intro k hk
    exact known k ((Nat.le_of_dvd pos (Nat.dvd_of_mem_divisors hk)).trans_lt small)
  have posY (d : ℕ) (p : 0<d) (dv : d∣Fintype.card Y) : 0<exactCount Y d := by
    change 0<(Finset.univ.filter (fun y : Y => orderOf y=d)).card
    rw [IsCyclic.card_orderOf_eq_totient dv]
    exact Nat.totient_pos.mpr p
  have exists_elt (Z : Type) [Group Z] [Fintype Z] (d : ℕ) (h : 0<exactCount Z d) :
      ∃ z : Z, orderOf z=d := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp h
    exact ⟨z,(Finset.mem_filter.mp hz).2⟩
  obtain ⟨x,cx,nx,hx⟩ := cyclic_carrier X hm (fun d pos sm dv =>
    exists_elt X d (by rw [known d sm]; exact posY d pos (sz ▸ dv))) (by
      intro d pos sm
      rw [← root_filter,roots pos sm,root_filter]
      exact IsCyclic.card_pow_eq_one_le pos)
  obtain ⟨y,cy,ny,hy⟩ := cyclic_carrier Y hm (fun d pos _ dv => exists_elt Y d (posY d pos dv))
    (fun _ pos _ => IsCyclic.card_pow_eq_one_le pos)
  letI := nx
  letI := ny
  have same : Nat.card (Subgroup.zpowers x)=Nat.card (Subgroup.zpowers y) := by
    rw [Nat.card_zpowers,Nat.card_zpowers,cx,cy,sz]
  exact short_transport _ _ (mulEquivOfCyclicCardEq same) hx hy (by simpa [Nat.card_eq_fintype_card] using sz)

private theorem short_of_orders {X Y : Type} [CommGroup X] [CommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : ℕ} (hm : 2 ≤ m) (size : Nat.card X=Nat.card Y)
    (old : ∀ i : ℕ, i < m → exactCount X i=exactCount Y i) : shortCount X m=shortCount Y m := by
  apply short_of_roots hm size
  intro r hr
  by_cases z : r=0
  · subst r
    simpa [root_filter,Nat.card_eq_fintype_card] using size
  · rw [roots_sum X (Nat.pos_of_ne_zero z),roots_sum Y (Nat.pos_of_ne_zero z)]
    apply Finset.sum_congr rfl
    intro k hk
    exact old k ((Nat.le_of_dvd (Nat.pos_of_ne_zero z) (Nat.dvd_of_mem_divisors hk)).trans_lt hr)

private theorem prime_witness [Finite G] {g h x : G} {m : ℕ} (hm : 2 ≤ m)
    (prime : (m+1).Prime) (ord : orderOf g=m+1) (loss : (orbitSegment g x m \ shift h (orbitSegment g x m)).card=1) :
    orderOf h=m+1 := by
  obtain ⟨member,ne⟩ := missing_witness hm ord loss
  let t : Subgroup.zpowers g := ⟨h,member⟩
  have div := orderOf_dvd_natCard t
  rw [Nat.card_zpowers,ord] at div
  have e : orderOf t=orderOf h := Subgroup.orderOf_mk _ _
  rw [e] at div
  exact (Nat.dvd_prime prime).mp div |>.resolve_left (fun e => ne (orderOf_eq_one_iff.mp e))
private noncomputable def middleCount (X : Type) [Group X] [Fintype X] [DecidableEq X] (m : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset X)).filter (fun A => A.card=m ∧
    ∃ g : X, orderOf g=m+1 ∧ (A \ shift g A).card=1)).card

theorem middle_count [Fintype G] {m : ℕ} (hm : 2 ≤ m) (prime : (m+1).Prime) :
    m*middleCount G m=Fintype.card G*(Finset.univ.filter (fun g : G => orderOf g=m+1)).card := by
  classical
  let D := Finset.univ.filter (fun g : G => orderOf g=m+1)
  let B := (Finset.univ : Finset (Finset G)).filter (fun A => A.card=m ∧ ∃ g : G, orderOf g=m+1 ∧ (A \ shift g A).card=1)
  let W (A : Finset G) := Finset.univ.filter (fun g : G => (A \ shift g A).card=1)
  have wc {A : Finset G} (hA : A∈B) : (W A).card=m := by
    obtain ⟨sz,g,lg,l⟩ := (Finset.mem_filter.mp hA).2
    obtain ⟨x,seg,_⟩ := segment_of_loss (by omega : A.card < orderOf g) l
    rw [sz] at seg
    rw [seg]
    exact missing_card hm lg
  have two : (B.sigma W).card=m*middleCount G m := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _A ∈ B, m := Finset.sum_congr rfl (fun _ h => wc h)
      _ = _ := by simp [B,middleCount,Nat.mul_comm]
  let f (p : G × G) : (A : Finset G) × G := ⟨orbitSegment p.2 p.1 m,p.2⟩
  have bij : ((Finset.univ : Finset G) ×ˢ D).card=(B.sigma W).card := by
    apply Finset.card_bij (fun p _ => f p)
    · rintro ⟨x,g⟩ hp
      have large := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      change orderOf g=m+1 at large
      have gt : m < orderOf g := by omega
      have l := prefix_loss g x (show 0 < m by omega) gt
      have sz := prefix_size g x gt.le
      have one : (orbitSegment g x m \ shift g (orbitSegment g x m)).card=1 := by rw [l,Finset.card_singleton]
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,sz,g,large,one⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩⟩
    · rintro ⟨x,g⟩ hp ⟨y,h⟩ hq e
      have gh : g=h := congrArg (fun v : (A : Finset G) × G => v.2) e
      subst h
      have E : orbitSegment g x m=orbitSegment g y m := congrArg Sigma.fst e
      have large := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      change orderOf g=m+1 at large
      have gt : m < orderOf g := by omega
      have L := prefix_loss g x (show 0 < m by omega) gt
      rw [E,prefix_loss g y (by omega) gt] at L
      exact Prod.ext (Finset.singleton_injective L.symm) rfl
    · rintro ⟨A,g⟩ he
      obtain ⟨hB,hW⟩ := Finset.mem_sigma.mp he
      have sz : A.card=m := ((Finset.mem_filter.mp hB).2).1
      have l : (A \ shift g A).card=1 := (Finset.mem_filter.mp hW).2
      obtain ⟨g₀,lg₀,l₀⟩ := ((Finset.mem_filter.mp hB).2).2
      change orderOf g₀=m+1 at lg₀
      change (A \ shift g₀ A).card=1 at l₀
      obtain ⟨x₀,E₀,_⟩ := segment_of_loss (by omega : A.card < orderOf g₀) l₀
      rw [sz] at E₀
      have lg : orderOf g=m+1 := prime_witness hm prime lg₀ (E₀ ▸ l)
      obtain ⟨x,eq,_⟩ := segment_of_loss (by omega : A.card < orderOf g) l
      rw [sz] at eq
      refine ⟨(x,g), Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(show orderOf g=m+1 by omega)⟩⟩,?_⟩
      change (⟨orbitSegment g x m,g⟩ : (T : Finset G) × G)=⟨A,g⟩
      rw [← eq]
  rw [← two,← bij,Finset.card_product,Finset.card_univ]



/-- The three disjoint contributions in the reconstruction recurrence. -/
theorem counts_partition [Fintype G] {m : ℕ} (hm : 3 ≤ m) :
    goodCount G m 1 = shortCount G m + longCount G m +
      if (m+1).Prime then middleCount G m else 0 := by
  classical
  let B := (Finset.univ : Finset (Finset G)).filter (fun A => IsGood A m 1)
  let S := (Finset.univ : Finset (Finset G)).filter (fun A => A.card=m ∧ ∃ g : G, orderOf g < m ∧ (A \ shift g A).card=1)
  let L := (Finset.univ : Finset (Finset G)).filter (fun A => A.card=m ∧ ∃ g : G, m+2 ≤ orderOf g ∧ (A \ shift g A).card=1)
  let M := (Finset.univ : Finset (Finset G)).filter (fun A => A.card=m ∧ ∃ g : G, orderOf g=m+1 ∧ (A \ shift g A).card=1)
  have good {A : Finset G} {g : G} (sz : A.card=m) (loss : (A \ shift g A).card=1) : A∈B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,sz,g,sz ▸ (loss_iff _ _).mpr loss⟩
  have cover {A : Finset G} (mem : A∈B) : A∈S ∨ A∈L ∨ A∈M := by
    obtain ⟨sz,g,w⟩ := (Finset.mem_filter.mp mem).2
    have loss := (loss_iff g A).mp (sz ▸ w)
    have ne : orderOf g≠m := fun h => (order_not_dvd_of_one_loss g A loss) ((h.trans sz.symm).dvd)
    rcases lt_or_gt_of_ne ne with small|big
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sz,g,small,loss⟩)
    by_cases exactOrder : orderOf g=m+1
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sz,g,exactOrder,loss⟩))
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sz,g,by omega,loss⟩))
  have fromS {A : Finset G} (h : A∈S) : A∈B := by obtain ⟨sz,g,_,l⟩ := (Finset.mem_filter.mp h).2;exact good sz l
  have fromL {A : Finset G} (h : A∈L) : A∈B := by obtain ⟨sz,g,_,l⟩ := (Finset.mem_filter.mp h).2;exact good sz l
  have fromM {A : Finset G} (h : A∈M) : A∈B := by obtain ⟨sz,g,_,l⟩ := (Finset.mem_filter.mp h).2;exact good sz l
  have longOnly {A : Finset G} (h : A∈L) {t : G} (loss : (A \ shift t A).card=1) : m+2 ≤ orderOf t := by
    obtain ⟨sz,g,lg,l⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨x,E,_⟩ := segment_of_loss (by omega : A.card<orderOf g) l
    rw [sz] at E
    rcases witness_unique (by omega : 2 ≤ m) lg (E ▸ loss) with e|e <;> simpa [e] using lg
  have dis : Disjoint S L := Finset.disjoint_left.mpr (fun A hS hL => by
    obtain ⟨_,g,small,l⟩ := (Finset.mem_filter.mp hS).2
    have := longOnly hL l
    omega)
  change B.card = S.card + L.card + if (m+1).Prime then M.card else 0
  by_cases prime : (m+1).Prime
  · rw [if_pos prime]
    have d : Disjoint (S∪L) M := Finset.disjoint_left.mpr (fun A both mid => by
      obtain ⟨sz,g,eg,l⟩ := (Finset.mem_filter.mp mid).2
      obtain ⟨x,E,_⟩ := segment_of_loss (by omega : A.card < orderOf g) l
      rw [sz] at E
      rcases Finset.mem_union.mp both with sm|lg
      · obtain ⟨_,t,lower,w⟩ := (Finset.mem_filter.mp sm).2
        have := prime_witness (by omega : 2 ≤ m) prime eg (E ▸ w)
        omega
      · have := longOnly lg l
        omega)
    have E : B=S∪L∪M := by
      ext A
      simp only [Finset.mem_union]
      constructor
      · intro h;rcases cover h with s|l|m
        · exact Or.inl (Or.inl s)
        · exact Or.inl (Or.inr l)
        · exact Or.inr m
      · rintro ((s|l)|m)
        · exact fromS s
        · exact fromL l
        · exact fromM m
    rw [E,Finset.card_union_of_disjoint d,Finset.card_union_of_disjoint dis]
  · rw [if_neg prime,add_zero]
    have E : B=S∪L := by
      ext A
      rw [Finset.mem_union]
      constructor
      · intro h;rcases cover h with s|l|mid
        · exact Or.inl s
        · exact Or.inr l
        · obtain ⟨sz,g,eg,l⟩ := (Finset.mem_filter.mp mid).2
          obtain ⟨x,E,_⟩ := segment_of_loss (by omega : A.card<orderOf g) l
          rw [sz] at E
          have w := missing_short (x := x) hm eg prime
          rw [← E] at w
          exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sz,w⟩)
      · exact fun h => h.elim fromS fromL
    rw [E,Finset.card_union_of_disjoint dis]


private noncomputable def tail (X : Type) [Group X] [Fintype X] (m : ℕ) :=
  (Finset.univ.filter (fun x : X => m+2 ≤ orderOf x)).card

private theorem tail_total (X : Type) [Group X] [Fintype X] (m : ℕ) :
    tail X m+exactCount X (m+1)+(∑ r ∈ Finset.range (m+1),exactCount X r)=Fintype.card X := by
  classical
  have sum : (∑ r ∈ Finset.range (m+2),exactCount X r)=(Finset.univ.filter (fun x : X => orderOf x < m+2)).card := by
    unfold exactCount
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  rw [show m+2=(m+1)+1 by omega,Finset.sum_range_succ] at sum
  have eq := (Finset.univ : Finset X).card_filter_add_card_filter_not (fun x : X => orderOf x < m+2)
  simp only [not_lt,Finset.card_univ] at eq
  change (∑ r ∈ Finset.range (m+1),exactCount X r) + exactCount X (m+1) = (Finset.univ.filter (fun x : X => orderOf x < m+2)).card at sum
  rw [← sum] at eq
  unfold tail
  omega

/-- With the smaller element orders known, the next one is forced by a
single entry of the one-loss column. -/
private theorem recover_given_short {X Y : Type} [Group X] [Group Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : ℕ} (hm : 3 ≤ m)
    (size : Fintype.card X=Fintype.card Y) (entry : goodCount X m 1=goodCount Y m 1)
    (short : shortCount X m=shortCount Y m)
    (old : ∀ d : ℕ, d ≤ m → exactCount X d=exactCount Y d) :
    exactCount X (m+1)=exactCount Y (m+1) := by
  let n := Fintype.card X
  have np : 0<n := Fintype.card_pos
  have oldsum : (∑ r ∈ Finset.range (m+1),exactCount X r)=∑ r ∈ Finset.range (m+1),exactCount Y r := by
    apply Finset.sum_congr rfl
    exact fun r h => old r (by have := Finset.mem_range.mp h;omega)
  have t := tail_total X m
  rw [oldsum,size] at t
  have total : tail X m+exactCount X (m+1)=tail Y m+exactCount Y (m+1) := by
    have v := tail_total Y m
    omega
  rw [counts_partition hm,counts_partition hm,short] at entry
  have lx : 2*longCount X m=n*tail X m := long_count (by omega)
  have ly : 2*longCount Y m=n*tail Y m := by change _=Fintype.card X*_;rw [size];exact long_count (by omega)
  by_cases prime : (m+1).Prime
  · simp only [if_pos prime] at entry
    have mx : m*middleCount X m=n*exactCount X (m+1) := middle_count (by omega) prime
    have my : m*middleCount Y m=n*exactCount Y (m+1) := by change _=Fintype.card X*_;rw [size];exact middle_count (by omega) prime
    have sum : longCount X m+middleCount X m=longCount Y m+middleCount Y m := by omega
    have scaled : n*(m*tail X m+2*exactCount X (m+1))=n*(m*tail Y m+2*exactCount Y (m+1)) := by
      calc
        _ = m*(n*tail X m)+2*(n*exactCount X (m+1)) := by ring
        _ = 2*m*(longCount X m+middleCount X m) := by rw [← lx,← mx];ring
        _ = 2*m*(longCount Y m+middleCount Y m) := by rw [sum]
        _ = m*(n*tail Y m)+2*(n*exactCount Y (m+1)) := by rw [← ly,← my];ring
        _ = _ := by ring
    have S := Nat.eq_of_mul_eq_mul_left np scaled
    have cancel {m a b c d : ℕ} (hm : 3 ≤ m) (H : a+b=c+d) (S : m*a+2*b=m*c+2*d) : b=d := by
      have mt := congrArg (m*·) H
      change m*(a+b)=m*(c+d) at mt
      have split : m=m-2+2 := by omega
      rw [split] at mt S
      simp only [Nat.mul_add,Nat.add_mul] at mt S
      exact Nat.eq_of_mul_eq_mul_left (show 0 < m-2 by omega) (show (m-2)*b=(m-2)*d by omega)
    exact cancel hm total S
  · simp only [if_neg prime,add_zero] at entry
    have e : longCount X m=longCount Y m := by omega
    rw [e] at lx
    have h := Nat.eq_of_mul_eq_mul_left np (lx.symm.trans ly)
    omega

theorem recover_next {X Y : Type} [CommGroup X] [CommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : ℕ} (hm : 3 ≤ m)
    (size : Fintype.card X=Fintype.card Y) (entry : goodCount X m 1=goodCount Y m 1)
    (old : ∀ d : ℕ, d ≤ m → exactCount X d=exactCount Y d) :
    exactCount X (m+1)=exactCount Y (m+1) := by
  exact recover_given_short hm size entry (short_of_orders (X := X) (Y := Y) (by omega)
    (by simpa [Nat.card_eq_fintype_card] using size) (fun r h => old r h.le)) old

private theorem low_exact (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    exactCount X 0=0 ∧ exactCount X 1=1 ∧ rootCount X 2=1+exactCount X 2 := by
  classical
  have E : exactCount X 1=1 := by
    unfold exactCount
    have one : (Finset.univ.filter (fun x : X => orderOf x=1))={1} := by ext x;simp [orderOf_eq_one_iff]
    rw [one,Finset.card_singleton]
  refine ⟨?_,E,?_⟩
  · unfold exactCount
    simp [fun x : X => (orderOf_pos x).ne']
  · rw [roots_sum X (by decide)]
    have set : Nat.divisors 2={1,2} := by decide
    rw [set,Finset.sum_pair (by decide),E]

theorem three_four_sum {X Y : Type} [CommGroup X] [CommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (size : Fintype.card X=Fintype.card Y)
    (squares : rootCount X 2=rootCount Y 2) (entry : goodCount X 3 1=goodCount Y 3 1) :
    exactCount X 3+exactCount X 4=exactCount Y 3+exactCount Y 4 := by
  obtain ⟨x0,x1,x2⟩ := low_exact X
  obtain ⟨y0,y1,y2⟩ := low_exact Y
  have low : ∀ k : ℕ, k < 3 → exactCount X k=exactCount Y k := by
    intro k hk
    interval_cases k <;> omega
  have sh := short_of_orders (X := X) (Y := Y) (by decide : 2 ≤ 3)
    (by simpa only [Nat.card_eq_fintype_card] using size) low
  rw [counts_partition (by decide : 3 ≤ 3),counts_partition (by decide : 3 ≤ 3)] at entry
  norm_num [sh] at entry
  have l : longCount X 3=longCount Y 3 := by omega
  have xx : 2*longCount X 3=Fintype.card X*tail X 3 := long_count (by decide)
  have yy : 2*longCount Y 3=Fintype.card Y*tail Y 3 := long_count (by decide)
  rw [l,size] at xx
  have tails := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Y)) (xx.symm.trans yy)
  have a := tail_total X 3
  have b := tail_total Y 3
  norm_num [Finset.sum_range_succ] at a b
  omega

/-- Agreement on the initial torsion counts and the one-loss column suffices
to reconstruct a finite abelian group, including every mixed order. -/
theorem recognition_from_three {X Y : Type} [CommGroup X] [CommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (size : Fintype.card X=Fintype.card Y)
    (squares : rootCount X 2=rootCount Y 2) (three : exactCount X 3=exactCount Y 3)
    (entry : ∀ m : ℕ, 3 ≤ m → goodCount X m 1=goodCount Y m 1) : Nonempty (X ≃* Y) := by
  obtain ⟨x0,x1,x2⟩ := low_exact X
  obtain ⟨y0,y1,y2⟩ := low_exact Y
  have all (k : ℕ) : exactCount X k=exactCount Y k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases small : k ≤ 3
      · interval_cases k <;> omega
      · have km : 3 ≤ k-1 := by omega
        have H := recover_next km size (entry _ km) (fun r hr => ih r (by omega))
        rwa [show k-1+1=k by omega] at H
  apply iso_of_prime_roots
  intro p hp j
  rw [roots_sum X (pow_pos hp.pos _),roots_sum Y (pow_pos hp.pos _)]
  exact Finset.sum_congr rfl (fun r _ => all r)


private def tri {X : Type} [Group X] [DecidableEq X] (a b : X) : Finset X := {1,a,b}
private def hits {X : Type} [Group X] [DecidableEq X] (q : X) (A : Finset X) := (shift q A ∩ A).card

private theorem hits_filter {X : Type} [Group X] [DecidableEq X] (q : X) (A : Finset X) :
    hits q A=(A.filter (fun x => q*x ∈ A)).card := by
  have e : (A.filter (fun x => q*x∈A)).image (q*·)=shift q A ∩ A := by
    ext t
    constructor
    · rintro h
      obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hx,hy⟩ := Finset.mem_filter.mp m
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx,hy⟩
    · rintro h
      obtain ⟨m,tA⟩ := Finset.mem_inter.mp h
      obtain ⟨x,xA,eq⟩ := Finset.mem_image.mp m
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨xA,eq.symm ▸ tA⟩,eq⟩
  rw [hits,← e,Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)]

private theorem extra_iff {X : Type} [Group X] [DecidableEq X] {q x : X} {A : Finset X}
    (hx : x∈A) (hq : q*x∈A) :
    hits q A≠1 ↔ ∃ t ∈ A, t≠x ∧ q*t∈A := by
  rw [hits_filter]
  let B := A.filter (fun t => q*t∈A)
  have member : x∈B := Finset.mem_filter.mpr ⟨hx,hq⟩
  constructor
  · intro h
    by_contra! no
    have eq : B={x} := by
      ext t
      simp only [Finset.mem_singleton]
      constructor
      · intro mem
        obtain ⟨tA,m⟩ := Finset.mem_filter.mp mem
        by_contra ne
        exact no t tA ne m
      · rintro rfl
        exact member
    exact h (show B.card=1 by rw [eq,Finset.card_singleton])
  · rintro ⟨t,ht,ne,m⟩ one
    obtain ⟨z,eq⟩ := Finset.card_eq_one.mp one
    have tm : t ∈ B := Finset.mem_filter.mpr ⟨ht,m⟩
    change B={z} at eq
    rw [eq,Finset.mem_singleton] at member tm
    exact ne (tm.trans member.symm)

private theorem hits_inv {X : Type} [Group X] [DecidableEq X] (q : X) (A : Finset X) :
    hits q⁻¹ A=hits q A := by
  have a := Finset.card_sdiff_add_card_inter A (shift q⁻¹ A)
  have b := Finset.card_sdiff_add_card_inter A (shift q A)
  rw [Finset.inter_comm] at a b
  unfold hits
  have := inv_loss q A
  omega

private theorem tri_card {X : Type} [Group X] [DecidableEq X] {a b : X} (ha : a≠1) (hb : b≠1) (hab : a≠b) :
    (tri a b).card=3 := by simp [tri,Ne.symm ha,Ne.symm hb,hab]

private theorem edge_first {X : Type} [Group X] [DecidableEq X] {a b : X}
    (ha : a≠1) (hb : b≠1) (hab : a≠b) :
    hits a (tri a b)≠1 ↔ (a^2=1 ∨ a*b=1 ∨ a^2=b) := by
  rw [extra_iff (x := 1) (by simp [tri]) (by simp [tri])]
  simp only [tri,Finset.mem_insert,Finset.mem_singleton]
  have aa : a*a≠a := fun h => ha (mul_right_cancel (h.trans (one_mul a).symm))
  have ab : a*b≠a := fun h => hb (mul_left_cancel (h.trans (mul_one a).symm))
  have ab' : a*b≠b := fun h => ha (mul_right_cancel (h.trans (one_mul b).symm))
  rw [sq]
  aesop


/-- A normalized triple that has no singleton intersection with any left translate
has commuting nonidentity entries. -/
theorem commute_of_no_singleton {G : Type} [Group G] [DecidableEq G] {a b : G}
    (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (h : ¬ IsGood ({1,a,b} : Finset G) 3 2) : Commute a b := by
  have hn (g : G) : hits g (tri a b) ≠ 1 := by
    intro he
    exact h ⟨tri_card ha hb hab,g,by change hits g (tri a b)+2=3; omega⟩
  have A := (edge_first ha hb hab).mp (hn a)
  have B := hn b
  rw [show tri a b=tri b a by ext; simp [tri,or_comm,or_left_comm]] at B
  have C := (edge_first hb ha hab.symm).mp B
  rcases A with aa|ab|aa
  · rcases C with bb|ba|bb
    · have ai : a⁻¹=a := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using aa : a*a=1)
      have bi : b⁻¹=b := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using bb : b*b=1)
      let g := b*a
      have ga : g*a=b := by simp [g,mul_assoc,← pow_two,aa]
      have gn : g≠1 := by
        intro he
        rw [he,one_mul] at ga
        exact hab ga
      have ex := (extra_iff (q:=g) (x:=a) (A:=tri a b) (by simp [tri]) (by simp [tri,ga])).mp (hn g)
      obtain ⟨x,hx,hxa,hgx⟩ := ex
      simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hx hgx
      rcases hx with h1|h2|h3
      · rw [h1,mul_one] at hgx
        rcases hgx with e|e|e
        · exact (gn e).elim
        · exact (hb (mul_right_cancel (show b*a=1*a from e.trans (one_mul a).symm))).elim
        · exact (ha (mul_left_cancel (show b*a=b*1 from e.trans (mul_one b).symm))).elim
      · exact (hxa h2).elim
      · rw [h3] at hgx
        rcases hgx with e|e|e
        · have z : g=b := by simpa only [bi] using (eq_inv_of_mul_eq_one_left e)
          exact (ha (mul_left_cancel (show b*a=b*1 from z.trans (mul_one b).symm))).elim
        · change a*b=b*a
          calc
            a*b = (g*b)*b := by rw [e]
            _ = b*a := by simp [g,mul_assoc,← pow_two,bb]
        · exact (gn (mul_right_cancel (e.trans (one_mul b).symm))).elim
    · have eq := inv_eq_of_mul_eq_one_right ba
      rw [← eq]
      show b⁻¹*b=b*b⁻¹; simp
    · rw [← bb]
      exact (Commute.refl b).pow_left 2
  · have eq := inv_eq_of_mul_eq_one_right ab
    rw [← eq]
    show a*a⁻¹=a⁻¹*a; simp
  · rw [← aa]
    exact (Commute.refl a).pow_right 2


private theorem edge_last {X : Type} [Group X] [DecidableEq X] {a b : X}
    (ha : a≠1) (hb : b≠1) (hab : a≠b) (hc : Commute a b) :
    hits (b/a) (tri a b)≠1 ↔ (b^2=a^2 ∨ a^2=b ∨ b^2=a) := by
  rw [extra_iff (x := a) (by simp [tri]) (by simp [tri])]
  have prod : b/a*b=b^2/a := by rw [div_eq_mul_inv, mul_assoc, hc.inv_left.eq, ← mul_assoc,sq,div_eq_mul_inv]
  have v1 : b^2≠b*a := by rw [sq];exact fun h => hab (mul_left_cancel h).symm
  have v2 : b≠b*a := fun h => ha (mul_left_cancel ((mul_one b).trans h)).symm
  simp only [tri,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨t,mem,diff,H⟩
    rcases mem with rfl|rfl|rfl
    · simp only [mul_one,div_eq_iff_eq_mul,one_mul] at H
      simp only [sq]
      aesop
    · exact (diff rfl).elim
    · rw [prod] at H
      simp only [div_eq_iff_eq_mul,one_mul,← sq] at H
      aesop
  · rintro (h|h|h)
    · refine ⟨b,by simp,Ne.symm hab,Or.inr (Or.inl ?_)⟩
      rw [prod,div_eq_iff_eq_mul,h,sq]
    · refine ⟨1,Or.inl rfl,Ne.symm ha,Or.inr (Or.inl ?_)⟩
      rw [mul_one,div_eq_iff_eq_mul,← h,sq]
    · refine ⟨b,by simp,Ne.symm hab,Or.inl ?_⟩
      rw [prod,div_eq_iff_eq_mul,h,one_mul]

private theorem tri_no_single {X : Type} [Group X] [DecidableEq X] {a b : X}
    (ha : a≠1) (hb : b≠1) (hab : a≠b) (hc : Commute a b) :
    (¬ IsGood (tri a b) 3 2) ↔
      (a^2=1 ∨ a*b=1 ∨ a^2=b) ∧ (b^2=1 ∨ a*b=1 ∨ b^2=a) ∧ (b^2=a^2 ∨ a^2=b ∨ b^2=a) := by
  let T := tri a b
  have complete : (¬ IsGood T 3 2) ↔ ∀ q, hits q T≠1 := by
    simp only [IsGood,tri_card ha hb hab, true_and,not_exists]
    constructor
    · intro h q eq
      exact h ⟨tri_card ha hb hab,q,by change hits q T+2=3;omega⟩
    · rintro h ⟨_,q,eq⟩
      change hits q T+2=3 at eq
      exact h q (by omega)
  have perm : tri a b = tri b a := by ext;simp [tri,or_comm,or_left_comm]
  have A := edge_first ha hb hab
  have B := edge_first hb ha (Ne.symm hab)
  rw [← perm,hc.eq.symm] at B
  have C := edge_last ha hb hab hc
  rw [complete,← A,← B,← C]
  constructor
  · exact fun h => ⟨h a,h b,h (b/a)⟩
  · rintro ⟨hA,hB,hC⟩ q one
    have pos : 0 < (shift q T ∩ T).card := by change 0<hits q T;omega
    obtain ⟨y,both⟩ := Finset.card_pos.mp pos
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp both).1
    have hy := (Finset.mem_inter.mp both).2
    have qeq : q=y/z := by rw [← eq,mul_div_cancel_right]
    have ia : hits a⁻¹ T≠1 := (hits_inv a T).symm ▸ hA
    have ib : hits b⁻¹ T≠1 := (hits_inv b T).symm ▸ hB
    have ic : hits (a/b) T≠1 := by rw [← inv_div];simpa only [hits_inv] using hC
    have id : hits (1:X) T≠1 := by simp only [hits,shift,one_mul,Finset.image_id',Finset.inter_self];rw [tri_card ha hb hab];decide
    clear A B C
    change hits a T ≠ 1 at hA
    change hits b T ≠ 1 at hB
    change hits (b/a) T ≠ 1 at hC
    rw [qeq] at one
    simp only [T,tri,Finset.mem_insert,Finset.mem_singleton] at hz hy
    rcases hz with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp_all only [div_self',one_div,div_one]

private theorem ord_three {X : Type} [Group X] {a : X} (ne : a≠1) (pow : a^3=1) : orderOf a=3 := by
  have d := orderOf_dvd_of_pow_eq_one pow
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp d).resolve_left (fun h => ne (orderOf_eq_one_iff.mp h))

private theorem ord_four {X : Type} [Group X] {a : X} (ne : a^2≠1) (pow : a^4=1) : orderOf a=4 := by
  have d := orderOf_dvd_of_pow_eq_one pow
  have nd : ¬orderOf a ∣ 2 := fun h => ne (orderOf_dvd_iff_pow_eq_one.mp h)
  have bound := Nat.le_of_dvd (by decide : 0 < 4) d
  generalize h : orderOf a=k at *
  interval_cases k <;> norm_num at *

private theorem tri_classes {X : Type} [Group X] [DecidableEq X] {a b : X}
    (ha : a≠1) (hb : b≠1) (hab : a≠b) (hc : Commute a b) :
    (¬ IsGood (tri a b) 3 2) ↔
    (a^2=1 ∧ b^2=1) ∨ (orderOf a=3 ∧ b=a⁻¹) ∨ (orderOf a=4 ∧ b=a⁻¹) ∨
    (orderOf a=4 ∧ b=a^2) ∨ (orderOf b=4 ∧ a=b^2) := by
  rw [tri_no_single ha hb hab hc]
  have fourth {v : X} : v^2*v^2=v^4 := by rw [← pow_add]
  have cube {v : X} : v^2*v=v^3 := by rw [← pow_succ]
  constructor
  · rintro ⟨A,B,C⟩
    by_cases inverse : a*b=1
    · have inv : b=a⁻¹ := (inv_eq_of_mul_eq_one_right inverse).symm
      have ab : b*a=1 := by rwa [hc.eq.symm]
      have sa : a^2≠1 := by
        intro sq
        have self : a=a⁻¹ := (inv_eq_of_mul_eq_one_right (by simpa [pow_two] using sq : a*a=1)).symm
        exact hab (self.trans inv.symm)
      have d : b^2*a^2=1 := by rw [inv,inv_pow,inv_mul_cancel]
      rcases C with same|s|s
      · exact Or.inr (Or.inr (Or.inl ⟨ord_four sa (by rw [← fourth,← same];simpa only [same] using d),inv⟩))
      · exact Or.inr (Or.inl ⟨ord_three ha (by rw [← cube,s,ab]),inv⟩)
      · exact Or.inr (Or.inl ⟨ord_three ha (by rw [← cube,((Commute.refl a).pow_left 2).eq,← s];simpa only [s] using d),inv⟩)
    · rcases A with s|contra|s
      · rcases B with t|contra'|t
        · exact Or.inl ⟨s,t⟩
        · contradiction
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ord_four (t ▸ ha) (by rw [← fourth,t,← sq,s]),t.symm⟩)))
      · contradiction
      · rcases B with t|contra'|t
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ord_four (s ▸ hb) (by rw [← fourth,s,← sq,t]),s.symm⟩)))
        · contradiction
        · exfalso
          apply inverse
          have eq : a^3*a=1*a := by rw [← pow_succ,← fourth,s,← sq,t,one_mul]
          have z := mul_right_cancel eq
          rw [← s,((Commute.refl a).pow_right 2).eq,cube,z]
  · rintro (⟨s,t⟩|⟨e,inv⟩|⟨e,inv⟩|⟨e,s⟩|⟨e,s⟩)
    · exact ⟨Or.inl s,Or.inl t,Or.inl (t.trans s.symm)⟩
    · have p : a^3=1 := e ▸ pow_orderOf_eq_one a
      have i : a*b=1 := by rw [inv,mul_inv_cancel]
      have y : a^2=b := mul_right_cancel (b := a) (by rw [cube,p,inv,inv_mul_cancel])
      exact ⟨Or.inr (Or.inl i),Or.inr (Or.inl i),Or.inr (Or.inl y)⟩
    · have p : a^4=1 := e ▸ pow_orderOf_eq_one a
      have i : a*b=1 := by rw [inv,mul_inv_cancel]
      have y : b^2=a^2 := mul_right_cancel (b := a^2) (by rw [fourth,p,inv,inv_pow,inv_mul_cancel])
      exact ⟨Or.inr (Or.inl i),Or.inr (Or.inl i),Or.inl y⟩
    · have p : a^4=1 := e ▸ pow_orderOf_eq_one a
      have t : b^2=1 := by rw [s,sq,fourth,p]
      exact ⟨Or.inr (Or.inr s.symm),Or.inl t,Or.inr (Or.inl s.symm)⟩
    · have p : b^4=1 := e ▸ pow_orderOf_eq_one b
      have t : a^2=1 := by rw [s,sq,fourth,p]
      exact ⟨Or.inl t,Or.inr (Or.inr s.symm),Or.inr (Or.inr s.symm)⟩

/-- Complete classification of normalized triples without a singleton translate intersection. -/
theorem exceptional_triple {G : Type} [Group G] [DecidableEq G] {a b : G}
    (ha : a≠1) (hb : b≠1) (hab : a≠b) :
    (¬IsGood ({1,a,b} : Finset G) 3 2) ↔
    (a^2=1 ∧ b^2=1 ∧ Commute a b) ∨ (orderOf a=3 ∧ b=a⁻¹) ∨
    (orderOf a=4 ∧ b=a⁻¹) ∨ (orderOf a=4 ∧ b=a^2) ∨ (orderOf b=4 ∧ a=b^2) := by
  constructor
  · intro h
    have hc := commute_of_no_singleton ha hb hab h
    have cases := (tri_classes ha hb hab hc).mp h
    tauto
  · intro cases
    have hc : Commute a b := by
      rcases cases with h|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
      · exact h.2.2
      · show a*a⁻¹=a⁻¹*a; simp
      · show a*a⁻¹=a⁻¹*a; simp
      · exact (Commute.refl a).pow_right 2
      · exact (Commute.refl b).pow_left 2
    apply (tri_classes ha hb hab hc).mpr
    tauto


/-- Ordered pairs of distinct commuting involutions; the identity is excluded. -/
private noncomputable def involutionPairs (X : Type) [Group X] [Fintype X] : Finset (X × X) := by
  classical
  exact ((Finset.univ.filter (fun a : X => orderOf a=2)).offDiag).filter
    (fun pair => Commute pair.1 pair.2)


private noncomputable def badPairs (X : Type) [Group X] [DecidableEq X] [Fintype X] : Finset (X × X) := by
  classical
  exact Finset.univ.filter (fun p : X × X => p.1≠1 ∧ p.2≠1 ∧ p.1≠p.2 ∧ ¬IsGood (tri p.1 p.2) 3 2)

private theorem badPairs_card (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    (badPairs X).card = (involutionPairs X).card+exactCount X 3+3*exactCount X 4 := by
  classical
  let E (k : ℕ) := Finset.univ.filter (fun x : X => orderOf x=k)
  let D : Fin 5 → Finset (X × X) := ![involutionPairs X,(E 3).image (fun a => (a,a⁻¹)),
    (E 4).image (fun a => (a,a⁻¹)),(E 4).image (fun a => (a,a^2)),(E 4).image (fun a => (a^2,a))]
  let tag : Fin 5 → ℕ × ℕ := ![(2,2),(3,3),(4,4),(4,2),(2,4)]
  have mem (a : X) (k : ℕ) : a ∈ E k ↔ orderOf a=k := by simp [E]
  have s2 {a : X} : orderOf a=2 ↔ a≠1 ∧ a^2=1 := by
    constructor
    · intro h
      refine ⟨fun eq => by simpa [eq] using h,h ▸ pow_orderOf_eq_one a⟩
    · rintro ⟨ne,pow⟩
      exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one pow)).resolve_left (fun h => ne (orderOf_eq_one_iff.mp h))
  have fourth {a : X} (ord : orderOf a=4) : orderOf (a^2)=2 := by
    rw [orderOf_pow_of_dvd (by decide : 2≠0) (show 2 ∣ orderOf a by rw [ord];decide),ord]
  have valid {a : X} {k : ℕ} (h : a∈E k) (hk : 2 < k) : a≠1 ∧ a⁻¹≠1 ∧ a≠a⁻¹ := by
    have eq := (mem a k).1 h
    have ne : a≠1 := by intro z;rw [z,orderOf_one] at eq;omega
    refine ⟨ne,inv_ne_one.mpr ne,?_⟩
    intro inv
    have sq : a^2=1 := by rw [pow_two];nth_rw 2 [inv];simp
    have := (s2.mpr ⟨ne,sq⟩).symm.trans eq
    omega
  have colors (i : Fin 5) (u : X×X) (h : u ∈ D i) : (orderOf u.1,orderOf u.2)=tag i := by
    fin_cases i
    · obtain ⟨a,b,_⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp h).1
      exact Prod.ext ((mem _ _).mp a) ((mem _ _).mp b)
    all_goals obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    all_goals first | exact Prod.ext ((mem _ _).mp ha) ((orderOf_inv a).trans ((mem _ _).mp ha))
                    | exact Prod.ext ((mem _ _).mp ha) (fourth ((mem _ _).mp ha))
                    | exact Prod.ext (fourth ((mem _ _).mp ha)) ((mem _ _).mp ha)
  have distinct : Function.Injective tag := by decide
  have dis : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint D := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr (fun u hi hj => ne (distinct ((colors i u hi).symm.trans (colors j u hj))))
  have Eset : badPairs X=Finset.univ.biUnion D := by
    ext u
    obtain ⟨a,b⟩ := u
    constructor
    · intro h
      obtain ⟨ha,hb,diff,bad⟩ := (Finset.mem_filter.mp h).2
      rcases (exceptional_triple ha hb diff).mp bad with h|h|h|h|h
      · exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨(mem _ _).mpr (s2.mpr ⟨ha,h.1⟩),(mem _ _).mpr (s2.mpr ⟨hb,h.2.1⟩),diff⟩,h.2.2⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨1,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,(mem _ _).mpr h.1,Prod.ext rfl h.2.symm⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨2,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,(mem _ _).mpr h.1,Prod.ext rfl h.2.symm⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨3,Finset.mem_univ _,Finset.mem_image.mpr ⟨a,(mem _ _).mpr h.1,Prod.ext rfl h.2.symm⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨4,Finset.mem_univ _,Finset.mem_image.mpr ⟨b,(mem _ _).mpr h.1,Prod.ext h.2.symm rfl⟩⟩
    · intro h
      obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp h
      have pair := colors i (a,b) h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      fin_cases i
      · obtain ⟨ma,mb,ne⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp h).1
        have A := s2.mp ((mem _ _).mp ma)
        have B := s2.mp ((mem _ _).mp mb)
        exact ⟨A.1,B.1,ne,(exceptional_triple A.1 B.1 ne).mpr (Or.inl ⟨A.2,B.2,(Finset.mem_filter.mp h).2⟩)⟩
      all_goals obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
      all_goals have org := (mem _ _).mp ht
      · have fEq : a=t := (congrArg Prod.fst he).symm
        have sEq : b=t⁻¹ := (congrArg Prod.snd he).symm
        subst a
        subst b
        obtain ⟨A,B,diff⟩ := valid ht (by decide)
        exact ⟨A,B,diff,(exceptional_triple A B diff).mpr (Or.inr (Or.inl ⟨org,rfl⟩))⟩
      · have fEq : a=t := (congrArg Prod.fst he).symm
        have sEq : b=t⁻¹ := (congrArg Prod.snd he).symm
        subst a
        subst b
        obtain ⟨A,B,diff⟩ := valid ht (by decide)
        exact ⟨A,B,diff,(exceptional_triple A B diff).mpr (Or.inr (Or.inr (Or.inl ⟨org,rfl⟩)))⟩
      · have fEq : a=t := (congrArg Prod.fst he).symm
        have sEq : b=t^2 := (congrArg Prod.snd he).symm
        subst a
        subst b
        have A := (valid ht (by decide)).1
        have B := (s2.mp (fourth org)).1
        have diff : t≠t^2 := by intro e;have N := congrArg orderOf e;rw [fourth org,org] at N;omega
        exact ⟨A,B,diff,(exceptional_triple A B diff).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨org,rfl⟩))))⟩
      · have fEq : a=t^2 := (congrArg Prod.fst he).symm
        have sEq : b=t := (congrArg Prod.snd he).symm
        subst a
        subst b
        have B := (valid ht (by decide)).1
        have A := (s2.mp (fourth org)).1
        have diff : t^2≠t := by intro e;have N := congrArg orderOf e;rw [fourth org,org] at N;omega
        exact ⟨A,B,diff,(exceptional_triple A B diff).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨org,rfl⟩))))⟩
  have i1 : Function.Injective (fun t : X => (t,t⁻¹)) := fun _ _ h => congrArg Prod.fst h
  have i2 : Function.Injective (fun t : X => (t,t^2)) := fun _ _ h => congrArg Prod.fst h
  have i3 : Function.Injective (fun t : X => (t^2,t)) := fun _ _ h => congrArg Prod.snd h
  rw [Eset,Finset.card_biUnion dis]
  simp only [Fin.sum_univ_succ,D,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.offDiag_card,
    Finset.card_image_of_injective _ i1,Finset.card_image_of_injective _ i2,
    Finset.card_image_of_injective _ i3,Finset.sum_empty,Finset.univ_eq_empty,add_zero]
  change _=(involutionPairs X).card+(E 3).card+3*(E 4).card
  omega


private noncomputable def badTriples (X : Type) [Group X] [Fintype X] [DecidableEq X] : Finset (Finset X) := by
  classical
  exact (Finset.univ.powersetCard 3).filter (fun A : Finset X => ¬ IsGood A 3 2)

private theorem badTriples_good (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    (badTriples X).card+goodCount X 3 2=(Fintype.card X).choose 3 := by
  classical
  let B := (Finset.univ : Finset X).powersetCard 3
  have E : B.filter (fun A => IsGood A 3 2)=((Finset.univ : Finset (Finset X)).filter (fun A => IsGood A 3 2)) := by
    ext A
    simp only [B,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and,Finset.mem_univ]
    exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
  have H := B.card_filter_add_card_filter_not (fun A => IsGood A 3 2)
  rw [E] at H
  change goodCount X 3 2 + (badTriples X).card = B.card at H
  rw [Nat.add_comm,H,Finset.card_powersetCard,Finset.card_univ]

private def rightSet {X : Type} [Group X] (x : X) (A : Finset X) := A.map (Equiv.mulRight x).toEmbedding

private theorem right_good {X : Type} [Group X] [DecidableEq X] (x : X) (A : Finset X) (m i : ℕ) :
    IsGood (rightSet x A) m i ↔ IsGood A m i := by
  have E (g : X) : shift g (rightSet x A)=(shift g A).map (Equiv.mulRight x).toEmbedding := by
    simp only [shift,rightSet,Finset.map_eq_image,Finset.image_image,Function.comp_def,Equiv.coe_toEmbedding,Equiv.coe_mulRight,mul_assoc]
  unfold IsGood
  simp only [rightSet,Finset.card_map]
  apply and_congr_right
  intro _
  apply exists_congr
  intro g
  change ((shift g (rightSet x A)) ∩ rightSet x A).card+i=m ↔ _
  rw [E,rightSet,← Finset.map_inter,Finset.card_map]
  rfl

private theorem right_tri {X : Type} [Group X] [DecidableEq X] (x a b : X) :
    rightSet x (tri a b)={x,a*x,b*x} := by simp [rightSet,tri]

private theorem normalized_triples (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    6*(badTriples X).card=Fintype.card X*(badPairs X).card := by
  classical
  let B := badTriples X
  have mark : (B.sigma (fun A => A.offDiag)).card=6*B.card := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _A ∈ B, 6 := by
        apply Finset.sum_congr rfl
        intro A h
        have sz := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
        rw [Finset.offDiag_card,sz]
      _ = _ := by simp [Nat.mul_comm]
  let funA (v : X × (X × X)) : (A : Finset X) × (X × X) :=
    ⟨rightSet v.1 (tri v.2.1 v.2.2),(v.1,v.2.1*v.1)⟩
  have bij : ((Finset.univ : Finset X) ×ˢ badPairs X).card=(B.sigma (fun A => A.offDiag)).card := by
    apply Finset.card_bij (fun v _ => funA v)
    · rintro ⟨x,a,b⟩ hv
      obtain ⟨ha,hb,ab,bad⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hv).2).2
      change a≠1 at ha
      change b≠1 at hb
      change a≠b at ab
      have ne : x≠a*x := fun e => ha (mul_right_cancel (e.symm.trans (one_mul x).symm))
      apply Finset.mem_sigma.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
        · change (rightSet x (tri a b)).card=3
          simpa [rightSet] using tri_card ha hb ab
        · exact fun g => bad ((right_good x (tri a b) 3 2).mp g)
      · apply Finset.mem_offDiag.mpr
        change x∈rightSet x (tri a b) ∧ a*x∈rightSet x (tri a b) ∧ x≠a*x
        simp [right_tri,ne]
    · rintro ⟨x,a,b⟩ hp ⟨y,c,d⟩ hq eq
      have xy : x=y := congrArg (fun v : (A : Finset X) × (X × X) => v.2.1) eq
      subst y
      have ac : a=c := mul_right_cancel (congrArg (fun v : (A : Finset X) × (X × X) => v.2.2) eq : a*x=c*x)
      subst c
      have sets : rightSet x (tri a b)=rightSet x (tri a d) := congrArg Sigma.fst eq
      rw [right_tri,right_tri] at sets
      obtain ⟨_,hb,ab,_⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      have mb : b*x ∈ ({x,a*x,d*x} : Finset X) := sets ▸ (by simp : b*x ∈ ({x,a*x,b*x} : Finset X))
      rcases Finset.mem_insert.mp mb with same|m
      · exact (hb (mul_right_cancel (same.trans (one_mul x).symm))).elim
      · rcases Finset.mem_insert.mp m with same|same
        · exact (ab (mul_right_cancel same.symm)).elim
        · have e : b=d := mul_right_cancel (Finset.mem_singleton.mp same)
          rw [e]
    · rintro ⟨A,x,y⟩ h
      obtain ⟨inB,edge⟩ := Finset.mem_sigma.mp h
      obtain ⟨xm,ym,ne⟩ := Finset.mem_offDiag.mp edge
      change x∈A at xm
      change y∈A at ym
      change x≠y at ne
      have sz : A.card=3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp inB).1).2
      have base : ({x,y}:Finset X).card=2 := Finset.card_pair ne
      obtain ⟨z,zm,out⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({x,y}:Finset X)) (t := A) (by omega)
      have zx : z≠x := fun eq => out (eq ▸ Finset.mem_insert_self ..)
      have zy : z≠y := fun eq => out (eq ▸ by simp)
      have sets : ({x,y,z}:Finset X)=A := by
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          simp only [Finset.mem_insert,Finset.mem_singleton] at hu
          rcases hu with rfl|rfl|rfl <;> assumption
        · simp [sz,ne,Ne.symm zx,Ne.symm zy]
      let a := y/x
      let b := z/x
      have ax : a*x=y := div_mul_cancel ..
      have bx : b*x=z := div_mul_cancel ..
      have ha : a≠1 := fun eq => ne (by rw [← ax,eq,one_mul])
      have hb : b≠1 := fun eq => zx (by rw [← bx,eq,one_mul])
      have ab : a≠b := fun eq => zy (by rw [← ax,← bx,eq])
      have image : rightSet x (tri a b)=A := by rw [right_tri,ax,bx,sets]
      refine ⟨(x,a,b),Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,ha,hb,ab,?_⟩
        intro good
        exact (Finset.mem_filter.mp inB).2 (image ▸ (right_good x (tri a b) 3 2).mpr good)
      · change (⟨rightSet x (tri a b),(x,a*x)⟩ : (A : Finset X) × (X × X))=⟨A,(x,y)⟩
        rw [image,ax]
  rw [← mark,← bij,Finset.card_product,Finset.card_univ]

/-- Triple subsets with no singleton intersection with any left translate, in an arbitrary finite group. -/
theorem triple_singletons (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    6*((Fintype.card X).choose 3-goodCount X 3 2) =
      Fintype.card X*((involutionPairs X).card+exactCount X 3+3*exactCount X 4) := by
  have size := badTriples_good X
  rw [show (Fintype.card X).choose 3-goodCount X 3 2=(badTriples X).card by omega,
    normalized_triples,badPairs_card]

/-- The one-loss entries and the exceptional triple entry recover a finite
abelian group once its order and the number of square roots of one are given. -/
theorem abelian_recognition {X Y : Type} [CommGroup X] [CommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (size : Fintype.card X=Fintype.card Y)
    (squares : rootCount X 2=rootCount Y 2) (single : goodCount X 3 2=goodCount Y 3 2)
    (column : ∀ m : ℕ, 3 ≤ m → goodCount X m 1=goodCount Y m 1) : Nonempty (X ≃* Y) := by
  obtain ⟨_,_,x2⟩ := low_exact X
  obtain ⟨_,_,y2⟩ := low_exact Y
  have twos : exactCount X 2=exactCount Y 2 := by omega
  have n := badTriples_good X
  rw [single,size] at n
  have yy := badTriples_good Y
  have b : (badTriples X).card=(badTriples Y).card := by omega
  have f := normalized_triples X
  rw [b,size,normalized_triples Y] at f
  have pairs := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Y)) f
  have allPairs (Z : Type) [CommGroup Z] [Fintype Z] :
      (involutionPairs Z).card = exactCount Z 2*exactCount Z 2-exactCount Z 2 := by
    classical
    have allComm (u : Z×Z) : Commute u.1 u.2 := mul_comm _ _
    simp [involutionPairs,allComm,Finset.offDiag_card,exactCount]
  rw [badPairs_card,badPairs_card,allPairs,allPairs,twos] at pairs
  have sum := three_four_sum size squares (column 3 le_rfl)
  apply recognition_from_three size squares _ column
  omega


/-- Ordered commuting-involution pairs plus the contributions of elements of order three or four. -/
private noncomputable def tripleSignature (X : Type) [Group X] [Fintype X] :=
  (involutionPairs X).card + exactCount X 3 + 3*exactCount X 4

private theorem signature_explicit (X : Type) [Group X] [Fintype X] [DecidableEq X] :
    tripleSignature X = (((Finset.univ.filter (fun a : X => orderOf a=2)).offDiag).filter (fun v => v.1*v.2=v.2*v.1)).card + (Finset.univ.filter (fun a : X => orderOf a=3)).card + 3*(Finset.univ.filter (fun a : X => orderOf a=4)).card := by
  have pairs : involutionPairs X = (((Finset.univ.filter (fun a : X => orderOf a=2)).offDiag).filter
      (fun v => v.1*v.2=v.2*v.1)) := by
    classical
    ext u
    unfold involutionPairs
    constructor <;> intro hu <;>
      obtain ⟨mem,comm⟩ := Finset.mem_filter.mp hu <;>
      obtain ⟨a,b,ne⟩ := Finset.mem_offDiag.mp mem <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp a).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp b).2⟩,ne⟩,comm⟩
  rw [tripleSignature,pairs]
  rfl

theorem same_triple_signature {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (size : Fintype.card G=Fintype.card H)
    (single : goodCount G 3 2=goodCount H 3 2) : tripleSignature G=tripleSignature H := by
  have eq := triple_singletons G
  rw [size,single,triple_singletons] at eq
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos eq.symm


private theorem no_small_order (X : Type) [Group X] [Fintype X] {k : ℕ}
    (two : 2  ≤  k) (small : k < (Fintype.card X).minFac) (x : X) : orderOf x  ≠  k := by
  rintro e
  have d := orderOf_dvd_card (x := x)
  rw [e] at d
  exact (Nat.not_le_of_gt small) (Nat.minFac_le_of_dvd two d)

private theorem short_zero (X : Type) [Group X] [Fintype X] [DecidableEq X] {m : ℕ}
    (small : m  ≤  (Fintype.card X).minFac) : shortCount X m=0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A mem
  obtain ⟨_,g,lt,loss⟩ := (Finset.mem_filter.mp mem).2
  have one : orderOf g=1 := by
    have pos := orderOf_pos g
    by_contra ne
    exact no_small_order X (by omega : 2  ≤  orderOf g) (lt.trans_le small) g rfl
  exact (order_not_dvd_of_one_loss g A loss) (one ▸ one_dvd _)

/-- Exact one-loss entry just before the least prime divisor, for least prime at least five. -/
theorem least_prime_entry (X : Type) [Group X] [Fintype X] [DecidableEq X] (m : ℕ)
    (hm : 3 ≤ m) (least : m+1=(Fintype.card X).minFac) (prime : (m+1).Prime) :
    2*m*goodCount X m 1 + Fintype.card X*(m-2)*exactCount X (m+1) =
      Fintype.card X*m*(Fintype.card X-1) := by
  classical
  let n := Fintype.card X
  let a := exactCount X (m+1)
  let b := tail X m
  let l := longCount X m
  let c := middleCount X m
  have cut : goodCount X m 1=l+c := by
    rw [counts_partition hm,short_zero X (by omega),if_pos prime,zero_add]
  have hl : 2*l=n*b := long_count (by omega)
  have hc : m*c=n*a := middle_count (by omega) prime
  have sz : b+a=n-1 := by
    have split := (Finset.univ : Finset X).card_filter_add_card_filter_not (fun x : X => m+2 ≤ orderOf x)
    have total : ((Finset.univ : Finset X).filter (fun x => ¬m+2 ≤ orderOf x)) =
        insert 1 (Finset.univ.filter (fun x : X => orderOf x=m+1)) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · intro small
        by_cases e : x=1
        · exact Or.inl e
        · right
          have pos := orderOf_pos x
          have ne := mt orderOf_eq_one_iff.mp e
          have bound := Nat.minFac_le_of_dvd (by omega : 2 ≤ orderOf x) (orderOf_dvd_card (x := x))
          omega
      · rintro (rfl|h)
        · simp
        · omega
    rw [total,Finset.card_insert_of_notMem (by simp [show m≠0 by omega]),Finset.card_univ] at split
    change b+(a+1)=n at split
    omega
  change 2*m*goodCount X m 1 + n*(m-2)*a=n*m*(n-1)
  rw [cut,← sz]
  have md : m-2+2=m := by omega
  calc
    _ = m*(2*l)+2*(m*c)+n*(m-2)*a := by ring
    _ = n*m*b+n*((m-2)+2)*a := by rw [hl,hc];ring
    _ = _ := by rw [md];ring

/-- The overlap profile determines the number of elements of the least prime order
dividing the group order, even for noncommutative groups. -/
theorem least_prime_count {X Y : Type} [Group X] [Group Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (size : Fintype.card X=Fintype.card Y)
    (squares : (Finset.univ.filter (fun g : X => g*g ≠ 1)).card =
      (Finset.univ.filter (fun h : Y => h*h ≠ 1)).card)
    (single : goodCount X 3 2=goodCount Y 3 2)
    (column : ∀ m : ℕ, 3 ≤ m → goodCount X m 1 = goodCount Y m 1) :
    exactCount X (Fintype.card X).minFac = exactCount Y (Fintype.card X).minFac := by
  classical
  let p := (Fintype.card X).minFac
  have px : p=(Fintype.card X).minFac := rfl
  have py : p=(Fintype.card Y).minFac := congrArg Nat.minFac size
  change exactCount X p=exactCount Y p
  have lowX := low_exact X
  have lowY := low_exact Y
  by_cases one : p ≤ 1
  · interval_cases p <;> omega
  by_cases two : p=2
  · rw [two]
    have split (Z : Type) [Group Z] [Fintype Z] [DecidableEq Z] :
        rootCount Z 2+(Finset.univ.filter (fun z : Z => z*z ≠ 1)).card=Fintype.card Z := by
      rw [root_filter]
      simp only [pow_two]
      exact ((Finset.univ : Finset Z).card_filter_add_card_filter_not (fun z : Z => z*z=1)).trans Finset.card_univ
    have a := split X
    have b := split Y
    omega
  by_cases three : p=3
  · rw [three]
    have simplifySig (Z : Type) [Group Z] [Fintype Z] [DecidableEq Z]
        (three : 3=(Fintype.card Z).minFac) : tripleSignature Z=exactCount Z 3 := by
      have noTwo := no_small_order Z (by decide : 2 ≤ 2) (by omega : 2<(Fintype.card Z).minFac)
      have noFour (x : Z) : orderOf x ≠ 4 := by
        intro e
        have d := orderOf_dvd_card (x := x)
        rw [e] at d
        have h := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) (dvd_trans (by decide : 2∣4) d)
        omega
      simp [tripleSignature,involutionPairs,exactCount,noTwo,noFour]
    have h := same_triple_signature size single
    simpa only [simplifySig X (three ▸ px),simplifySig Y (three ▸ py)] using h
  let m := p-1
  have hm : 3 ≤ m := by dsimp [m];omega
  have suc : m+1=p := by dsimp [m];omega
  rw [← suc]
  apply recover_given_short hm size (column m hm)
  · rw [short_zero X (by omega),short_zero Y (by omega)]
  · intro d hd
    by_cases d0 : d=0
    · subst d;omega
    by_cases d1 : d=1
    · subst d;omega
    have nx := no_small_order X (by omega : 2 ≤ d) (by omega : d<(Fintype.card X).minFac)
    have ny := no_small_order Y (by omega : 2 ≤ d) (by omega : d<(Fintype.card Y).minFac)
    simp [exactCount,nx,ny]

private theorem no_involution_pairs (X : Type) [Group X] [Fintype X]
    (atMost : exactCount X 2 ≤ 1) : (involutionPairs X).card=0 := by
  classical
  let T := Finset.univ.filter (fun x : X => orderOf x=2)
  have inc : involutionPairs X ⊆ T.offDiag := Finset.filter_subset ..
  have b := Finset.card_le_card inc
  rw [Finset.offDiag_card] at b
  change exactCount X 2 * exactCount X 2 - exactCount X 2 ≥ (involutionPairs X).card at b
  have cases : exactCount X 2=0 ∨ exactCount X 2=1 := by omega
  rcases cases with h|h <;> rw [h] at b <;> omega

/-- The translate-intersection table of a finite cyclic group recognizes it among all finite groups. -/
theorem cyclic_recognition {X Y : Type} [Group X] [Group Y] [IsCyclic Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (size : Fintype.card X=Fintype.card Y) (squares : rootCount X 2=rootCount Y 2)
    (single : goodCount X 3 2=goodCount Y 3 2)
    (column : ∀ m : ℕ, 3 ≤ m → goodCount X m 1=goodCount Y m 1) : Nonempty (X ≃* Y) := by
  classical
  obtain ⟨x0,x1,x2⟩ := low_exact X
  obtain ⟨y0,y1,y2⟩ := low_exact Y
  have low (k : ℕ) (hk : k<3) : exactCount X k=exactCount Y k := by interval_cases k <;> omega
  have boundY : rootCount Y 2 ≤ 2 := by rw [root_filter];exact IsCyclic.card_pow_eq_one_le (by decide)
  have sig := same_triple_signature size single
  rw [tripleSignature,tripleSignature,no_involution_pairs X (by omega),no_involution_pairs Y (by omega)] at sig
  have sh := short_against_cyclic (m := 3) (by decide) size low
  have entry := column 3 (by decide)
  rw [counts_partition (by decide : 3 ≤ 3),counts_partition (by decide : 3 ≤ 3)] at entry
  norm_num [sh] at entry
  have eqLong : longCount X 3=longCount Y 3 := by omega
  have xx : 2*longCount X 3=Fintype.card X*tail X 3 := long_count (by decide)
  have yy : 2*longCount Y 3=Fintype.card Y*tail Y 3 := long_count (by decide)
  rw [eqLong,size] at xx
  have tails := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Y)) (xx.symm.trans yy)
  have ax := tail_total X 3
  have ay := tail_total Y 3
  norm_num [Finset.sum_range_succ] at ax ay
  have three : exactCount X 3=exactCount Y 3 := by omega
  have all (k : ℕ) : exactCount X k=exactCount Y k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases small : k ≤ 3
      · interval_cases k <;> omega
      · have km : 3 ≤ k-1 := by omega
        have S := short_against_cyclic (m := k-1) (by omega) size (fun d hd => ih d (by omega))
        have H := recover_given_short km size (column _ km) S (fun r hr => ih r (by omega))
        rwa [show k-1+1=k by omega] at H
  obtain ⟨g,gen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Y)
  have pos : 0<exactCount Y (Nat.card Y) :=
    Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,gen⟩⟩
  rw [← all] at pos
  obtain ⟨h,mem⟩ := Finset.card_pos.mp pos
  have genX : orderOf h=Nat.card X := by
    rw [Nat.card_eq_fintype_card,size,← Nat.card_eq_fintype_card]
    exact (Finset.mem_filter.mp mem).2
  letI := isCyclic_of_orderOf_eq_card h genX
  exact ⟨mulEquivOfCyclicCardEq (by simpa [Nat.card_eq_fintype_card] using size)⟩


end GroupRecognitionProof

open OMA.S_mo_314068
namespace GroupRecognitionProof
open Finset Subgroup

/-- A group of twice odd order has a normal subgroup of index two. -/
theorem odd_kernel (G : Type) [Group G] [Fintype G] {n : ℕ} (hn : Odd n) (sz : Nat.card G=2*n) :
    ∃ K : Subgroup G, K.Normal ∧ K.index=2 ∧ Nat.card K=n := by
  classical
  let P : Sylow 2 G := Classical.arbitrary _
  have mn : (Nat.card G).minFac=2 := (Nat.minFac_eq_two_iff _).mpr (sz ▸ dvd_mul_right 2 n)
  have n0 : n≠0 := by obtain ⟨a,ha⟩ := hn;omega
  have no : ¬2∣n := by obtain ⟨a,ha⟩ := hn;omega
  have pc : Nat.card P=2 := by
    rw [P.card_eq_multiplicity,sz,Nat.factorization_mul (by decide) n0]
    simp [Nat.factorization_eq_zero_of_not_dvd no,Nat.Prime.factorization_self Nat.prime_two]
  have cy : IsCyclic P := isCyclic_of_prime_card pc
  have e := IsCyclic.isComplement' mn cy
  let K := (MonoidHom.transferSylow P (cy.normalizer_le_centralizer mn)).ker
  have co : K.IsComplement' P := e
  have ix : K.index=2 := co.symm.index_eq_card.trans pc
  have sz' := co.card_mul_card
  change Nat.card K * Nat.card P=Nat.card G at sz'
  rw [pc,sz] at sz'
  exact ⟨K,inferInstance,ix,by omega⟩

/-- When the number of involutions is exactly half the order, every element
outside the odd kernel is an involution, and the kernel is abelian. -/
theorem characterize_reflections (G : Type) [Group G] [Fintype G] [DecidableEq G] {n : ℕ} (hn : Odd n)
    (sz : Nat.card G=2*n) (invCount : (Finset.univ.filter (fun x : G => orderOf x=2)).card=n) :
    ∃ K : Subgroup G, K.Normal ∧ K.index=2 ∧ Nat.card K=n ∧
      (∀ g : G, g∉K ↔ orderOf g=2) ∧ (∀ x y : K, x*y=y*x) := by
  classical
  obtain ⟨K,hK,ix,ks⟩ := odd_kernel G hn sz
  have no : ¬2∣n := by obtain ⟨a,ha⟩ := hn;omega
  have avoid {g : G} (h : orderOf g=2) : g∉K := by
    intro hg
    have hd := orderOf_dvd_natCard (⟨g,hg⟩ : K)
    rw [← Subgroup.orderOf_coe,ks] at hd
    change orderOf g ∣ n at hd
    rw [h] at hd
    exact no hd
  let D := Finset.univ.filter (fun g : G => g ∉ K)
  have Dcard : D.card=n := by
    have eq : D=(Finset.univ.filter (fun g : G => g ∈ K))ᶜ := by ext;simp [D]
    rw [eq,Finset.card_compl]
    have kcard : (Finset.univ.filter (fun g : G => g∈K)).card = Nat.card K := by
      rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
    rw [kcard,ks,←Nat.card_eq_fintype_card,sz];omega
  have sets : Finset.univ.filter (fun g : G => orderOf g=2) = D := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,avoid (Finset.mem_filter.mp hg).2⟩
    · omega
  have rr (g : G) : g∉K ↔ orderOf g=2 := by
    have hh := Finset.ext_iff.mp sets g
    simpa only [D,Finset.mem_filter,Finset.mem_univ,true_and] using hh.symm
  refine ⟨K,hK,ix,ks,rr,?_⟩
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < D.card by rw [Dcard];obtain ⟨a,ha⟩ := hn;omega)
  have ht' : t∉K := (Finset.mem_filter.mp ht).2
  have inv_eq (g : G) (hnk : g∉K) : g⁻¹=g := inv_eq_of_mul_eq_one_left (by
    have z := pow_orderOf_eq_one g;rw [(rr g).mp hnk,pow_two] at z;exact z)
  have tx (x : K) : t*x.val*t⁻¹=x.val⁻¹ := by
    have nt : t*x.val∉K := fun mem => ht' ((K.mul_mem_cancel_right x.2).mp mem)
    have e := inv_eq _ nt
    rw [mul_inv_rev,inv_eq t ht'] at e
    calc
      _ = (x.val⁻¹*t)*t⁻¹ := by rw [e]
      _ = _ := by group
  intro x y
  apply Subtype.ext
  have h := tx (x*y)
  simp only [Subgroup.coe_mul,mul_inv_rev] at h
  have prod : t*(x.val*y.val)*t⁻¹ = (t*x.val*t⁻¹)*(t*y.val*t⁻¹) := by group
  rw [prod,tx,tx] at h
  simpa only [mul_inv_rev,inv_inv,Subgroup.coe_mul] using (congrArg Inv.inv h).symm

end GroupRecognitionProof

namespace GroupRecognitionProof
open Subgroup

private theorem reflect_conj {G : Type} [Group G] (A : Subgroup G)
    (refl : ∀ g : G, g∉A ↔ orderOf g=2) {t : G} (ht : t∉A) (a : A) :
    t*a.val*t⁻¹=a.val⁻¹ := by
  have inv_eq (g : G) (hnk : g∉A) : g⁻¹=g := inv_eq_of_mul_eq_one_left (by
    have z := pow_orderOf_eq_one g;rw [(refl g).mp hnk,pow_two] at z;exact z)
  have nt : t*a.val∉A := fun mem => ht ((A.mul_mem_cancel_right a.2).mp mem)
  have e := inv_eq _ nt
  rw [mul_inv_rev,inv_eq t ht] at e
  calc
    _ = (a.val⁻¹*t)*t⁻¹ := by rw [e]
    _ = _ := by group

private theorem reflection_complement {G : Type} [Group G] [Fintype G] (A : Subgroup G) {n : ℕ}
    (hn : Odd n) (cardA : Nat.card A=n) (sz : Nat.card G=2*n) :
    ∃ P : Subgroup G, Nat.card P=2 ∧ A.IsComplement' P := by
  have hd : 2∣Nat.card G := sz ▸ dvd_mul_right 2 n
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 2 hd
  let P := Subgroup.zpowers g
  have pc : Nat.card P=2 := (Nat.card_zpowers g).trans hg
  refine ⟨P,pc,Subgroup.isComplement'_of_coprime ?_ ?_⟩
  · rw [cardA,pc,sz,mul_comm]
  · rwa [cardA,pc,Nat.coprime_two_right]

private theorem complement_nontrivial {G : Type} [Group G] [Finite G] {A P : Subgroup G}
    (cp : A.IsComplement' P) {p : P} (hp : p≠1) : p.val∉A := by
  intro ha
  exact hp (Subtype.ext (Subgroup.disjoint_def.mp cp.disjoint ha p.2))

/-- An isomorphism of the rotation kernels extends over the two reflection cosets. -/
theorem reflection_extend {X Y : Type} [Group X] [Group Y] [Fintype X] [Fintype Y]
    (A : Subgroup X) (B : Subgroup Y) [A.Normal] [B.Normal] {n : ℕ} (hn : Odd n)
    (sx : Nat.card X=2*n) (sy : Nat.card Y=2*n) (ax : Nat.card A=n) (by' : Nat.card B=n)
    (rx : ∀ x : X, x∉A ↔ orderOf x=2) (ry : ∀ y : Y, y∉B ↔ orderOf y=2)
    (e : A ≃* B) : Nonempty (X ≃* Y) := by
  classical
  obtain ⟨P,pc,cp⟩ := reflection_complement A hn ax sx
  obtain ⟨Q,qc,cq⟩ := reflection_complement B hn by' sy
  let f : P ≃* Q := mulEquivOfPrimeCardEq pc qc
  apply Nonempty.intro
  apply (SemidirectProduct.mulEquivSubgroup cp).symm.trans
  apply MulEquiv.trans _ (SemidirectProduct.mulEquivSubgroup cq)
  apply SemidirectProduct.congr e f
  intro p
  by_cases hp : p=1
  · subst p;simp;rfl
  · have hp' : f p≠1 := by intro h;exact hp (f.injective (h.trans f.map_one.symm))
    have hx := complement_nontrivial cp hp
    have hy := complement_nontrivial cq hp'
    ext a
    have e₁ : ((A.normalizerMonoidHom).comp (Subgroup.inclusion (A.normalizer_eq_top ▸ le_top : P ≤ Subgroup.normalizer A))) p a = a⁻¹ :=
      Subtype.ext (reflect_conj A rx hx a)
    have e₂ := reflect_conj B ry hy (e a)
    change (e (((A.normalizerMonoidHom).comp (Subgroup.inclusion (A.normalizer_eq_top ▸ le_top : P ≤ Subgroup.normalizer A))) p a)).val = (f p).val * (e a).val * (f p).val⁻¹
    rw [e₁,e₂,map_inv]
    rfl

end GroupRecognitionProof

namespace GroupRecognitionProof
open Finset Subgroup OMA.S_mo_314068
open scoped IsMulCommutative
private noncomputable def kernelPart {X : Type} [Group X] (A : Subgroup X) [IsMulCommutative A] (d : ℕ) :=
  (torsion A d).map A.subtype

private theorem mem_kernelPart {X : Type} [Group X] (A : Subgroup X) [IsMulCommutative A] (d : ℕ) (x : X) :
    x∈kernelPart A d ↔ x∈A ∧ x^d=1 := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.2,congrArg Subtype.val (show a^d=1 from ha)⟩
  · rintro ⟨ha,h⟩
    refine ⟨⟨x,ha⟩,?_,rfl⟩
    change (⟨x,ha⟩:A)^d=1
    exact Subtype.ext h

private theorem kernelPart_normal {X : Type} [Group X] (A : Subgroup X) [A.Normal] [IsMulCommutative A] (d : ℕ) :
    (kernelPart A d).Normal where
  conj_mem x hx g := by
    rw [mem_kernelPart] at hx ⊢
    refine ⟨Subgroup.Normal.conj_mem (inferInstance : A.Normal) x hx.1 g,?_⟩
    change (MulAut.conj g x)^d=1
    rw [←map_pow,hx.2,map_one]

private theorem all_short_inside {X : Type} [Group X] [Fintype X] [DecidableEq X] (A : Subgroup X) [IsMulCommutative A]
    (outside : ∀ g : X, g∉A ↔ orderOf g=2) {m : ℕ} (he : Even m) (g : X) (hg : orderOf g < m)
    (F : Finset X) (sf : F.card=m) (loss : (F \ shift g F).card=1) : g∈kernelPart A (horizon (m-1)) := by
  rw [mem_kernelPart]
  refine ⟨?_,orderOf_dvd_iff_pow_eq_one.mp (divides_horizon (orderOf_pos g) (by omega))⟩
  by_contra n
  have h := order_not_dvd_of_one_loss g F loss
  rw [(outside g).mp n,sf] at h
  exact h (even_iff_two_dvd.mp he)

theorem short_reflections {X Y : Type} [Group X] [Group Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (A : Subgroup X) (B : Subgroup Y) [A.Normal] [B.Normal]
    [IsMulCommutative A] [IsMulCommutative B] {m : ℕ} (hm : 2 ≤ m) (ev : Even m) (size : Nat.card X=Nat.card Y)
    (rx : ∀ g : X, g∉A ↔ orderOf g=2) (ry : ∀ g : Y, g∉B ↔ orderOf g=2)
    (old : ∀ r : ℕ, r < m → rootCount A r=rootCount B r) : shortCount X m=shortCount Y m := by
  classical
  let d := horizon (m-1)
  have same (p : ℕ) (hp : p.Prime) (j : ℕ) : rootCount (torsion A d) (p^j)=rootCount (torsion B d) (p^j) := by
    rw [torsion_roots,torsion_roots]
    obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p^j))
    have div : p^k ∣ d := eq ▸ Nat.gcd_dvd_left d (p^j)
    have bound := horizon_bound hp div
    apply old
    rw [eq]
    omega
  obtain ⟨e⟩ := iso_of_prime_roots same
  let ix := (torsion A d).equivMapOfInjective A.subtype Subtype.val_injective
  let iy := (torsion B d).equivMapOfInjective B.subtype Subtype.val_injective
  let := kernelPart_normal A d
  let := kernelPart_normal B d
  exact short_transport_losses (kernelPart A d) (kernelPart B d) (ix.symm.trans (e.trans iy))
    (all_short_inside A rx ev) (all_short_inside B ry ev) size

end GroupRecognitionProof

namespace GroupRecognitionProof
open Finset Subgroup OMA.S_mo_314068

theorem inside_count {G : Type} [Group G] [Fintype G] [DecidableEq G] (A : Subgroup G) [Fintype A]
    (refl : ∀ x : G, x∉A ↔ orderOf x=2) {d : ℕ} (hd : d≠2) : exactCount A d=exactCount G d := by
  classical
  unfold exactCount
  apply Finset.card_bij (fun (x:A) _ => (x:G))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [Subgroup.orderOf_coe] using (Finset.mem_filter.mp hx).2⟩
  · intro a _ b _ eq;exact Subtype.ext eq
  · intro g hg
    have o := (Finset.mem_filter.mp hg).2
    have mem : g∈A := by by_contra bad;exact hd (o.symm.trans ((refl g).mp bad))
    exact ⟨⟨g,mem⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [←Subgroup.orderOf_coe]⟩,rfl⟩

theorem even_kernel_count {G : Type} [Group G] [Fintype G] {n d : ℕ} (hn : Odd n) (A : Subgroup G) [Fintype A]
    (sz : Nat.card A=n) (even : Even d) : exactCount A d=0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := (Finset.mem_filter.mp hx).2
  have dv := orderOf_dvd_natCard x
  rw [h,sz] at dv
  obtain ⟨u,hu⟩ := hn
  have bad := (even_iff_two_dvd.mp even).trans dv
  omega

theorem empty_reflection_pairs {G : Type} [Group G] [Fintype G] (A : Subgroup G)
    (ix : A.index=2) (refl : ∀ x : G, x∉A ↔ orderOf x=2) : involutionPairs G=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ h
  obtain ⟨mem,comm⟩ := Finset.mem_filter.mp h
  obtain ⟨hx,hy,ne⟩ := Finset.mem_offDiag.mp mem
  have ox := (Finset.mem_filter.mp hx).2
  have oy := (Finset.mem_filter.mp hy).2
  change orderOf x=2 at ox
  change orderOf y=2 at oy
  have nx := (refl x).mpr ox
  have ny := (refl y).mpr oy
  have inside := (Subgroup.mul_mem_iff_of_index_two ix).mpr (iff_of_false nx ny)
  have px := pow_orderOf_eq_one x
  have py := pow_orderOf_eq_one y
  rw [ox] at px;rw [oy] at py
  change Commute x y at comm
  have sq : (x*y)^2=1 := by rw [comm.mul_pow,px,py,one_mul]
  have dv := orderOf_dvd_iff_pow_eq_one.mpr sq
  rcases (Nat.dvd_prime Nat.prime_two).mp dv with id|two
  · have id' := orderOf_eq_one_iff.mp id
    have ex : x*y=x*x := id'.trans ((pow_two x) ▸ px).symm
    exact ne (mul_left_cancel ex).symm
  · exact (refl _).mpr two inside

theorem reflect_three {X Y : Type} [Group X] [Group Y] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Subgroup X) (B : Subgroup Y) [Fintype A] [Fintype B] {n : ℕ} (hn : Odd n)
    (ax : Nat.card A=n) (by' : Nat.card B=n) (ix : A.index=2) (iy : B.index=2)
    (rx : ∀ x : X, x∉A ↔ orderOf x=2) (ry : ∀ y : Y, y∉B ↔ orderOf y=2)
    (sz : Fintype.card X=Fintype.card Y) (single : goodCount X 3 2=goodCount Y 3 2) :
    exactCount X 3=exactCount Y 3 := by
  have sig := same_triple_signature sz single
  rw [tripleSignature,tripleSignature,empty_reflection_pairs A ix rx,empty_reflection_pairs B iy ry,
    ←inside_count A rx (by decide : 4≠2),←inside_count B ry (by decide : 4≠2),
    even_kernel_count hn A ax (by decide : Even 4),even_kernel_count hn B by' (by decide : Even 4)] at sig
  simpa using sig

end GroupRecognitionProof

namespace GroupRecognitionProof
open Set Finset Subgroup OMA.S_mo_314068
open scoped IsMulCommutative

/-- The number of single-departure subsets of every even size, together with
one triple entry, recovers the odd-order rotation kernel. -/
theorem reflection_recognition {X Y : Type} [Group X] [Group Y] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {n : ℕ} (hn : Odd n) (sx : Nat.card X=2*n) (sy : Nat.card Y=2*n)
    (tx : (Finset.univ.filter (fun x : X => orderOf x=2)).card=n)
    (ty : (Finset.univ.filter (fun y : Y => orderOf y=2)).card=n)
    (single : goodCount X 3 2=goodCount Y 3 2)
    (column : ∀ m : ℕ, 4 ≤ m → Even m → goodCount X m 1=goodCount Y m 1) : Nonempty (X ≃* Y) := by
  classical
  obtain ⟨A,na,ix,ax,rx,ca⟩ := characterize_reflections X hn sx tx
  obtain ⟨B,nb,iy,bx,ry,cb⟩ := characterize_reflections Y hn sy ty
  let : IsMulCommutative A := ⟨⟨ca⟩⟩
  let : IsMulCommutative B := ⟨⟨cb⟩⟩
  have sz : Fintype.card X=Fintype.card Y := by simpa only [Nat.card_eq_fintype_card] using sx.trans sy.symm
  have c₃ := reflect_three A B hn ax bx ix iy rx ry sz single
  have c₂ : exactCount X 2=exactCount Y 2 := tx.trans ty.symm
  have rot (r : ℕ) (eq : exactCount X r=exactCount Y r) : exactCount A r=exactCount B r := by
    by_cases r2 : r=2
    · subst r;rw [even_kernel_count hn A ax (by decide : Even 2),even_kernel_count hn B bx (by decide : Even 2)]
    · rw [inside_count A rx r2,inside_count B ry r2,eq]
  have all (k : ℕ) : exactCount X k=exactCount Y k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases small : k≤3
      · obtain ⟨x₀,x₁,_⟩ := low_exact X
        obtain ⟨y₀,y₁,_⟩ := low_exact Y
        interval_cases k <;> omega
      by_cases ev : Even k
      · rw [←inside_count A rx (by omega : k≠2),←inside_count B ry (by omega : k≠2),
          even_kernel_count hn A ax ev,even_kernel_count hn B bx ev]
      · let m := k-1
        have me : Even m := by
          rw [even_iff_two_dvd] at ev ⊢
          dsimp [m];omega
        have ml : 4 ≤ m := by rw [even_iff_two_dvd] at ev;dsimp [m];omega
        have mk : m+1=k := by dsimp [m];omega
        have rootEq (r : ℕ) (hr : r < m) : rootCount A r=rootCount B r := by
          rcases Nat.eq_zero_or_pos r with rfl|pos
          · rw [root_filter,root_filter];simpa using
              (show Fintype.card A=Fintype.card B by simpa only [Nat.card_eq_fintype_card] using ax.trans bx.symm)
          · rw [roots_sum A pos,roots_sum B pos]
            apply Finset.sum_congr rfl
            intro d hd
            have dr := Nat.le_of_dvd pos (Nat.dvd_of_mem_divisors hd)
            exact rot d (ih d (by omega))
        have shorts := short_reflections A B (by omega : 2 ≤ m) me (sx.trans sy.symm) rx ry rootEq
        have eq := recover_given_short (by omega : 3 ≤ m) sz (column m ml me) shorts (fun r hr => ih r (by omega))
        rwa [mk] at eq
  obtain ⟨e⟩ : Nonempty (A ≃* B) := by
    apply iso_of_prime_roots
    intro p hp j
    rw [roots_sum A (pow_pos hp.pos _),roots_sum B (pow_pos hp.pos _)]
    exact Finset.sum_congr rfl (fun d _ => rot d (all d))
  exact reflection_extend A B hn sx sy ax bx rx ry e

end GroupRecognitionProof

namespace GroupRecognitionProof
namespace PrimeCut
open Finset
variable {G : Type} [Group G] [DecidableEq G] [Fintype G]
private def cut (B C : Finset G) := (B \ C).card+(C \ B).card
private theorem cut_zero {B C : Finset G} : cut B C=0 ↔ B=C := by
  constructor
  · intro h
    unfold cut at h
    exact le_antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
  · rintro rfl;simp [cut]
private theorem cut_strip (B C L : Finset G) (a : L⊆B) (b : L⊆C) : cut (B\L) (C\L)=cut B C := by
  have h {X Y : Finset G} (hy : L⊆Y) : (X\L)\(Y\L)=X\Y := by
    ext x;simp only [mem_sdiff];by_cases z : x∈L <;> grind
  simp only [cut,h b,h a]
private theorem posimod (B C D E : Finset G) :
    cut (B\D) (C\E)+cut (D\B) (E\C) ≤ cut B C+cut D E := by
  let bit (X Y : Finset G) (x : G) := (if x∈X\Y then 1 else 0 : ℕ)+(if x∈Y\X then 1 else 0)
  have count (X Y : Finset G) : cut X Y=∑ x,bit X Y x := by
    have cards (F : Finset G) : (∑ x : G, if x∈F then 1 else 0 : ℕ)=F.card := by
      rw [sum_ite_mem];simp
    simp only [bit,cut,sum_add_distrib,cards]
  simp only [count,←sum_add_distrib]
  apply sum_le_sum;intro x _
  dsimp only [bit]
  simp only [mem_sdiff]
  by_cases a : x∈B <;> by_cases b : x∈C <;> by_cases d : x∈D <;> by_cases e : x∈E <;> simp [a,b,d,e]

private theorem sdiff_stable {g : G} {B D : Finset G} (b : shift g B=B) (d : shift g D=D) :
    shift g (B\D)=B\D := by
  change (B\D).image (g*·)=_
  rw [Finset.image_sdiff _ _ (fun _ _ h => mul_left_cancel h)]
  exact congrArg₂ (· \ ·) b d
private def right (B : Finset G) (t : G) := B.map (Equiv.mulRight t).toEmbedding
private theorem right_stable {g : G} {B : Finset G} (b : shift g B=B) (t : G) : shift g (right B t)=right B t := by
  have h : shift g (right B t)=right (shift g B) t := by
    simp only [shift,right,map_eq_image,image_image,Function.comp_def,Equiv.toEmbedding_apply]
    change B.image (fun x => g*(x*t))=B.image (fun x => (g*x)*t)
    simp only [mul_assoc]
  rw [h,b]
private theorem cut_right (B C : Finset G) (t : G) : cut (right B t) (right C t)=cut B C := by
  simp only [right,cut,←Finset.map_sdiff,card_map]

/-- The symmetric difference between two unequal unions of translation orbits
contains at least the smaller of the two orbit lengths. -/
theorem gap (g h : G) (B C : Finset G) (b : shift g B=B) (c : shift h C=C) (ne : B≠C) :
    min (orderOf g) (orderOf h) ≤ cut B C := by
  classical
  let feasible := fun (X Y : Finset G) => shift g X=X ∧ shift h Y=Y
  let S := fun d : ℕ => ∃ X Y : Finset G, feasible X Y ∧ 0<d ∧ cut X Y=d
  have exS : ∃ d,S d := ⟨cut B C,B,C,⟨b,c⟩,Nat.pos_of_ne_zero (fun z => ne (cut_zero.mp z)),rfl⟩
  let q := Nat.find exS
  obtain ⟨X,Y,fxy,qp,qxy⟩ := Nat.find_spec exS
  change 0<q at qp
  let T := fun m : ℕ => ∃ X Y : Finset G, feasible X Y ∧ cut X Y=q ∧ X.card+Y.card=m
  have exT : ∃ m,T m := ⟨_,X,Y,fxy,qxy,rfl⟩
  let m := Nat.find exT
  obtain ⟨U,V,ok,cost,sz⟩ := Nat.find_spec exT
  change U.card+V.card=m at sz
  have qmin {X Y : Finset G} (f : feasible X Y) (hp : 0<cut X Y) : q ≤ cut X Y :=
    Nat.find_min' exS ⟨X,Y,f,hp,rfl⟩
  have mmin {X Y : Finset G} (f : feasible X Y) (v : cut X Y=q) : m ≤ X.card+Y.card :=
    Nat.find_min' exT ⟨X,Y,f,v,rfl⟩
  have proper {A B X Y : Finset G} (fab : feasible A B) (dc : cut A B=q) (ds : A.card+B.card=m)
      (fx : feasible X Y) (sub : X⊆A) (sub' : Y⊆B) (pos : 0<X.card+Y.card) (lt : X.card+Y.card < m) : q<cut X Y := by
    by_cases zero : cut X Y=0
    · have eq := cut_zero.mp zero
      subst Y
      have nz : 0<X.card := by omega
      have f : feasible (A\X) (B\X) := ⟨sdiff_stable fab.1 fx.1,sdiff_stable fab.2 fx.2⟩
      have bound := mmin f ((cut_strip A B X sub sub').trans dc)
      rw [card_sdiff_of_subset sub,card_sdiff_of_subset sub'] at bound
      omega
    · have ql := qmin fx (Nat.pos_of_ne_zero zero)
      exact lt_of_le_of_ne ql (fun e => (not_le_of_gt lt) (mmin fx e.symm))
  have atom (t : G) (overlap : (U∩right U t).Nonempty ∨ (V∩right V t).Nonempty) : U=right U t ∧ V=right V t := by
    let A := right U t;let B := right V t
    have ca : A.card=U.card := card_map _
    have cb : B.card=V.card := card_map _
    have ok' : feasible A B := ⟨right_stable ok.1 t,right_stable ok.2 t⟩
    have cd : cut A B=q := (cut_right U V t).trans cost
    have ds : A.card+B.card=m := by omega
    have i₁ := card_sdiff_add_card_inter U A
    have i₂ := card_sdiff_add_card_inter V B
    have j₁ := card_sdiff_add_card_inter A U
    have j₂ := card_sdiff_add_card_inter B V
    rw [inter_comm A U] at j₁;rw [inter_comm B V] at j₂
    change (U∩A).Nonempty ∨ (V∩B).Nonempty at overlap
    have ip : 0<(U∩A).card+(V∩B).card := by rcases overlap with x|x <;> first | have := card_pos.mpr x;omega
    by_contra! bad
    have p : 0<(U\A).card+(V\B).card := by
      by_contra! z
      have a := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show (U\A).card=0 by omega))
      have b := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show (V\B).card=0 by omega))
      exact bad (eq_of_subset_of_card_le a ca.le) (eq_of_subset_of_card_le b cb.le)
    have d₁ := proper ok cost sz ⟨sdiff_stable ok.1 ok'.1,sdiff_stable ok.2 ok'.2⟩
      (show U\A ⊆ U from Finset.sdiff_subset) (show V\B ⊆ V from Finset.sdiff_subset) p (by omega)
    have d₂ := proper ok' cd ds ⟨sdiff_stable ok'.1 ok.1,sdiff_stable ok'.2 ok.2⟩
      (show A\U ⊆ A from Finset.sdiff_subset) (show B\V ⊆ B from Finset.sdiff_subset) (by omega) (by omega)
    have mod := posimod U V A B
    omega
  have dis : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro u hu hv
    have cover (x : G) : x∈right U (u⁻¹*x) ∧ x∈right V (u⁻¹*x) := by
      have aux (W : Finset G) (hw : u∈W) : x∈right W (u⁻¹*x) := by
        exact mem_map.mpr ⟨u,hw,by simp⟩
      exact ⟨aux _ hu,aux _ hv⟩
    have same : U=V := by
      ext x;obtain ⟨a,b⟩ := cover x
      constructor
      · intro hx
        exact (atom _ (.inl ⟨x,mem_inter.mpr ⟨hx,a⟩⟩)).2.symm ▸ b
      · intro hx
        exact (atom _ (.inr ⟨x,mem_inter.mpr ⟨hx,b⟩⟩)).1.symm ▸ a
    exact (Nat.ne_of_gt qp) (cost.symm.trans (cut_zero.mpr same))
  have szCut : cut U V=U.card+V.card := by simp [cut,Finset.sdiff_eq_self_iff_disjoint.mpr dis,Finset.sdiff_eq_self_iff_disjoint.mpr dis.symm]
  have low : min (orderOf g) (orderOf h) ≤ q := by
    by_cases u : 0<U.card
    · have := Nat.le_of_dvd u (stable_card g U ok.1)
      have := min_le_left (orderOf g) (orderOf h)
      omega
    · have v : 0<V.card := by omega
      have := Nat.le_of_dvd v (stable_card h V ok.2)
      have := min_le_right (orderOf g) (orderOf h)
      omega
  exact low.trans (qmin ⟨b,c⟩ (Nat.pos_of_ne_zero (fun z => ne (cut_zero.mp z))))

end PrimeCut
end GroupRecognitionProof

namespace GroupRecognitionProof
namespace PrimeCut
open Finset OMA.S_mo_314068
variable {G : Type} [Group G] [DecidableEq G] [Fintype G]

/-- A one-loss subset one short of a multiple of the orbit length has a completion by one point. -/
theorem complete_point (g : G) (A : Finset G) (loss : (A \ shift g A).card=1)
    (multiple : orderOf g ∣ A.card+1) : ∃ y ∉ A, shift g (insert y A)=insert y A := by
  classical
  obtain ⟨C,full,stable,strict,_,cardC⟩ := partial_orbit g A loss
  have dvd := stable_card g _ stable
  have total := Finset.card_sdiff_add_card_inter A C
  have tot : orderOf g ∣ (A \ C).card+((A∩C).card+1) := by rwa [←Nat.add_assoc,total]
  have lb := Nat.le_of_dvd (Nat.succ_pos _) ((Nat.dvd_add_right dvd).mp tot)
  have div := Finset.card_sdiff_add_card_inter C A
  rw [inter_comm C A] at div
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (C\A).card=1 by omega)
  have my := mem_sdiff.mp (hy ▸ mem_singleton_self y)
  have eq : insert y A=(A\C)∪C := by
    ext z
    have hz : z∈C ∧ z∉A ↔ z=y := by simpa only [←mem_sdiff,hy,mem_singleton]
    simp only [mem_insert,mem_union,mem_sdiff]
    grind
  refine ⟨y,my.2,?_⟩
  rw [eq,shift, image_union]
  exact congrArg₂ (· ∪ ·) stable full

private theorem erase_loss {g : G} {B : Finset G} (ng : g≠1) (stable : shift g B=B) {x : G} (hx : x∈B) :
    ((B.erase x) \ shift g (B.erase x)).card=1 := by
  have gx : g*x∈B := stable ▸ Finset.mem_image_of_mem (g*·) hx
  have diff : g*x≠x := fun h => ng (mul_right_cancel (h.trans (one_mul x).symm))
  have translated : shift g (B.erase x)=B.erase (g*x) := by
    rw [erase_eq,shift,image_sdiff _ _ (fun _ _ h => mul_left_cancel h),image_singleton,erase_eq]
    exact congrArg (· \ {g*x}) stable
  rw [translated]
  have eq : B.erase x \ B.erase (g*x)={g*x} := by
    ext z
    simp only [mem_sdiff,mem_erase,mem_singleton]
    grind
  simp [eq]

private theorem erase_distance {B C : Finset G} {x y : G} (eq : B.erase x=C.erase y) :
    cut B C≤2 := by
  have bound {P Q : Finset G} {a b : G} (e : P.erase a=Q.erase b) : (P\Q).card≤1 := by
    have sub : P\Q ⊆ {a} := by
      intro z hz
      obtain ⟨hp,hq⟩ := mem_sdiff.mp hz
      by_contra ne
      have m : z∈P.erase a := mem_erase.mpr ⟨fun t => ne (mem_singleton.mpr t),hp⟩
      exact hq (mem_of_mem_erase (e ▸ m))
    simpa using card_le_card sub
  exact Nat.add_le_add (bound eq) (bound eq.symm)

/-- Subsets fixed by at least one nonidentity left translation. -/
private noncomputable def periodicSets (G : Type) [Group G] [DecidableEq G] [Fintype G] (k : ℕ) : Finset (Finset G) := by
  classical
  exact univ.filter (fun B => B.card=k ∧ ∃ g : G, g≠1 ∧ shift g B=B)

/-- At a multiple of every element order in an odd-order group, each good subset
one point below that size comes from deleting a unique point from a unique periodic subset. -/
theorem deletion_count (k : ℕ) (hk : 0<k) (orders : ∀ g : G, g≠1 → 3≤orderOf g)
    (multiple : ∀ g : G, orderOf g ∣ k) :
    goodCount G (k-1) 1 = k*(periodicSets G k).card := by
  classical
  let S := periodicSets G k
  let F := (univ : Finset (Finset G)).filter (fun A => IsGood A (k-1) 1)
  let P := S.sigma (fun B => B)
  have inS {B : Finset G} : B∈S ↔ B.card=k ∧ ∃ g : G, g≠1 ∧ shift g B=B := by simp [S,periodicSets]
  have bij : P.card=F.card := by
    apply Finset.card_bij (fun (t : Σ _ : Finset G, G) _ => t.1.erase t.2)
    · rintro ⟨B,x⟩ ht
      obtain ⟨bs,hx⟩ := mem_sigma.mp ht
      obtain ⟨sz,g,ng,stable⟩ := inS.mp bs
      have card := card_erase_of_mem hx
      have h := (loss_iff g _).mpr (erase_loss ng stable hx)
      exact mem_filter.mpr ⟨mem_univ _,card.trans (by rw [sz]),by exact ⟨g,h.trans (card.trans (by rw [sz]))⟩⟩
    · rintro ⟨B,x⟩ hbx ⟨C,y⟩ hcy eq
      obtain ⟨bs,hx⟩ := mem_sigma.mp hbx
      obtain ⟨cs,hy⟩ := mem_sigma.mp hcy
      obtain ⟨_,g,ng,gs⟩ := inS.mp bs
      obtain ⟨_,h,nh,hs⟩ := inS.mp cs
      change B.erase x=C.erase y at eq
      have same : B=C := by
        by_contra ne
        have lb := gap g h B C gs hs ne
        have ub := erase_distance eq
        have a := orders g ng
        have b := orders h nh
        omega
      subst C
      have xy : x=y := by
        by_contra ne
        have m : x∈B.erase y := mem_erase.mpr ⟨ne,hx⟩
        rw [←eq] at m
        exact notMem_erase _ _ m
      subst y
      rfl
    · intro A ha
      obtain ⟨sz,g,hit⟩ := (mem_filter.mp ha).2
      have loss := (loss_iff g A).mp (hit.trans sz.symm)
      have ng : g≠1 := by
        rintro rfl
        simp [shift] at loss
      have div : orderOf g ∣ A.card+1 := by rw [sz,show k-1+1=k by omega];exact multiple g
      obtain ⟨x,hx,stable⟩ := complete_point g A loss div
      have b : insert x A∈S := inS.mpr ⟨by rw [card_insert_of_notMem hx,sz];omega,g,ng,stable⟩
      exact ⟨⟨insert x A,x⟩,mem_sigma.mpr ⟨b,mem_insert_self _ _⟩,Finset.erase_insert hx⟩
  have sum : P.card=S.card*k := by
    rw [show P.card=∑ B∈S,B.card from card_sigma _ _]
    calc
      _ = ∑ _B∈S,k := Finset.sum_congr rfl (fun _ h => (inS.mp h).1)
      _ = _ := by simp
  exact bij.symm.trans (sum.trans (Nat.mul_comm _ _))
end PrimeCut
end GroupRecognitionProof

namespace GroupRecognitionProof.PrimeCut
open OMA.S_mo_314068

private def SamePeriodicCounts (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] :=
  ∀ k : ℕ, 2≤k → (∀ g : G, g≠1 → 3≤orderOf g) → (∀ h : H, h≠1 → 3≤orderOf h) →
    (∀ g : G, orderOf g ∣ k) → (∀ h : H, orderOf h ∣ k) →
    (periodicSets G k).card=(periodicSets H k).card

theorem periodic_counts_of_profile {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H]
    (profile : ∀ m i : ℕ, 1 ≤ m → i ≤ m → goodCount G m i=goodCount H m i) : SamePeriodicCounts G H := by
  intro k hk g h dg dh
  have row := profile (k-1) 1 (by omega) (by omega)
  rw [deletion_count k (by omega) g dg,deletion_count k (by omega) h dh] at row
  exact Nat.eq_of_mul_eq_mul_left (by omega) row

end GroupRecognitionProof.PrimeCut

namespace GroupRecognitionProof.PrimeCut
open Finset
open scoped Classical
variable {G : Type} [Group G] [DecidableEq G] [Fintype G]

private def stab (B : Finset G) : Subgroup G where
  carrier := {g | shift g B=B}
  one_mem' := by change shift 1 B=B;simp only [shift,one_mul,image_id']
  mul_mem' := by
    intro g h gh hh
    change shift (g*h) B=B
    have eq : shift (g*h) B=shift g (shift h B) := by simp only [shift,image_image,Function.comp_def,mul_assoc]
    rw [eq,show shift h B=B from hh,show shift g B=B from gh]
  inv_mem' := by
    intro g hg
    change shift g⁻¹ B=B
    have eq : shift g⁻¹ (shift g B)=B := by simp only [shift,image_image,Function.comp_def,inv_mul_cancel_left,image_id']
    rwa [show shift g B=B from hg] at eq

private def qmap (K : Subgroup G) (x : G) : G ⧸ K := QuotientGroup.mk x⁻¹

private noncomputable def box (K : Subgroup G) (T : Finset (G ⧸ K)) : Finset G := by
  classical
  exact univ.filter (fun x => qmap K x∈T)

private theorem mem_box {K : Subgroup G} {T : Finset (G ⧸ K)} {x : G} :
    x∈box K T ↔ qmap K x∈T := by classical simp [box]

private theorem box_card (K : Subgroup G) (T : Finset (G ⧸ K)) : (box K T).card=Nat.card K*T.card := by
  classical
  let e : ↥(box K T) ≃ ↥(QuotientGroup.mk ⁻¹' (↑T : Set (G ⧸ K))) :=
    { toFun := fun x => ⟨x.val⁻¹,mem_box.mp x.2⟩
      invFun := fun x => ⟨x.val⁻¹,mem_box.mpr (by change QuotientGroup.mk (x.val⁻¹)⁻¹ ∈ T; rw [inv_inv];exact x.2)⟩
      left_inv := fun x => Subtype.ext (inv_inv _)
      right_inv := fun x => Subtype.ext (inv_inv _) }
  have eq := Nat.card_congr (e.trans (QuotientGroup.preimageMkEquivSubgroupProdSet K T))
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe,SetLike.coe_sort_coe] using eq

private theorem box_stable (K : Subgroup G) (T : Finset (G ⧸ K)) : K ≤ stab (box K T) := by
  intro g hg
  change shift g _=_
  apply eq_of_subset_of_card_le _ (shift_size _ _).ge
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  apply mem_box.mpr
  simpa only [qmap,mul_inv_rev,QuotientGroup.mk_mul_of_mem _ (K.inv_mem hg)] using mem_box.mp hy

private theorem box_image (K : Subgroup G) (B : Finset G) (fixed : K ≤ stab B) :
    box K (B.image (qmap K))=B := by
  classical
  ext x
  rw [mem_box]
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := mem_image.mp hx
    have h : x*y⁻¹∈K := by
      have a := QuotientGroup.eq.mp eq.symm
      simpa [qmap] using a
    have eqB : shift (x*y⁻¹) B=B := fixed h
    have m := Finset.mem_image_of_mem (fun z => (x*y⁻¹)*z) hy
    change (x*y⁻¹)*y∈shift (x*y⁻¹) B at m
    simpa [eqB] using m
  · exact mem_image_of_mem _

private theorem image_box (K : Subgroup G) (T : Finset (G ⧸ K)) :
    (box K T).image (qmap K)=T := by
  classical
  ext q
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_box.mp hx
  · intro h
    have eq : qmap K q.out⁻¹=q := by simp [qmap,QuotientGroup.out_eq']
    exact mem_image.mpr ⟨q.out⁻¹,mem_box.mpr (by rw [eq];exact h),eq⟩

theorem stabilizer_dvd_size (B : Finset G) : Nat.card (stab B) ∣ B.card := by
  classical
  have eq := box_card (stab B) (B.image (qmap (stab B)))
  rw [box_image (stab B) B le_rfl] at eq
  exact ⟨_,eq⟩

private noncomputable def fixedSets (K : Subgroup G) (k : ℕ) : Finset (Finset G) := by
  classical exact univ.filter (fun B => B.card=k ∧ K ≤ stab B)

/-- The size-k unions of orbits of a subgroup are counted by choosing cosets. -/
theorem fixedSets_card (K : Subgroup G) (r : ℕ) :
    (fixedSets K (Nat.card K*r)).card = (Nat.card (G ⧸ K)).choose r := by
  classical
  rw [Nat.card_eq_fintype_card (α := G ⧸ K),←Finset.card_univ (α := G ⧸ K),←card_powersetCard]
  apply Finset.card_bij (fun B _ => B.image (qmap K))
  · intro B hB
    obtain ⟨sz,stable⟩ := (mem_filter.mp hB).2
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    have h := box_card K (B.image (qmap K))
    rw [box_image K B stable,sz] at h
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h).symm
  · intro B hB C hC e
    exact (box_image K B (mem_filter.mp hB).2.2).symm.trans
      ((congrArg (box K) e).trans (box_image K C (mem_filter.mp hC).2.2))
  · intro T hT
    refine ⟨box K T,mem_filter.mpr ⟨mem_univ _,?_,box_stable K T⟩,image_box K T⟩
    rw [box_card,(mem_powersetCard.mp hT).2]

private noncomputable def largeBlocks (G : Type) [Group G] [DecidableEq G] [Fintype G] (k : ℕ) :=
  ((univ : Finset G).powersetCard k).filter (fun B => Nat.card (stab B)=k)

/-- Double counting nonidentity stabilizers at size p² detects the subsets
whose translation stabilizer has the full order p². -/
theorem square_count {p : ℕ} (prime : p.Prime) (exponent : ∀ g : G, g≠1 → orderOf g=p) :
    (Fintype.card G-1)*((Fintype.card G/p).choose p) =
      (periodicSets G (p^2)).card*(p-1)+(largeBlocks G (p^2)).card*(p^2-p) := by
  classical
  let E := (univ : Finset G).erase 1
  let S := (univ : Finset G).powersetCard (p^2)
  let rel := fun (g : G) (B : Finset G) => g∈stab B
  have above {g : G} (hg : g∈E) : (S.bipartiteAbove rel g).card=(Fintype.card G/p).choose p := by
    let K := Subgroup.zpowers g
    have ord := exponent g (mem_erase.mp hg).1
    have cardK : Nat.card K=p := by rw [Nat.card_eq_fintype_card];exact (Fintype.card_zpowers.trans ord)
    have quot := K.card_eq_card_quotient_mul_card_subgroup
    rw [cardK,Nat.card_eq_fintype_card (α := G)] at quot
    have q : Fintype.card G/p=Nat.card (G ⧸ K) := by rw [quot,Nat.mul_div_cancel _ prime.pos]
    have eq : S.bipartiteAbove rel g=fixedSets K (Nat.card K*p) := by
      ext B
      simp only [mem_bipartiteAbove,S,mem_powersetCard,subset_univ,true_and,fixedSets,mem_filter,mem_univ,
        rel,K,Subgroup.zpowers_le,cardK,pow_two]
    rw [eq,q,fixedSets_card]
  have below (B : Finset G) : (E.bipartiteBelow rel B).card=Nat.card (stab B)-1 := by
    have eq : E.bipartiteBelow rel B=((stab B : Set G).toFinset).erase 1 := by
      ext g;simp [E,rel,Finset.bipartiteBelow]
    rw [eq,card_erase_of_mem (by simpa using (stab B).one_mem),Set.toFinset_card,←Nat.card_eq_fintype_card]
    rfl
  have active {B : Finset G} (bs : B∈S) : B∈periodicSets G (p^2) ↔ 1<Nat.card (stab B) := by
    have sz := (mem_powersetCard.mp bs).2
    have w := below B
    rw [periodicSets,mem_filter]
    simp only [mem_univ,true_and,sz]
    constructor
    · rintro ⟨g,ng,st⟩
      have pos := card_pos.mpr (show (E.bipartiteBelow rel B).Nonempty from ⟨g,mem_filter.mpr ⟨mem_erase.mpr ⟨ng,mem_univ _⟩,st⟩⟩)
      omega
    · intro h
      obtain ⟨g,hg⟩ := card_pos.mp (show 0<(E.bipartiteBelow rel B).card by omega)
      exact ⟨g,(mem_erase.mp (mem_filter.mp hg).1).1,(mem_filter.mp hg).2⟩
  have weights (B : Finset G) (bs : B∈S) : (E.bipartiteBelow rel B).card =
      (if B∈periodicSets G (p^2) then p-1 else 0)+(if B∈largeBlocks G (p^2) then p^2-p else 0) := by
    rw [below]
    have big : B∈largeBlocks G (p^2) ↔ Nat.card (stab B)=p^2 := by simp only [largeBlocks,mem_filter,show B∈univ.powersetCard (p^2) from bs,true_and]
    simp only [big,active bs]
    have d := stabilizer_dvd_size B
    rw [(mem_powersetCard.mp bs).2] at d
    obtain ⟨n,hn,eq⟩ := (Nat.dvd_prime_pow prime).mp d
    have p1 := prime.one_lt
    have sq : p<p^2 := by nlinarith
    interval_cases n
    · simp only [pow_zero] at eq
      simp only [eq,lt_irrefl,if_false,show 1≠p^2 by omega,Nat.sub_self,Nat.zero_add]
    · simp only [pow_one] at eq
      simp only [eq,p1,if_pos,show p≠p^2 by omega,if_false,Nat.add_zero]
    · simp only [eq,show 1<p^2 by omega,if_pos]
      omega
  have total := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel (s := E) (t := S)
  have left := sum_congr (s₁ := E) rfl (fun g hg => above hg)
  rw [left] at total
  have cardE : E.card=Fintype.card G-1 := by simp [E]
  simp only [sum_const,smul_eq_mul,cardE] at total
  rw [total,Finset.sum_congr rfl (fun B hb => weights B hb),sum_add_distrib]
  have count (T : Finset (Finset G)) (sub : T ⊆ S) (n : ℕ) :
      (∑ B∈S,if B∈T then n else 0)=T.card*n := by
    rw [sum_ite_mem,inter_eq_right.mpr sub]
    simp
  rw [count _ (fun B h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2.1⟩),
      count (largeBlocks G (p^2)) (fun B h => (mem_filter.mp h).1)]

private noncomputable def coset (K : Subgroup G) (x : G) := (K : Set G).toFinset.map (Equiv.mulRight x).toEmbedding
private theorem coset_card (K : Subgroup G) (x : G) : (coset K x).card=Nat.card K := by
  rw [coset,Finset.card_map,Set.toFinset_card,←Nat.card_eq_fintype_card]
  rfl
private theorem coset_self (K : Subgroup G) (x : G) : x∈coset K x := by
  exact mem_map.mpr ⟨1,Set.mem_toFinset.mpr K.one_mem,by simp⟩
private theorem coset_mem (K : Subgroup G) (x y : G) : y∈coset K x ↔ y*x⁻¹∈K := by
  constructor
  · intro h
    obtain ⟨k,hk,eq⟩ := mem_map.mp h
    change k*x=y at eq
    simpa [←eq] using Set.mem_toFinset.mp hk
  · intro h
    exact mem_map.mpr ⟨y*x⁻¹,Set.mem_toFinset.mpr h,by simp⟩

private theorem coset_stab (K : Subgroup G) (x : G) : stab (coset K x)=K := by
  ext g
  constructor
  · intro hg
    have eq : shift g (coset K x)=coset K x := hg
    have m : g*x∈shift g (coset K x) := mem_image_of_mem _ (coset_self K x)
    rw [eq] at m
    simpa using (coset_mem K x (g*x)).mp m
  · intro hg
    change shift g _=_
    apply eq_of_subset_of_card_le _ (shift_size _ _).ge
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    apply (coset_mem _ _ _).mpr
    rw [mul_assoc]
    exact K.mul_mem hg ((coset_mem _ _ _).mp hy)

private theorem coset_of_block {B : Finset G} {x : G} (hx : x∈B) (full : Nat.card (stab B)=B.card) :
    coset (stab B) x=B := by
  apply eq_of_subset_of_card_le _ (by rw [coset_card,full])
  intro z hz
  obtain ⟨g,hg,rfl⟩ := mem_map.mp hz
  have eq : shift g B=B := (show g∈stab B from Set.mem_toFinset.mp hg)
  exact eq ▸ Finset.mem_image_of_mem (g*·) hx

private noncomputable def planes (G : Type) [Group G] [Fintype G] (k : ℕ) : Finset (Subgroup G) :=
  univ.filter (fun K => Nat.card K=k)

/-- Marking a point on a coset identifies its subgroup and its translate. -/
theorem largeBlocks_count (k : ℕ) :
    (largeBlocks G k).card*k=(planes G k).card*Fintype.card G := by
  classical
  let S := largeBlocks G k
  let P := S.sigma (fun B => B)
  have memS {B : Finset G} : B∈S ↔ B.card=k ∧ Nat.card (stab B)=k := by simp [S,largeBlocks]
  have ij : P.card=((planes G k) ×ˢ (univ : Finset G)).card := by
    apply Finset.card_bij (fun (t : Σ _ : Finset G,G) _ => (stab t.1,t.2))
    · rintro ⟨B,x⟩ h
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(memS.mp (mem_sigma.mp h).1).2⟩,mem_univ _⟩
    · rintro ⟨B,x⟩ hb ⟨C,y⟩ hc eq
      have e : stab B=stab C := congrArg Prod.fst eq
      have xy : x=y := congrArg Prod.snd eq
      subst y
      obtain ⟨b,xB⟩ := mem_sigma.mp hb
      obtain ⟨c,xC⟩ := mem_sigma.mp hc
      have cb := memS.mp b
      have cc := memS.mp c
      have eqB := coset_of_block xB (cb.2.trans cb.1.symm)
      have eqC := coset_of_block xC (cc.2.trans cc.1.symm)
      rw [e,eqC] at eqB
      cases eqB
      rfl
    · rintro ⟨K,x⟩ h
      have sz := (mem_filter.mp (mem_product.mp h).1).2
      have b : coset K x∈S := memS.mpr ⟨(coset_card K x).trans sz,by rw [coset_stab];exact sz⟩
      exact ⟨⟨coset K x,x⟩,mem_sigma.mpr ⟨b,coset_self K x⟩,Prod.ext (coset_stab _ _) rfl⟩
  have size : P.card=S.card*k := by
    rw [show P.card=∑ B∈S,B.card from card_sigma _ _]
    calc
      _ = ∑ _B∈S,k := sum_congr rfl (fun _ hb => (memS.mp hb).1)
      _ = _ := by simp
  simpa only [card_product,card_univ] using size.symm.trans ij

/-- Among groups of exponent p for an odd prime p, the single entry at
(p²−1,1) and the group order determine the number of subgroups of order p². -/
theorem plane_count_of_entry {H : Type} [Group H] [DecidableEq H] [Fintype H]
    {p : ℕ} (prime : p.Prime) (odd : 3≤p) (g : ∀ x : G, x≠1 → orderOf x=p)
    (h : ∀ y : H, y≠1 → orderOf y=p) (sz : Fintype.card G=Fintype.card H)
    (entry : OMA.S_mo_314068.goodCount G (p^2-1) 1=OMA.S_mo_314068.goodCount H (p^2-1) 1) :
    (planes G (p^2)).card=(planes H (p^2)).card := by
  classical
  have div (X : Type) [Group X] (e : ∀ x : X, x≠1 → orderOf x=p) (x : X) : orderOf x ∣ p^2 := by
    by_cases z : x=1
    · simp [z]
    · rw [e x z,pow_two];exact dvd_mul_right _ _
  have pos : 0<p^2 := pow_pos prime.pos _
  rw [deletion_count _ pos (fun x nx => (g x nx) ▸ odd) (div G g),
      deletion_count _ pos (fun y ny => (h y ny) ▸ odd) (div H h)] at entry
  have active := Nat.eq_of_mul_eq_mul_left pos entry
  have a := square_count prime g
  have b := square_count prime h
  rw [sz,active,b] at a
  have big := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (show p<p^2 by nlinarith [prime.one_lt]))
    (Nat.add_left_cancel a)
  have aa := largeBlocks_count (G := G) (p^2)
  have bb := largeBlocks_count (G := H) (p^2)
  rw [←big,bb,sz] at aa
  exact (Nat.eq_of_mul_eq_mul_right Fintype.card_pos aa).symm
end GroupRecognitionProof.PrimeCut

namespace GroupRecognitionProof.PrimeCut
open Finset
open scoped Classical Pointwise
variable {G : Type} [Group G] [DecidableEq G] [Fintype G]

private noncomputable def indPairs (K : Subgroup G) : Finset (G × G) :=
  (K : Set G).toFinset.erase 1 |>.biUnion (fun a =>
    ((K : Set G).toFinset \ (Subgroup.zpowers a : Set G).toFinset).image (Prod.mk a))
private theorem in_indPairs {K : Subgroup G} {a b : G} :
    (a,b)∈indPairs K ↔ a∈K ∧ a≠1 ∧ b∈K ∧ b∉Subgroup.zpowers a := by
  simp [indPairs,and_comm,and_left_comm,and_assoc]
private theorem indPairs_card {p : ℕ} (exp : ∀ x : G, x≠1 → orderOf x=p) (K : Subgroup G) :
    (indPairs K).card=(Nat.card K-1)*(Nat.card K-p) := by
  classical
  let T := (K : Set G).toFinset
  have cT : T.card=Nat.card K := by rw [Set.toFinset_card,←Nat.card_eq_fintype_card];rfl
  have sz (a : G) (ha : a∈T.erase 1) :
      ((T \ (Subgroup.zpowers a : Set G).toFinset).image (Prod.mk a)).card=Nat.card K-p := by
    rw [card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq),card_sdiff_of_subset]
    · rw [cT,Set.toFinset_card]
      congr 1
      exact (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_zpowers.trans (exp a (mem_erase.mp ha).1))
    · intro x hx
      exact Set.mem_toFinset.mpr ((Subgroup.zpowers_le.mpr (Set.mem_toFinset.mp (mem_erase.mp ha).2)) (Set.mem_toFinset.mp hx))
  unfold indPairs
  rw [card_biUnion]
  · rw [sum_congr rfl sz,sum_const,smul_eq_mul]
    change (T.erase 1).card*_ = _
    rw [card_erase_of_mem (Set.mem_toFinset.mpr K.one_mem),cT]
  · intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    rintro z hz h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨y,_,e⟩ := mem_image.mp h
    exact ne (congrArg Prod.fst e.symm)

private def spanPair (a b : G) := Subgroup.zpowers a ⊔ Subgroup.zpowers b
private theorem span_le {a b : G} {K : Subgroup G} (ha : a∈K) (hb : b∈K) : spanPair a b ≤ K :=
  sup_le (Subgroup.zpowers_le.mpr ha) (Subgroup.zpowers_le.mpr hb)

private theorem product_lower {p : ℕ} (exp : ∀ x : G, x≠1 → orderOf x=p)
    {a b : G} (ha : a≠1) (hb : b∉Subgroup.zpowers a) : p^2≤Nat.card (spanPair a b) := by
  classical
  have nb : b≠1 := fun eq => hb (eq ▸ (Subgroup.zpowers a).one_mem)
  have size {x : G} (ne : x≠1) : Nat.card (Subgroup.zpowers x)=p := by
    rw [Nat.card_eq_fintype_card,Fintype.card_zpowers,exp _ ne]
  have dis : Disjoint (Subgroup.zpowers a) (Subgroup.zpowers b) := by
    apply Subgroup.disjoint_def.mpr
    intro x xa xb
    by_contra nx
    have eqA := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr xa) ((size ha).trans (size nx).symm).le
    have eqB := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr xb) ((size nb).trans (size nx).symm).le
    exact hb ((eqA.symm.trans eqB).symm ▸ Subgroup.mem_zpowers b)
  let f : (Subgroup.zpowers a) × (Subgroup.zpowers b) → spanPair a b := fun v =>
    ⟨v.1.val*v.2.val,(spanPair a b).mul_mem ((show Subgroup.zpowers a ≤ spanPair a b from le_sup_left) v.1.2) ((show Subgroup.zpowers b ≤ spanPair a b from le_sup_right) v.2.2)⟩
  have lim := Nat.card_le_card_of_injective f (fun _ _ eq => Subgroup.mul_injective_of_disjoint dis (congrArg Subtype.val eq))
  rwa [Nat.card_prod,size ha,size nb,←pow_two] at lim

private theorem commuting_span {p : ℕ} (exp : ∀ x : G, x≠1 → orderOf x=p)
    {a b : G} (comm : Commute a b) (ha : a≠1) (hb : b∉Subgroup.zpowers a) :
    Nat.card (spanPair a b)=p^2 := by
  classical
  have norm : Subgroup.zpowers a ≤ Subgroup.normalizer (Subgroup.zpowers b) := by
    apply Subgroup.zpowers_le.mpr
    apply Subgroup.centralizer_le_normalizer
    apply Subgroup.mem_centralizer_iff.mpr
    rintro z ⟨n,rfl⟩
    exact (comm.zpow_right n).eq.symm
  have nb : b≠1 := fun eq => hb (eq ▸ (Subgroup.zpowers a).one_mem)
  apply le_antisymm _ (product_lower exp ha hb)
  let f : (Subgroup.zpowers a) × (Subgroup.zpowers b) → spanPair a b := fun v =>
    ⟨v.1.val*v.2.val,(spanPair a b).mul_mem ((show Subgroup.zpowers a ≤ spanPair a b from le_sup_left) v.1.2) ((show Subgroup.zpowers b ≤ spanPair a b from le_sup_right) v.2.2)⟩
  have sur : Function.Surjective f := by
    intro z
    have hz := z.2
    change z.val ∈ (↑(Subgroup.zpowers a ⊔ Subgroup.zpowers b) : Set G) at hz
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ norm] at hz
    obtain ⟨x,hx,y,hy,eq⟩ := hz
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext eq⟩
  have le := Nat.card_le_card_of_surjective f sur
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Subgroup.zpowers a),Nat.card_eq_fintype_card (α := Subgroup.zpowers b),
    Fintype.card_zpowers,Fintype.card_zpowers,exp a ha,exp b nb,←pow_two] at le
  exact le

private noncomputable def covered (G : Type) [Group G] [DecidableEq G] [Fintype G] (p : ℕ) :=
  (planes G (p^2)).biUnion indPairs

private theorem covered_card {p : ℕ} (exp : ∀ x : G, x≠1 → orderOf x=p) :
    (covered G p).card=(planes G (p^2)).card*((p^2-1)*(p^2-p)) := by
  classical
  rw [covered,card_biUnion]
  · calc
      _ = ∑ _K∈planes G (p^2),(p^2-1)*(p^2-p) := by
        apply sum_congr rfl
        intro K hK
        rw [indPairs_card exp,(mem_filter.mp hK).2]
      _ = _ := by simp
  · intro K hK L hL ne
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ hk hl
    obtain ⟨aK,ha,bK,hb⟩ := in_indPairs.mp hk
    obtain ⟨aL,_,bL,_⟩ := in_indPairs.mp hl
    have lo := product_lower exp ha hb
    have ek := Subgroup.eq_of_le_of_card_ge (span_le aK bK) (((mem_filter.mp hK).2).le.trans lo)
    have el := Subgroup.eq_of_le_of_card_ge (span_le aL bL) (((mem_filter.mp hL).2).le.trans lo)
    exact ne (ek.symm.trans el)

private theorem covered_subset (p : ℕ) : covered G p ⊆ indPairs ⊤ := by
  rintro ⟨a,b⟩ h
  obtain ⟨K,_,h⟩ := mem_biUnion.mp h
  obtain ⟨_,ha,_,hb⟩ := in_indPairs.mp h
  exact in_indPairs.mpr ⟨Subgroup.mem_top _,ha,Subgroup.mem_top _,hb⟩

private theorem covered_iff {p : ℕ} (prime : p.Prime) (exp : ∀ x : G, x≠1 → orderOf x=p) (a b : G) :
    (a,b)∈covered G p ↔ (a,b)∈indPairs ⊤ ∧ Commute a b := by
  constructor
  · intro m
    obtain ⟨K,hK,mc⟩ := mem_biUnion.mp m
    obtain ⟨aK,_,bK,_⟩ := in_indPairs.mp mc
    letI : Fact p.Prime := ⟨prime⟩
    have ab := (IsPGroup.isMulCommutative_of_card_eq_prime_sq ((mem_filter.mp hK).2 : Nat.card K=p^2)).is_comm.comm (⟨a,aK⟩ : K) ⟨b,bK⟩
    exact ⟨covered_subset p m,congrArg Subtype.val ab⟩
  · rintro ⟨m,comm⟩
    obtain ⟨_,ha,_,hb⟩ := in_indPairs.mp m
    refine mem_biUnion.mpr ⟨spanPair a b,mem_filter.mpr ⟨mem_univ _,commuting_span exp comm ha hb⟩,?_⟩
    exact in_indPairs.mpr ⟨(show Subgroup.zpowers a ≤ spanPair a b from le_sup_left) (Subgroup.mem_zpowers a),ha,
      (show Subgroup.zpowers b ≤ spanPair a b from le_sup_right) (Subgroup.mem_zpowers b),hb⟩

/-- Every noncommuting pair is independent, and an independent pair commutes exactly when it
lies in a subgroup of order p². -/
theorem noncommuting_count {p : ℕ} (prime : p.Prime) (exp : ∀ x : G, x≠1 → orderOf x=p) :
    (univ.filter (fun v : G × G => v.1*v.2≠v.2*v.1)).card =
      (Fintype.card G-1)*(Fintype.card G-p)-(planes G (p^2)).card*((p^2-1)*(p^2-p)) := by
  classical
  have eq : (univ.filter (fun v : G × G => v.1*v.2≠v.2*v.1))=indPairs ⊤ \ covered G p := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_univ,true_and,mem_sdiff,covered_iff prime exp,in_indPairs,
      Subgroup.mem_top,Commute,SemiconjBy]
    constructor
    · intro ne
      have na : a≠1 := fun h => ne (by simp [h])
      have nb : b∉Subgroup.zpowers a := by
        rintro ⟨n,rfl⟩
        exact ne (Commute.self_zpow a n).eq
      tauto
    · tauto
  rw [eq,card_sdiff_of_subset (covered_subset _),covered_card exp,indPairs_card exp,Subgroup.card_top,Nat.card_eq_fintype_card]

theorem noncommuting_count_of_entry {H : Type} [Group H] [DecidableEq H] [Fintype H]
    {p : ℕ} (prime : p.Prime) (odd : 3≤p) (g : ∀ x : G, x≠1 → orderOf x=p)
    (h : ∀ y : H, y≠1 → orderOf y=p) (sz : Fintype.card G=Fintype.card H)
    (entry : OMA.S_mo_314068.goodCount G (p^2-1) 1=OMA.S_mo_314068.goodCount H (p^2-1) 1) :
    (univ.filter (fun v : G × G => v.1*v.2≠v.2*v.1)).card=(univ.filter (fun v : H × H => v.1*v.2≠v.2*v.1)).card := by
  rw [noncommuting_count prime g,noncommuting_count prime h,sz,plane_count_of_entry prime odd g h sz entry]

theorem comm_of_plane_count {H : Type} [Group H] [DecidableEq H] [Fintype H]
    {p : ℕ} (prime : p.Prime) (g : ∀ x : G, x≠1 → orderOf x=p)
    (h : ∀ y : H, y≠1 → orderOf y=p) (sz : Fintype.card G=Fintype.card H)
    (planesEq : (planes G (p^2)).card=(planes H (p^2)).card)
    (comm : ∀ a b : G, a*b=b*a) : ∀ a b : H, a*b=b*a := by
  classical
  let bad (X : Type) [Group X] [Fintype X] [DecidableEq X] :=
    univ.filter (fun v : X × X => v.1*v.2≠v.2*v.1)
  have c : (bad G).card=(bad H).card := by
    dsimp only [bad]
    rw [noncommuting_count prime g,noncommuting_count prime h,sz,planesEq]
  have zero : bad G=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (mem_filter.mp hv).2 (comm _ _)
  have empty : bad H=∅ := card_eq_zero.mp (c.symm.trans (card_eq_zero.mpr zero))
  intro a b
  by_contra ne
  have m : (a,b)∈bad H := mem_filter.mpr ⟨mem_univ _,ne⟩
  rw [empty] at m
  exact notMem_empty _ m
end GroupRecognitionProof.PrimeCut

namespace GroupRecognitionProof.PrimeCut
open Finset OMA.S_mo_314068
variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

private theorem prime_orders_transfer {p : ℕ} (prime : p.Prime) (g : ∀ a : G, a≠1 → orderOf a=p)
    (sz : Fintype.card G=Fintype.card H)
    (least : exactCount G (Fintype.card G).minFac=exactCount H (Fintype.card G).minFac) :
    ∀ b : H, b≠1 → orderOf b=p := by
  classical
  intro b nb
  letI : Fact p.Prime := ⟨prime⟩
  have pg : IsPGroup p G := IsPGroup.iff_orderOf.mpr (fun x => by
    by_cases one : x=1
    · exact ⟨0,by simp [one]⟩
    · exact ⟨1,by rw [g x one,pow_one]⟩)
  obtain ⟨d,card⟩ := pg.exists_card_eq
  rw [Nat.card_eq_fintype_card] at card
  have nd : d≠0 := by
    rintro rfl
    rw [pow_zero,sz] at card
    exact nb (Fintype.card_le_one_iff.mp card.le b 1)
  have minp : (Fintype.card G).minFac=p := by rw [card,prime.pow_minFac nd]
  rw [minp] at least
  have setG : (univ.filter (fun x : G => orderOf x=p))=univ.erase 1 := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    constructor
    · intro h eq
      rw [eq,orderOf_one] at h
      exact prime.ne_one h.symm
    · exact g x
  let F := univ.filter (fun x : H => orderOf x=p)
  have sub : F ⊆ univ.erase 1 := by
    intro x hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    have eq := (mem_filter.mp hx).2
    exact prime.ne_one ((orderOf_one : orderOf (1:H)=1).symm.trans eq).symm
  have cnt : F.card=(univ.erase (1:H)).card := by
    change (univ.filter (fun x : G => orderOf x=p)).card=F.card at least
    rw [←least,setG]
    simp [sz]
  have m : b∈F := (eq_of_subset_of_card_le sub cnt.ge).symm ▸ mem_erase.mpr ⟨nb,mem_univ _⟩
  exact (mem_filter.mp m).2

/-- The full translate-intersection profile recognizes every elementary abelian group:
the least-prime entry forces the exponent, and the prime-square entry forces commutativity. -/
theorem elementary_recognition {p : ℕ} (prime : p.Prime) (g : ∀ x : G, x≠1 → orderOf x=p)
    (comm : ∀ a b : G, a*b=b*a) (sz : Fintype.card G=Fintype.card H)
    (roots : rootCount G 2=rootCount H 2)
    (least : exactCount G (Fintype.card G).minFac=exactCount H (Fintype.card G).minFac)
    (profile : ∀ m i : ℕ, 1 ≤ m → i ≤ m → goodCount G m i=goodCount H m i) : Nonempty (G ≃* H) := by
  have h := prime_orders_transfer prime g sz least
  have ab : ∀ a b : H, a*b=b*a := by
    by_cases two : p=2
    · have inv (x : H) : x⁻¹=x := by
        by_cases one : x=1
        · simp [one]
        · apply inv_eq_iff_mul_eq_one.mpr
          have e := pow_orderOf_eq_one x
          rwa [h x one,two,pow_two] at e
      intro a b
      calc
        a*b = (a*b)⁻¹ := (inv _).symm
        _ = b*a := by rw [mul_inv_rev,inv b,inv a]
    · have po := prime.two_le
      have odd : 3≤p := by omega
      have sq : p<p^2 := by nlinarith
      have lo : 1≤p^2-1 := by omega
      exact comm_of_plane_count prime g h sz (plane_count_of_entry prime odd g h sz
        (profile (p^2-1) 1 lo lo)) comm
  letI : CommGroup G := { ‹Group G› with mul_comm := comm }
  letI : CommGroup H := { ‹Group H› with mul_comm := ab }
  exact abelian_recognition sz roots (profile 3 2 (by decide) (by decide))
    (fun m hm => profile m 1 (by omega) (by omega))
end GroupRecognitionProof.PrimeCut

namespace GoodPairs
variable {G : Type} [Group G] [DecidableEq G]

private theorem slide (A : Finset G) (a : G) (m i : ℕ) :
    IsGood (A.image (· * a)) m i ↔ IsGood A m i := by
  have inj : Function.Injective (· * a) := fun _ _ h => mul_right_cancel h
  simp only [IsGood,Finset.card_image_of_injective _ inj]
  apply and_congr_right
  intro _
  apply exists_congr
  intro g
  have eq : (A.image (· * a)).image (g * ·) = (A.image (g * ·)).image (· * a) := by
    simp only [Finset.image_image,Function.comp_def,mul_assoc]
  rw [eq,← Finset.image_inter _ _ inj, Finset.card_image_of_injective _ inj]

theorem anchored (x : G) : IsGood ({1,x} : Finset G) 2 1 ↔ x*x ≠ 1 := by
  classical
  constructor
  · rintro ⟨hc,g,h⟩ hxx
    have hxinv : x⁻¹=x := inv_eq_of_mul_eq_one_right hxx
    have hn : (({1,x} : Finset G).image (g * ·) ∩ {1,x}).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).1
    have hmem := (Finset.mem_inter.mp ha).2
    have vals : g = 1 ∨ g=x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb hmem
      have hg : g = a*b⁻¹ := by rw [← hba]; group
      rw [hg]
      rcases hb with hb | hb <;> rcases hmem with hm | hm <;> simp [hb,hm,hxinv,hxx]
    rcases vals with hg | hg
    · subst g
      simpa [hc] using h
    · subst g
      have same : ({1,x} : Finset G).image (x * ·) = {1,x} := by
        rw [Finset.image_insert,Finset.image_singleton,mul_one,hxx,Finset.pair_comm]
      rw [same,Finset.inter_self,hc] at h
      omega
  · intro hxx
    have hx : x ≠ 1 := fun e => hxx (by simp [e])
    have hd : x*x ≠ x := fun e => hx (mul_left_cancel (e.trans (mul_one x).symm))
    refine ⟨by simp [Ne.symm hx],x,?_⟩
    have he : ({1,x} : Finset G).image (x * ·) ∩ {1,x} = {x} := by
      ext y
      simp
      aesop
    rw [he,Finset.card_singleton]

theorem pair_good_iff (x y : G) :
    IsGood ({x,y} : Finset G) 2 1 ↔ (y*x⁻¹)*(y*x⁻¹) ≠ 1 := by
  have moved : ({(1:G),y*x⁻¹} : Finset G).image (· * x) = {x,y} := by
    rw [Finset.image_insert,Finset.image_singleton]
    simp
  rw [← moved, slide, anchored]


/-- Each good two-element subset has two possible marked endpoints.
Given an endpoint a, the second point is g*a for a unique g whose square
is not the identity. This counts the non-involutory elements from the profile. -/
theorem count_pairs [Fintype G] :
    2 * goodCount G 2 1 = Fintype.card G *
      (Finset.univ.filter (fun g : G => g*g ≠ 1)).card := by
  classical
  let B := Finset.univ.filter (fun A : Finset G => IsGood A 2 1)
  let D := Finset.univ.filter (fun g : G => g*g ≠ 1)
  have marked : (B.sigma id).card = 2 * goodCount G 2 1 := by
    rw [Finset.card_sigma]
    calc
      ∑ A ∈ B, (id A).card = ∑ _ ∈ B, 2 := Finset.sum_congr rfl
        (fun A h => (Finset.mem_filter.mp h).2.1)
      _ = _ := by simp [B,goodCount,Nat.mul_comm]
  have hx (g : G) (hg : g ∈ D) (a : G) : g*a ≠ a := by
    intro h
    have one : g=1 := mul_right_cancel (h.trans (one_mul a).symm)
    exact (Finset.mem_filter.mp hg).2 (by simp [one])
  let f (p : G × G) : (A : Finset G) × G := ⟨{p.1,p.2*p.1},p.1⟩
  have bij : ((Finset.univ : Finset G) ×ˢ D).card = (B.sigma id).card := by
    apply Finset.card_bij (fun p _ => f p)
    · rintro ⟨a,g⟩ hp
      have hg := (Finset.mem_product.mp hp).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,?_⟩
      · apply (pair_good_iff a (g*a)).mpr
        simpa only [mul_inv_cancel_right] using (Finset.mem_filter.mp hg).2
      · exact Finset.mem_insert_self ..
    · rintro ⟨a,g⟩ hp ⟨b,h⟩ hq he
      have hab : a=b := congrArg (fun q : (A : Finset G) × G => q.2) he
      subst b
      have sets : ({a,g*a} : Finset G) = {a,h*a} := congrArg Sigma.fst he
      have mem : g*a ∈ ({a,h*a} : Finset G) := sets ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp mem with eq | eq
      · exact (hx g (Finset.mem_product.mp hp).2 a eq).elim
      · exact Prod.ext rfl (mul_right_cancel (Finset.mem_singleton.mp eq))
    · rintro ⟨A,a⟩ h
      obtain ⟨hB,ha⟩ := Finset.mem_sigma.mp h
      have good := (Finset.mem_filter.mp hB).2
      have hmem : a ∈ A := ha
      obtain ⟨u,v,hne,hA⟩ := Finset.card_eq_two.mp good.1
      change A = {u,v} at hA
      obtain ⟨b,eq⟩ : ∃ b, A = {a,b} := by
        rw [hA] at hmem ⊢
        rcases Finset.mem_insert.mp hmem with e | e
        · exact ⟨v,e ▸ rfl⟩
        · exact ⟨u, Finset.mem_singleton.mp e ▸ Finset.pair_comm _ _⟩
      have hg := (pair_good_iff a b).mp (eq ▸ good)
      refine ⟨(a,b*a⁻¹),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩⟩,?_⟩
      simp only [f,inv_mul_cancel_right]
      rw [eq]
  rw [← marked,← bij,Finset.card_product,Finset.card_univ]

end GoodPairs


namespace OMA.R_mo_314068_R2
open OMA.S_mo_314068
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
theorem zero_column (m : ℕ) : goodCount G m 0 = (Fintype.card G).choose m := by
  classical
  simp only [goodCount]
  rw [← Finset.card_univ (α := G), ← Finset.card_powersetCard]
  congr 1
  ext A
  constructor
  · intro h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp h).2.1⟩
  · intro h
    have hA := (Finset.mem_powersetCard.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, 1, by simpa using hA⟩


/-- Distinguish a noncyclic finite abelian group from a finite nonabelian group of the
same order and with the same involution count and exceptional-triple signature. -/
def H1 : Prop := ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H],
  Fintype.card G=Fintype.card H →
  (Finset.univ.filter (fun g : G => g*g≠1)).card=(Finset.univ.filter (fun h : H => h*h≠1)).card →
  (((Finset.univ.filter (fun a : G => orderOf a=2)).offDiag).filter (fun v => v.1*v.2=v.2*v.1)).card + (Finset.univ.filter (fun a : G => orderOf a=3)).card + 3*(Finset.univ.filter (fun a : G => orderOf a=4)).card =
  (((Finset.univ.filter (fun a : H => orderOf a=2)).offDiag).filter (fun v => v.1*v.2=v.2*v.1)).card + (Finset.univ.filter (fun a : H => orderOf a=3)).card + 3*(Finset.univ.filter (fun a : H => orderOf a=4)).card →
  (Finset.univ.filter (fun x : G => orderOf x=(Fintype.card G).minFac)).card =
  (Finset.univ.filter (fun x : H => orderOf x=(Fintype.card G).minFac)).card →
  (∀ k : ℕ, 2≤k → (∀ g : G, g≠1 → 3≤orderOf g) → (∀ h : H, h≠1 → 3≤orderOf h) →
    (∀ g : G, orderOf g ∣ k) → (∀ h : H, orderOf h ∣ k) →
    (Finset.univ.filter (fun B : Finset G => B.card=k ∧ ∃ g : G, g≠1 ∧ B.image (g*·)=B)).card =
    (Finset.univ.filter (fun B : Finset H => B.card=k ∧ ∃ h : H, h≠1 ∧ B.image (h*·)=B)).card) →
  (¬∃ n : ℕ, Odd n ∧ Fintype.card G=2*n ∧ (Finset.univ.filter (fun g : G => orderOf g=2)).card=n) →
  (¬∃ p : ℕ, p.Prime ∧ ∀ a : G, a≠1 → orderOf a=p) →
  ¬IsCyclic G → (∀ x y : G, x*y=y*x) → (∃ x y : H, x*y≠y*x) →
  (∀ m i : ℕ, 1 ≤ m → i ≤ m → goodCount G m i=goodCount H m i) → False

/-- Recognize two finite nonabelian groups of equal order with matching
translate-intersection profiles, involution counts and exceptional-triple signatures. -/
def H2 : Prop := ∀ (G H : Type) [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H],
  Fintype.card G=Fintype.card H →
  (Finset.univ.filter (fun g : G => g*g≠1)).card=(Finset.univ.filter (fun h : H => h*h≠1)).card →
  (((Finset.univ.filter (fun a : G => orderOf a=2)).offDiag).filter (fun v => v.1*v.2=v.2*v.1)).card + (Finset.univ.filter (fun a : G => orderOf a=3)).card + 3*(Finset.univ.filter (fun a : G => orderOf a=4)).card =
  (((Finset.univ.filter (fun a : H => orderOf a=2)).offDiag).filter (fun v => v.1*v.2=v.2*v.1)).card + (Finset.univ.filter (fun a : H => orderOf a=3)).card + 3*(Finset.univ.filter (fun a : H => orderOf a=4)).card →
  (Finset.univ.filter (fun x : G => orderOf x=(Fintype.card G).minFac)).card =
  (Finset.univ.filter (fun x : H => orderOf x=(Fintype.card G).minFac)).card →
  (∀ k : ℕ, 2≤k → (∀ g : G, g≠1 → 3≤orderOf g) → (∀ h : H, h≠1 → 3≤orderOf h) →
    (∀ g : G, orderOf g ∣ k) → (∀ h : H, orderOf h ∣ k) →
    (Finset.univ.filter (fun B : Finset G => B.card=k ∧ ∃ g : G, g≠1 ∧ B.image (g*·)=B)).card =
    (Finset.univ.filter (fun B : Finset H => B.card=k ∧ ∃ h : H, h≠1 ∧ B.image (h*·)=B)).card) →
  (¬∃ n : ℕ, Odd n ∧ Fintype.card G=2*n ∧ (Finset.univ.filter (fun g : G => orderOf g=2)).card=n) →
  (∀ p : ℕ, p.Prime → 3 ≤ p → (∀ x : G, x≠1 → orderOf x=p) → (∀ x : H, x≠1 → orderOf x=p) →
    (Finset.univ.filter (fun v : G × G => v.1*v.2≠v.2*v.1)).card =
    (Finset.univ.filter (fun v : H × H => v.1*v.2≠v.2*v.1)).card) →
  (∃ x y : G, x*y≠y*x) → (∃ x y : H, x*y≠y*x) →
  (∀ m i : ℕ, 1 ≤ m → i ≤ m → goodCount G m i=goodCount H m i) → Nonempty (G ≃* H)

theorem main : H1 → H2 → type_of% @OMA.S_mo_314068.main := by
  classical
  intro mixed nonabelian G H _ _ _ _ _ _ profile
  have sz : Fintype.card G=Fintype.card H := by
    have eq := profile 1 0 (by decide) (by decide)
    simpa [zero_column] using eq
  have squareCounts : (Finset.univ.filter (fun g : G => g*g≠1)).card=(Finset.univ.filter (fun h : H => h*h≠1)).card := by
    have eq := GoodPairs.count_pairs (G := G)
    rw [profile 2 1 (by decide) (by decide),GoodPairs.count_pairs,sz] at eq
    exact (Nat.eq_of_mul_eq_mul_left Fintype.card_pos eq).symm
  have triples := GroupRecognitionProof.same_triple_signature sz (profile 3 2 (by decide) (by decide))
  rw [GroupRecognitionProof.signature_explicit,GroupRecognitionProof.signature_explicit] at triples
  have least := GroupRecognitionProof.least_prime_count sz squareCounts (profile 3 2 (by decide) (by decide))
    (fun m hm => profile m 1 (by omega) (by omega))
  have periodic := GroupRecognitionProof.PrimeCut.periodic_counts_of_profile profile
  have periodicRev := GroupRecognitionProof.PrimeCut.periodic_counts_of_profile
    (fun m i hm hi => (profile m i hm hi).symm)
  have rev := least.symm
  rw [sz] at rev
  have split (X : Type) [Group X] [Fintype X] [DecidableEq X] :
      GroupRecognitionProof.rootCount X 2+(Finset.univ.filter (fun x : X => x*x≠1)).card=Fintype.card X := by
    rw [GroupRecognitionProof.root_filter]
    simp only [pow_two]
    exact ((Finset.univ : Finset X).card_filter_add_card_filter_not (fun x : X => x*x=1)).trans Finset.card_univ
  have roots : GroupRecognitionProof.rootCount G 2=GroupRecognitionProof.rootCount H 2 := by
    have a := split G
    have b := split H
    omega
  have ti : (Finset.univ.filter (fun g : G => orderOf g=2)).card =
      (Finset.univ.filter (fun h : H => orderOf h=2)).card := by
    have a := (GroupRecognitionProof.low_exact G).2.2
    have b := (GroupRecognitionProof.low_exact H).2.2
    change GroupRecognitionProof.exactCount G 2=GroupRecognitionProof.exactCount H 2
    omega
  by_cases di : ∃ n : ℕ, Odd n ∧ Fintype.card G=2*n ∧
      (Finset.univ.filter (fun g : G => orderOf g=2)).card=n
  · obtain ⟨n,odd,order,inv⟩ := di
    exact GroupRecognitionProof.reflection_recognition odd
      (by simpa only [Nat.card_eq_fintype_card] using order)
      (by simpa only [Nat.card_eq_fintype_card] using sz.symm.trans order)
      inv (ti.symm.trans inv) (profile 3 2 (by decide) (by decide))
      (fun m hm _ => profile m 1 (by omega) (by omega))
  have dj : ¬∃ n : ℕ, Odd n ∧ Fintype.card H=2*n ∧ (Finset.univ.filter (fun h : H => orderOf h=2)).card=n := by
    rintro ⟨n,odd,order,inv⟩
    exact di ⟨n,odd,sz.trans order,ti.trans inv⟩
  by_cases cy : IsCyclic H
  · letI := cy
    exact GroupRecognitionProof.cyclic_recognition sz roots (profile 3 2 (by decide) (by decide))
      (fun m hm => profile m 1 (by omega) (by omega))
  by_cases cx : IsCyclic G
  · letI := cx
    obtain ⟨e⟩ := GroupRecognitionProof.cyclic_recognition sz.symm roots.symm
      (profile 3 2 (by decide) (by decide)).symm (fun m hm => (profile m 1 (by omega) (by omega)).symm)
    exact ⟨e.symm⟩
  by_cases g : ∀ x y : G, x*y=y*x
  · by_cases h : ∀ x y : H, x*y=y*x
    · letI : CommGroup G := { ‹Group G› with mul_comm := g }
      letI : CommGroup H := { ‹Group H› with mul_comm := h }
      apply GroupRecognitionProof.abelian_recognition sz _ (profile 3 2 (by decide) (by decide))
        (fun m l => profile m 1 (by omega) (by omega))
      exact roots
    · push_neg at h
      by_cases elem : ∃ p : ℕ, p.Prime ∧ ∀ a : G, a≠1 → orderOf a=p
      · obtain ⟨p,prime,e⟩ := elem
        exact GroupRecognitionProof.PrimeCut.elementary_recognition prime e g sz roots least profile
      exact (mixed G H sz squareCounts triples least periodic di elem cx g h profile).elim
  · push_neg at g
    by_cases h : ∀ x y : H, x*y=y*x
    · by_cases elem : ∃ p : ℕ, p.Prime ∧ ∀ a : H, a≠1 → orderOf a=p
      · obtain ⟨p,prime,e⟩ := elem
        obtain ⟨iso⟩ := GroupRecognitionProof.PrimeCut.elementary_recognition prime e h sz.symm roots.symm rev
          (fun m i hm hi => (profile m i hm hi).symm)
        exact ⟨iso.symm⟩
      exact (mixed H G sz.symm squareCounts.symm triples.symm rev periodicRev dj elem cy h g (fun m i hm hi => (profile m i hm hi).symm)).elim
    · push_neg at h
      apply nonabelian G H sz squareCounts triples least periodic di _ g h profile
      intro p prime odd eg eh
      have hp : p<p^2 := by nlinarith
      exact GroupRecognitionProof.PrimeCut.noncommuting_count_of_entry prime odd eg eh sz
        (profile (p^2-1) 1 (by omega) (by omega))

end OMA.R_mo_314068_R2
