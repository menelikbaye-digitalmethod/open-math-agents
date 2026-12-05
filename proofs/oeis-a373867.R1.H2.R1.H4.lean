import OMAReductions.R_oeis_a373867_R1_H2_R1

/-!
# Square tests in two strips for Leyland numbers

For each candidate pair the checker finds a nonsquare residue modulo a prime.
Power residues are computed using Fermat's theorem. Every residue mask is
checked on all residues of its prime, including zero. The necessary ratio
bound proved in H3 turns the two finite rectangles into infinite strips.
Credit @Oceanswave
-/
namespace LeylandSieve
private def residue (p x k : ℕ) : ℕ := (x%p)^((k-1)%(p-1)+1)%p

private theorem residue_spec {p x k : ℕ} (hp : p.Prime) (hk : 0<k) :
    residue p x k=x^k%p := by
  haveI : Fact p.Prime := ⟨hp⟩
  change (x%p)^((k-1)%(p-1)+1)%p=x^k%p
  rw [←Nat.pow_mod]
  apply (ZMod.natCast_eq_natCast_iff' ..).1
  simp only [Nat.cast_pow]
  by_cases zero : (x:ZMod p)=0
  · simp [zero,hk.ne']
  · let r := (k-1)%(p-1)+1
    let q := (k-1)/(p-1)
    have idx : k=r+(p-1)*q := by
      dsimp [r,q]
      have := Nat.mod_add_div (k-1) (p-1)
      omega
    change (x:ZMod p)^r=(x:ZMod p)^k
    conv_rhs => rw [idx,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one zero,one_pow,mul_one]

private def veto (x y : ℕ) (t : ℕ × ℕ) : Bool :=
  !t.2.testBit ((residue t.1 x y+residue t.1 y x)%t.1)

private def valid (t : ℕ × ℕ) : Prop :=
  t.1.Prime ∧ ∀ i : Fin t.1, t.2.testBit (i.val^2%t.1)=true
private theorem veto_sound {x y : ℕ} (hx : 0<x) (hy : 0<y) {t : ℕ × ℕ} (v : valid t)
    (h : veto x y t=true) (z : ℕ) : x^y+y^x≠z^2 := by
  intro eq
  have m := v.2 ⟨z%t.1,Nat.mod_lt _ v.1.pos⟩
  unfold veto at h
  rw [residue_spec v.1 hy,residue_spec v.1 hx,←Nat.add_mod,eq,Nat.pow_mod z 2 t.1,m] at h
  contradiction
private def tables : List (ℕ × ℕ) := [
    (3,3),
    (5,19),
    (7,23),
    (11,571),
    (13,5659),
    (17,107287),
    (19,199411),
    (23,340831),
    (29,332473075),
    (31,303908791),
    (37,96068509339),
    (41,1870503675703),
    (43,3678700564051),
    (47,4626135339999),
    (53,5310023542746835),
    (59,156326468341437115),
    (61,1662926210933060155),
    (67,61808106872519771731),
    (71,20052041432995567487),
    (73,9059857384996697084767),
    (79,89932533647391829339959),
    (83,2911111237809585785085595),
    (89,526807005835216593886842679),
    (97,152076272278209298711361952607),
    (101,1550432784880709368503235994227),
    (103,1760368345969468176824550810519),
    (107,50079290986288516948354744811035),
    (109,473022961816146413042658758988475)]
private theorem tables_valid : ∀ t ∈ tables, valid t := by
  intro t h
  simp only [tables,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold valid <;> decide +kernel

private def check (o k : ℕ) : Bool := tables.any (veto (2*(k+1)) o)
private def row (o : ℕ) : Bool := (List.range (2*o-1)).all (check o)
private theorem sound {o e : ℕ} (ho : 0<o) (he : 1<e) (ev : Even e) (small : e<4*o)
    (checked : row o=true) (z : ℕ) : e^o+o^e≠z^2 := by
  obtain ⟨j,eq⟩ := ev
  have count : j-1<2*o-1 := by omega
  have ent := List.all_eq_true.mp checked (j-1) (List.mem_range.mpr count)
  have yes : tables.any (veto e o)=true := by
    change tables.any (veto (2*(j-1+1)) o)=true at ent
    rwa [show 2*(j-1+1)=e by omega] at ent
  obtain ⟨t,mem,v⟩ := List.any_eq_true.mp yes
  exact veto_sound (by omega) ho (tables_valid t mem) v z

private def squareRow (r : ℕ) : Bool :=
  (List.range (2*(2*r)^2-1)).all (fun j => tables.any (veto (2*j+3) ((2*r)^2)))

private theorem square_sound {o e : ℕ} (he : 1<e) (ho : 1<o) (ev : Even e) (od : Odd o)
    (h : IsSquare e) (small : o<4*e)
    (data : ∀ r, 0<r → r≤16 → squareRow r=true) (le : e≤1025) (z : ℕ) : e^o+o^e≠z^2 := by
  obtain ⟨b,hb⟩ := h
  have eb : Even b := by
    by_contra! odd
    have a := (Nat.not_even_iff_odd.mp odd).mul (Nat.not_even_iff_odd.mp odd)
    exact (Nat.not_even_iff_odd.mpr (hb ▸ a)) ev
  obtain ⟨r,hr⟩ := eb
  have eq : e=(2*r)^2 := by rw [hb,hr];ring
  have rp : 0<r := by by_contra! no; have := Nat.eq_zero_of_le_zero no; simp [this] at eq;omega
  have rl : r≤16 := by
    by_contra! hi
    have b := Nat.pow_le_pow_left (show 34≤2*r by omega) 2
    omega
  obtain ⟨i,hi⟩ := od
  have row := data r rp rl
  have mem : i-1<2*(2*r)^2-1 := by omega
  have v := List.all_eq_true.mp row (i-1) (List.mem_range.mpr mem)
  change tables.any (veto (2*(i-1)+3) ((2*r)^2))=true at v
  rw [show 2*(i-1)+3=o by omega,←eq] at v
  obtain ⟨t,ht,hit⟩ := List.any_eq_true.mp v
  exact fun h => veto_sound (by omega) (by omega) (tables_valid t ht) hit z (show o^e+e^o=z^2 by rwa [add_comm])

private theorem block0 : ((List.range 16).all (fun k => row (2*(16*0+k)+3)))=true := by decide +kernel
private theorem block1 : ((List.range 16).all (fun k => row (2*(16*1+k)+3)))=true := by decide +kernel
private theorem block2 : ((List.range 16).all (fun k => row (2*(16*2+k)+3)))=true := by decide +kernel
private theorem block3 : ((List.range 16).all (fun k => row (2*(16*3+k)+3)))=true := by decide +kernel
private theorem block4 : ((List.range 16).all (fun k => row (2*(16*4+k)+3)))=true := by decide +kernel
private theorem block5 : ((List.range 16).all (fun k => row (2*(16*5+k)+3)))=true := by decide +kernel
private theorem block6 : ((List.range 16).all (fun k => row (2*(16*6+k)+3)))=true := by decide +kernel
private theorem block7 : ((List.range 16).all (fun k => row (2*(16*7+k)+3)))=true := by decide +kernel
private theorem block8 : ((List.range 16).all (fun k => row (2*(16*8+k)+3)))=true := by decide +kernel
private theorem block9 : ((List.range 16).all (fun k => row (2*(16*9+k)+3)))=true := by decide +kernel
private theorem block10 : ((List.range 16).all (fun k => row (2*(16*10+k)+3)))=true := by decide +kernel
private theorem block11 : ((List.range 16).all (fun k => row (2*(16*11+k)+3)))=true := by decide +kernel
private theorem block12 : ((List.range 16).all (fun k => row (2*(16*12+k)+3)))=true := by decide +kernel
private theorem block13 : ((List.range 16).all (fun k => row (2*(16*13+k)+3)))=true := by decide +kernel
private theorem block14 : ((List.range 16).all (fun k => row (2*(16*14+k)+3)))=true := by decide +kernel
private theorem block15 : ((List.range 16).all (fun k => row (2*(16*15+k)+3)))=true := by decide +kernel
private theorem block16 : ((List.range 16).all (fun k => row (2*(16*16+k)+3)))=true := by decide +kernel
private theorem block17 : ((List.range 16).all (fun k => row (2*(16*17+k)+3)))=true := by decide +kernel
private theorem block18 : ((List.range 16).all (fun k => row (2*(16*18+k)+3)))=true := by decide +kernel
private theorem block19 : ((List.range 16).all (fun k => row (2*(16*19+k)+3)))=true := by decide +kernel
private theorem block20 : ((List.range 16).all (fun k => row (2*(16*20+k)+3)))=true := by decide +kernel
private theorem block21 : ((List.range 16).all (fun k => row (2*(16*21+k)+3)))=true := by decide +kernel
private theorem block22 : ((List.range 16).all (fun k => row (2*(16*22+k)+3)))=true := by decide +kernel
private theorem block23 : ((List.range 16).all (fun k => row (2*(16*23+k)+3)))=true := by decide +kernel
private theorem block24 : ((List.range 16).all (fun k => row (2*(16*24+k)+3)))=true := by decide +kernel
private theorem block25 : ((List.range 16).all (fun k => row (2*(16*25+k)+3)))=true := by decide +kernel
private theorem block26 : ((List.range 16).all (fun k => row (2*(16*26+k)+3)))=true := by decide +kernel
private theorem block27 : ((List.range 16).all (fun k => row (2*(16*27+k)+3)))=true := by decide +kernel
private theorem block28 : ((List.range 16).all (fun k => row (2*(16*28+k)+3)))=true := by decide +kernel
private theorem block29 : ((List.range 16).all (fun k => row (2*(16*29+k)+3)))=true := by decide +kernel
private theorem block30 : ((List.range 16).all (fun k => row (2*(16*30+k)+3)))=true := by decide +kernel
private theorem block31 : ((List.range 16).all (fun k => row (2*(16*31+k)+3)))=true := by decide +kernel
private theorem row_data {o : ℕ} (ho : 1<o) (odd : Odd o) (le : o≤1025) : row o=true := by
  obtain ⟨i,hi⟩ := odd
  let j := i-1
  have a : j<512 := by dsimp [j];omega
  have b : j/16<32 := by omega
  have c := Nat.mod_add_div j 16
  have e : o=2*(16*(j/16)+j%16)+3 := by dsimp [j] at *;omega
  rw [e]
  have k : j%16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  interval_cases j/16
  · exact List.all_eq_true.mp block0 _ k
  · exact List.all_eq_true.mp block1 _ k
  · exact List.all_eq_true.mp block2 _ k
  · exact List.all_eq_true.mp block3 _ k
  · exact List.all_eq_true.mp block4 _ k
  · exact List.all_eq_true.mp block5 _ k
  · exact List.all_eq_true.mp block6 _ k
  · exact List.all_eq_true.mp block7 _ k
  · exact List.all_eq_true.mp block8 _ k
  · exact List.all_eq_true.mp block9 _ k
  · exact List.all_eq_true.mp block10 _ k
  · exact List.all_eq_true.mp block11 _ k
  · exact List.all_eq_true.mp block12 _ k
  · exact List.all_eq_true.mp block13 _ k
  · exact List.all_eq_true.mp block14 _ k
  · exact List.all_eq_true.mp block15 _ k
  · exact List.all_eq_true.mp block16 _ k
  · exact List.all_eq_true.mp block17 _ k
  · exact List.all_eq_true.mp block18 _ k
  · exact List.all_eq_true.mp block19 _ k
  · exact List.all_eq_true.mp block20 _ k
  · exact List.all_eq_true.mp block21 _ k
  · exact List.all_eq_true.mp block22 _ k
  · exact List.all_eq_true.mp block23 _ k
  · exact List.all_eq_true.mp block24 _ k
  · exact List.all_eq_true.mp block25 _ k
  · exact List.all_eq_true.mp block26 _ k
  · exact List.all_eq_true.mp block27 _ k
  · exact List.all_eq_true.mp block28 _ k
  · exact List.all_eq_true.mp block29 _ k
  · exact List.all_eq_true.mp block30 _ k
  · exact List.all_eq_true.mp block31 _ k
private theorem smallSquares : ((List.range 16).all (fun i => squareRow (i+1)))=true := by decide +kernel
private def evenRow (e : ℕ) : Bool :=
  (List.range (2*e-513)).all (fun j => tables.any (veto e (2*j+1027)))

private def evenBlock (b : ℕ) : Bool :=
  (List.range 16).all (fun k => evenRow (2*(16*b+k+1)))

private theorem evenBlock0 : evenBlock 0=true := by decide +kernel
private theorem evenBlock1 : evenBlock 1=true := by decide +kernel
private theorem evenBlock2 : evenBlock 2=true := by decide +kernel
private theorem evenBlock3 : evenBlock 3=true := by decide +kernel
private theorem evenBlock4 : evenBlock 4=true := by decide +kernel
private theorem evenBlock5 : evenBlock 5=true := by decide +kernel
private theorem evenBlock6 : evenBlock 6=true := by decide +kernel
private theorem evenBlock7 : evenBlock 7=true := by decide +kernel
private theorem evenBlock8 : evenBlock 8=true := by decide +kernel
private theorem evenBlock9 : evenBlock 9=true := by decide +kernel
private theorem evenBlock10 : evenBlock 10=true := by decide +kernel
private theorem evenBlock11 : evenBlock 11=true := by decide +kernel
private theorem evenBlock12 : evenBlock 12=true := by decide +kernel
private theorem evenBlock13 : evenBlock 13=true := by decide +kernel
private theorem evenBlock14 : evenBlock 14=true := by decide +kernel
private theorem evenBlock15 : evenBlock 15=true := by decide +kernel
private theorem evenBlock16 : evenBlock 16=true := by decide +kernel
private theorem evenBlock17 : evenBlock 17=true := by decide +kernel
private theorem evenBlock18 : evenBlock 18=true := by decide +kernel
private theorem evenBlock19 : evenBlock 19=true := by decide +kernel
private theorem evenBlock20 : evenBlock 20=true := by decide +kernel
private theorem evenBlock21 : evenBlock 21=true := by decide +kernel
private theorem evenBlock22 : evenBlock 22=true := by decide +kernel
private theorem evenBlock23 : evenBlock 23=true := by decide +kernel
private theorem evenBlock24 : evenBlock 24=true := by decide +kernel
private theorem evenBlock25 : evenBlock 25=true := by decide +kernel
private theorem evenBlock26 : evenBlock 26=true := by decide +kernel
private theorem evenBlock27 : evenBlock 27=true := by decide +kernel
private theorem evenBlock28 : evenBlock 28=true := by decide +kernel
private theorem evenBlock29 : evenBlock 29=true := by decide +kernel
private theorem evenBlock30 : evenBlock 30=true := by decide +kernel
private theorem evenBlock31 : evenBlock 31=true := by decide +kernel
private theorem even_checked {e o : ℕ} (he : 1<e) (ev : Even e) (odd : Odd o) (le : e≤1025)
    (hi : 1025<o) (within : o<4*e) (z : ℕ) : e^o+o^e≠z^2 := by
  obtain ⟨r,hr⟩ := ev
  obtain ⟨t,ht⟩ := odd
  let j := r-1
  have index : j<512 := by dsimp [j];omega
  have bound : j/16<32 := by omega
  have table : evenBlock (j/16)=true := by
    interval_cases j/16
    · exact evenBlock0
    · exact evenBlock1
    · exact evenBlock2
    · exact evenBlock3
    · exact evenBlock4
    · exact evenBlock5
    · exact evenBlock6
    · exact evenBlock7
    · exact evenBlock8
    · exact evenBlock9
    · exact evenBlock10
    · exact evenBlock11
    · exact evenBlock12
    · exact evenBlock13
    · exact evenBlock14
    · exact evenBlock15
    · exact evenBlock16
    · exact evenBlock17
    · exact evenBlock18
    · exact evenBlock19
    · exact evenBlock20
    · exact evenBlock21
    · exact evenBlock22
    · exact evenBlock23
    · exact evenBlock24
    · exact evenBlock25
    · exact evenBlock26
    · exact evenBlock27
    · exact evenBlock28
    · exact evenBlock29
    · exact evenBlock30
    · exact evenBlock31
  have row := List.all_eq_true.mp table (j%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change evenRow (2*(16*(j/16)+j%16+1))=true at row
  rw [show 2*(16*(j/16)+j%16+1)=e by dsimp [j];omega] at row
  have hit := List.all_eq_true.mp row (t-513) (List.mem_range.mpr (by omega))
  change tables.any (veto e (2*(t-513)+1027))=true at hit
  rw [show 2*(t-513)+1027=o by omega] at hit
  obtain ⟨c,hc,v⟩ := List.any_eq_true.mp hit
  exact veto_sound (by omega) (by omega) (tables_valid c hc) v z

end LeylandSieve

private theorem LeylandSieve.finite_tests : OMA.R_oeis_a373867_R1_H2_R1.H4 := by
  intro e o he ho ev od test z
  rcases test with ⟨small,within⟩|⟨s,es,within⟩|⟨es,hi,within⟩
  · exact LeylandSieve.sound (by omega) he ev within (LeylandSieve.row_data ho od small) z
  · apply LeylandSieve.square_sound he ho ev od s within _ es z
    intro r hr le
    have en := List.all_eq_true.mp LeylandSieve.smallSquares (r-1) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel (by omega : 1≤r)] using en
  · exact LeylandSieve.even_checked he ev od es hi within z

/-- No coprime Leyland pair with smaller even input gives a square. -/
theorem LeylandSieve.no_square_even_smaller {e o : ℕ} (he : 1<e) (ho : 1<o) (ev : Even e)
    (od : Odd o) (co : e.Coprime o) (le : e≤o) (z : ℕ) : e^o+o^e≠z^2 :=
  fun eq => (Nat.not_lt_of_ge le)
    (OMA.R_oeis_a373867_R1_H2_R1.coprime_order LeylandSieve.finite_tests he ho ev od co eq)

theorem OMA.solution : OMA.R_oeis_a373867_R1_H2_R1.H4 := LeylandSieve.finite_tests
