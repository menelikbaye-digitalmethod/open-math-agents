import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R1_H3_R1

/-!
For valuation one, divide the factor divisible by three by three.
The resulting quotient lies in one of two disjoint multiplicative
classes. In the first class the quotient is automatically excluded
by its residue modulo three. In the second the exclusion is an
additional condition. The affine map t ↦ 3t − 1 and the seed two
transfer the two Cauchy bounds to the original residual.

The same divisor test gives finite upper and lower counting bounds
for the original residual.
-/

open Set Erdos424
open OMA.R_Erdos424_erdos_424_variants_exact_density_R1
  (generated_constraints generated_iff_smaller_factors)

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H3_R1_H1_R1

private lemma generated_two : 2 ∈ generatedSet :=
  (generated_iff_smaller_factors 2).mpr (Or.inl rfl)

private lemma generated_three : 3 ∈ generatedSet :=
  (generated_iff_smaller_factors 3).mpr (Or.inr (Or.inl rfl))

private lemma close_generated {a b : ℕ} (ha : a ∈ generatedSet)
    (hb : b ∈ generatedSet) (hne : a ≠ b) : a*b-1 ∈ generatedSet := by
  have mono : Monotone sequenceSet := by
    apply monotone_nat_of_le_succ
    intro n
    exact subset_union_left
  obtain ⟨i, hi⟩ := mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := mem_iUnion.mp hb
  exact mem_iUnion.mpr ⟨max i j+1, Or.inr
    ⟨a, b, mono (le_max_left _ _) hi, mono (le_max_right _ _) hj, hne, rfl⟩⟩

private lemma generated_nine : 9 ∈ generatedSet := by
  have h5 : 5 ∈ generatedSet := close_generated generated_two generated_three (by decide)
  exact close_generated generated_two h5 (by decide)

private lemma product_div_three {a p q : ℕ}
    (hp : p ∈ generatedSet) (hq : q ∈ generatedSet) (hr : a % 3 = 2)
    (he : a + 1 = p * q) (h9 : ¬9 ∣ a+1) :
    ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧ b%3=2 ∧ c%3≠0 ∧ a+1=3*(c*b) := by
  have mp : p%3=0 ∨ p%3=2 := by have := (generated_constraints hp).2; omega
  have mq : q%3=0 ∨ q%3=2 := by have := (generated_constraints hq).2; omega
  have pp : (p*q)%3=0 := by rw [←he]; omega
  have mpq {p q : ℕ} (hp : p ∈ generatedSet) (hq : q ∈ generatedSet)
      (mp : p%3=0) (mq : q%3=2) (he : a+1=p*q) :
      ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧ b%3=2 ∧ c%3≠0 ∧ a+1=3*(c*b) := by
    let c := p/3
    have cp : p=3*c := by dsimp [c]; omega
    refine ⟨c,q,cp ▸ hp,hq,mq,?_,?_⟩
    · intro cz
      have ge : c=3*(c/3) := by omega
      apply h9
      refine ⟨(c/3)*q,?_⟩
      calc
        a+1 = (3*c)*q := he.trans (congrArg (· * q) cp)
        _ = 3*(3*(c/3))*q := congrArg (fun d : ℕ => 3*d*q) ge
        _ = 9*((c/3)*q) := by ring
    · rw [he,cp]
      ring
  rcases mp with mp | mp <;> rcases mq with mq | mq
  · apply (h9 ?_).elim
    refine ⟨(p/3)*(q/3),?_⟩
    have pd : p=3*(p/3) := by omega
    have qd : q=3*(q/3) := by omega
    calc
      a+1=p*q := he
      _=(3*(p/3))*(3*(q/3)) := congrArg₂ (· * ·) pd qd
      _=_ := by ring
  · exact mpq hp hq mp mq he
  · exact mpq hq hp mq mp (he.trans (mul_comm p q))
  · rw [Nat.mul_mod,mp,mq] at pp
    omega

theorem residual_factorization (a : ℕ) :
    a ∈ (generatedSet ∩ {z : ℕ | z%3=2 ∧ ¬9∣z+1 ∧ (z+1)/3∉generatedSet}) ↔
      a=2 ∨ ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧ b%3=2 ∧
        c%3≠0 ∧ a+1=3*(c*b) ∧ c*b∉generatedSet := by
  constructor
  · rintro ⟨ha,hm,h9,hnot⟩
    rcases (generated_iff_smaller_factors a).mp ha with ae|ae|⟨p,q,hp,hq,_,_,hf⟩
    · exact Or.inl ae
    · omega
    · obtain ⟨c,b,hc,hb,bmod,cn,eq⟩ := product_div_three hp hq hm hf h9
      exact Or.inr ⟨c,b,hc,hb,bmod,cn,eq,by simpa [eq] using hnot⟩
  · rintro (rfl|⟨c,b,hc,hb,bmod,cn,eq,miss⟩)
    · refine ⟨generated_two,by decide,by decide,?_⟩
      intro h
      have hn := (generated_constraints h).1
      omega
    · have different : 3*c ≠ b := by omega
      have e : a=3*c*b-1 := by rw [mul_assoc]; omega
      have eqt : (a+1)/3=c*b := by omega
      refine ⟨e ▸ close_generated hc hb different,by omega,?_,?_⟩
      · intro h9
        have h3 : (c*b)%3=0 := by
          obtain ⟨k,hk⟩ := h9
          omega
        rw [Nat.mul_mod,bmod] at h3
        omega
      · simpa only [eqt] using miss

/-- Three consecutive closure operations give a uniform lower count
for the first residual class. -/
theorem residual_lower_count (n : ℕ) :
    (generatedSet ∩ Iio n).ncard ≤
      ((generatedSet ∩ {z : ℕ | z%3=2 ∧ ¬9∣z+1 ∧ (z+1)/3∉generatedSet}) ∩ Iio (36*n)).ncard+1 := by
  let S := generatedSet ∩ Iio n
  let L := S \ {9}
  let R := generatedSet ∩ {z : ℕ | z%3=2 ∧ ¬9∣z+1 ∧ (z+1)/3∉generatedSet}
  have sub : (fun a : ℕ => 36*a-7) '' L ⊆ R ∩ Iio (36*n) := by
    rintro _ ⟨a,⟨⟨ha,hn⟩,h9⟩,rfl⟩
    have ha' := (generated_constraints ha).1
    have hn' : a<n := hn
    have hne : 9≠a := fun h => h9 h.symm
    have h₁ : 9*a-1 ∈ generatedSet := close_generated generated_nine ha hne
    have h₂ := close_generated generated_two h₁ (by omega)
    have b : 18*a-3 ∈ generatedSet := by
      have eq : 2*(9*a-1)-1=18*a-3 := by omega
      rwa [eq] at h₂
    have h₃ := close_generated generated_two b (by omega)
    have e : 2*(18*a-3)-1=36*a-7 := by omega
    rw [e] at h₃
    have modQuot : ((36*a-7+1)/3)%3=1 := by omega
    have gen : (36*a-7+1)/3 ∉ generatedSet :=
      fun hg => (generated_constraints hg).2 modQuot
    have not9 : ¬9∣36*a-7+1 := by
      rintro ⟨k,hk⟩
      omega
    exact ⟨⟨h₃,by change (36*a-7)%3=2; omega,not9,gen⟩,show 36*a-7 < 36*n by omega⟩
  have fin : (R ∩ Iio (36*n)).Finite := (finite_Iio _).subset inter_subset_right
  have inj : (L : Set ℕ).InjOn (fun a : ℕ => 36*a-7) := by
    intro a ha b hb e
    have haa := (generated_constraints ha.1.1).1
    have hbb := (generated_constraints hb.1.1).1
    change 36*a-7 = 36*b-7 at e
    omega
  have less := Set.ncard_le_ncard_of_injOn (t:=R ∩ Iio (36*n))
    (fun a : ℕ => 36*a-7) (fun a ha => sub ⟨a,ha,rfl⟩) inj fin
  have hOne : ({9} : Set ℕ).ncard=1 := by simp
  have hs : S.ncard ≤ L.ncard+1 := by
    simpa only [L,hOne] using Set.ncard_le_ncard_sdiff_add_ncard S ({9} : Set ℕ)
  exact hs.trans (Nat.add_le_add_right less 1)




theorem residual_upper_count (n : ℕ) :
    ((generatedSet ∩ {z : ℕ | z%3=2 ∧ ¬9∣z+1 ∧ (z+1)/3∉generatedSet}) ∩ Iio (9*n)).ncard +
      (generatedSet ∩ Iio n).ncard ≤ 2*n+1 := by
  let R := (generatedSet ∩ {z : ℕ | z%3=2 ∧ ¬9∣z+1 ∧ (z+1)/3∉generatedSet}) ∩ Iio (9*n)
  let S := generatedSet ∩ Iio n
  let L := S \ {3}
  let T := (fun a : ℕ => 9*a-4) '' L
  let C₂ := (fun k : ℕ => 9*k+2) '' Iio n
  let C₅ := (fun k : ℕ => 9*k+5) '' Iio n
  have disjoint : Disjoint R T := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hz ⟨a,⟨⟨ha,haN⟩,ne⟩,rfl⟩
    have notGenerated : (9*a-4+1)/3 ∉ generatedSet := hz.1.2.2.2
    have ha' := (generated_constraints ha).1
    have prev : (9*a-4+1)/3=3*a-1 := by omega
    apply notGenerated
    rw [prev]
    exact close_generated generated_three ha (fun he => ne he.symm)
  have rFine : R.Finite := (finite_Iio _).subset inter_subset_right
  have tFine : T.Finite := ((finite_Iio n).subset inter_subset_right).subset sdiff_subset |>.image _
  have hC₂ : C₂.ncard = (Iio n).ncard := ncard_image_of_injective _ (fun a b h => by
    change 9*a+2=9*b+2 at h
    omega)
  have hC₅ : C₅.ncard = (Iio n).ncard := ncard_image_of_injective _ (fun a b h => by
    change 9*a+5=9*b+5 at h
    omega)
  have cFine : (C₂ ∪ C₅).Finite := ((finite_Iio n).image _).union ((finite_Iio n).image _)
  have union_sub : R ∪ T ⊆ C₂ ∪ C₅ := by
    rintro z (hz|⟨a,⟨⟨ha,hn⟩,_⟩,rfl⟩)
    · have inBound : z<9*n := hz.2
      have z3 : z%3=2 := hz.1.2.1
      have no9 : ¬9∣z+1 := hz.1.2.2.1
      have no8 : z%9≠8 := by
        intro eq
        exact no9 ⟨z/9+1,by omega⟩
      have choice : z%9=2 ∨ z%9=5 := by omega
      rcases choice with h2|h5
      · exact Or.inl ⟨z/9,by change z/9<n; omega,by change 9*(z/9)+2=z; omega⟩
      · exact Or.inr ⟨z/9,by change z/9<n; omega,by change 9*(z/9)+5=z; omega⟩
    · have ha' := (generated_constraints ha).1
      have an : a<n := hn
      exact Or.inr ⟨a-1,by change a-1<n; omega,by change 9*(a-1)+5=9*a-4; omega⟩
  have count := (Set.ncard_le_ncard union_sub cFine).trans (Set.ncard_union_le C₂ C₅)
  rw [Set.ncard_union_eq disjoint rFine tFine,hC₂,hC₅,Set.ncard_Iio_nat] at count
  have hT : T.ncard=L.ncard := ncard_image_of_injective _ (fun a b h => by
    change 9*a-4=9*b-4 at h
    omega)
  have one : ({3}:Set ℕ).ncard=1 := by simp
  have lower : S.ncard ≤ L.ncard+1 := by
    simpa only [L,one] using Set.ncard_le_ncard_sdiff_add_ncard S ({3}:Set ℕ)
  rw [hT] at count
  change R.ncard+S.ncard ≤ 2*n+1
  omega



private lemma count_union {S T : Set ℕ} (hd : Disjoint S T) (n : ℕ) :
    ((S ∪ T) ∩ Iio n).ncard = (S ∩ Iio n).ncard + (T ∩ Iio n).ncard := by
  rw [union_inter_distrib_right]
  exact Set.ncard_union_eq
    (Set.disjoint_left.mpr (fun _ hS hT => Set.disjoint_left.mp hd hS.1 hT.1))
    ((finite_Iio n).subset inter_subset_right) ((finite_Iio n).subset inter_subset_right)

private lemma partial_density_eq (S : Set ℕ) (n : ℕ) :
    S.partialDensity univ n = ((S∩Iio n).ncard : ℝ) / (n : ℝ) := by
  simp only [Set.partialDensity, inter_univ, univ_inter, Set.ncard_Iio_nat]

private lemma count_shift (S : Set ℕ) (pos : ∀ u ∈ S, 0 < u) (n : ℕ) :
    (((fun u : ℕ => 3*u-1) '' S) ∩ Iio n).ncard = (S ∩ Iio (n/3+1)).ncard := by
  have eq : ((fun u : ℕ => 3*u-1) '' S) ∩ Iio n =
      (fun u : ℕ => 3*u-1) '' (S ∩ Iio (n/3+1)) := by
    ext z
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hz⟩
      have hp := pos u hu
      exact ⟨u,⟨hu,show u<n/3+1 by change 3*u-1<n at hz; omega⟩,rfl⟩
    · rintro ⟨u,⟨hu,hn⟩,rfl⟩
      have hp := pos u hu
      exact ⟨⟨u,hu,rfl⟩, show 3*u-1<n by change u<n/3+1 at hn; omega⟩
  rw [eq]
  exact Set.ncard_image_of_injective _ (fun u v e => by change 3*u-1=3*v-1 at e; omega)

/-- The first quotient class is the product of two integers congruent to two.
Its quotient is automatically outside the generated set. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    let P := {t : ℕ | ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧
      c % 3 = 2 ∧ b % 3 = 2 ∧ t = c*b}
    |P.partialDensity univ m - P.partialDensity univ n| < ε

/-- The second quotient class uses a quotient congruent to one in the
multiple-of-three factor. Its product must miss the generated set. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    let Q := {t : ℕ | t ∉ generatedSet ∧ ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧
      c % 3 = 1 ∧ b % 3 = 2 ∧ t = c*b}
    |Q.partialDensity univ m - Q.partialDensity univ n| < ε

theorem main : H1 → H2 → OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H3_R1.H1 := by
  intro hP hQ
  let P := {t : ℕ | ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧
    c % 3 = 2 ∧ b % 3 = 2 ∧ t = c*b}
  let Q := {t : ℕ | t ∉ generatedSet ∧ ∃ c b : ℕ, 3*c ∈ generatedSet ∧ b ∈ generatedSet ∧
    c % 3 = 1 ∧ b % 3 = 2 ∧ t = c*b}
  let R := generatedSet ∩ {z : ℕ | z%3=2 ∧ ¬9∣z+1 ∧ (z+1)/3∉generatedSet}
  let S := P ∪ Q
  let f (t : ℕ) := 3*t-1
  have pMod (t : ℕ) (ht : t∈P) : t%3=1 := by
    obtain ⟨c,b,_,_,hm,hb,rfl⟩ := ht
    rw [Nat.mul_mod,hm,hb]
  have qMod (t : ℕ) (ht : t∈Q) : t%3=2 := by
    obtain ⟨_,c,b,_,_,hm,hb,rfl⟩ := ht
    rw [Nat.mul_mod,hm,hb]
  have dpq : Disjoint P Q :=
    Set.disjoint_left.mpr fun t hp hq => by have := pMod t hp; have := qMod t hq; omega
  have spos : ∀ t∈S, 1<t := by
    intro t ht
    have p {c b : ℕ} (hc : 3*c ∈ generatedSet) (hb : b ∈ generatedSet) : 1<c*b := by
      have hcn := (generated_constraints hc).1
      have hbn := (generated_constraints hb).1
      exact (by decide : 1 < 1*2).trans_le (Nat.mul_le_mul (by omega) hbn)
    rcases ht with ⟨c,b,hc,hb,_,_,rfl⟩|⟨_,c,b,hc,hb,_,_,rfl⟩ <;> exact p hc hb
  have separate : Disjoint ({2}:Set ℕ) (f '' S) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨t,ht,rfl⟩
    have big := spos t ht
    change 3*t-1=2 at hz
    omega
  have exactR : R = ({2}:Set ℕ) ∪ (f '' S) := by
    ext z
    rw [residual_factorization]
    constructor
    · rintro (rfl|⟨c,b,hc,hb,bmod,cn,eq,miss⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨c*b,?_,?_⟩
        have cmod : c%3=2 ∨ c%3=1 := by omega
        rcases cmod with h|h
        · exact Or.inl ⟨c,b,hc,hb,h,bmod,rfl⟩
        · exact Or.inr ⟨miss,c,b,hc,hb,h,bmod,rfl⟩
        · change 3*(c*b)-1=z
          omega
    · rintro (hz|⟨t,ht,rfl⟩)
      · exact Or.inl hz
      · have tp := spos t ht
        rcases ht with ⟨c,b,hc,hb,cm,bmod,rfl⟩|⟨miss,c,b,hc,hb,cm,bmod,rfl⟩
        · refine Or.inr ⟨c,b,hc,hb,bmod,by omega,by change 3*(c*b)-1+1=3*(c*b); omega,?_⟩
          intro hg
          have mask : (c*b)%3=1 := by rw [Nat.mul_mod,cm,bmod]
          exact (generated_constraints hg).2 mask
        · exact Or.inr ⟨c,b,hc,hb,bmod,by omega,by change 3*(c*b)-1+1=3*(c*b); omega,miss⟩
  have split (n : ℕ) (hn : 3 ≤ n) :
      (R∩Iio n).ncard = 1 + (S∩Iio (n/3+1)).ncard := by
    have seed : ({2}:Set ℕ)∩Iio n = {2} := by
      apply inter_eq_left.mpr
      intro t ht
      have h : t=2 := ht
      subst t
      exact (by omega : 2<n)
    rw [exactR,count_union separate,seed,ncard_singleton,count_shift S (fun t ht => Nat.zero_lt_one.trans (spos t ht))]
  have normalS (n : ℕ) : S.partialDensity univ n =
      P.partialDensity univ n + Q.partialDensity univ n := by
    rw [partial_density_eq,partial_density_eq,partial_density_eq,count_union dpq,
      Nat.cast_add,add_div]
  have deviation (n : ℕ) (hn : 3 ≤ n) :
      |R.partialDensity univ n-(1/3:ℝ)*S.partialDensity univ (n/3+1)| ≤ 2/(n:ℝ) := by
    let m := n/3+1
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by dsimp [m]; omega)
    have lowerNat : n ≤ 3*m := by dsimp [m]; omega
    have upperNat : 3*m ≤ n+3 := by dsimp [m]; omega
    have le₁ : (n:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast lowerNat
    have le₂ : 3*(m:ℝ) ≤ (n:ℝ)+3 := by exact_mod_cast upperNat
    have ra₁ : 0 ≤ (m:ℝ)/(n:ℝ) - 1/3 := by
      apply sub_nonneg.mpr
      apply (le_div_iff₀ np).mpr
      linarith
    have ra₂ : (m:ℝ)/(n:ℝ) - 1/3 ≤ 1/(n:ℝ) := by
      field_simp [np.ne']
      nlinarith
    have fup : S.partialDensity univ m ≤ 1 := by
      rw [partial_density_eq,div_le_one mp]
      exact_mod_cast (ncard_le_ncard (show S∩Iio m⊆Iio m from inter_subset_right) (finite_Iio m)).trans_eq
        (Set.ncard_Iio_nat m)
    have fnonneg : 0 ≤ S.partialDensity univ m := by rw [partial_density_eq]; positivity
    have e : R.partialDensity univ n - (1/3:ℝ)*S.partialDensity univ m =
        1/(n:ℝ) + ((m:ℝ)/(n:ℝ)-1/3)*S.partialDensity univ m := by
      rw [partial_density_eq R,split n hn,Nat.cast_add,Nat.cast_one, partial_density_eq S]
      change (1+((S∩Iio m).ncard:ℝ))/(n:ℝ) - (1/3:ℝ)*(((S∩Iio m).ncard:ℝ)/(m:ℝ)) = _
      field_simp [np.ne',mp.ne']
      ring
    change |R.partialDensity univ n - (1/3:ℝ)*S.partialDensity univ m| ≤ _
    rw [e,abs_of_nonneg (add_nonneg (by positivity) (mul_nonneg ra₁ fnonneg))]
    have hb := mul_le_mul_of_nonneg_left fup ra₁
    rw [mul_one] at hb
    rw [show (2:ℝ)/(n:ℝ) = 1/(n:ℝ)+1/(n:ℝ) by ring]
    exact add_le_add le_rfl (hb.trans ra₂)
  intro ε ep
  obtain ⟨u,hu⟩ := hP (ε/2) (by linarith)
  obtain ⟨v,hv⟩ := hQ (ε/2) (by linarith)
  obtain ⟨k,hk⟩ := exists_nat_gt ((12:ℝ)/ε)
  let N := max 3 (max (3*max u v) k)
  refine ⟨N,?_⟩
  intro m hm n hn
  have m3 : 3 ≤ m := by dsimp [N] at hm; omega
  have n3 : 3 ≤ n := by dsimp [N] at hn; omega
  have hpm : u ≤ m/3+1 := by dsimp [N] at hm; omega
  have hpn : u ≤ n/3+1 := by dsimp [N] at hn; omega
  have hqm : v ≤ m/3+1 := by dsimp [N] at hm; omega
  have hqn : v ≤ n/3+1 := by dsimp [N] at hn; omega
  have hsmall (j : ℕ) (hj : N ≤ j) : 2/(j:ℝ) ≤ ε/6 := by
    have j0 : 0<(j:ℝ) := Nat.cast_pos.mpr (by dsimp [N] at hj; omega)
    have a : (k:ℝ) ≤ j := by exact_mod_cast (show k ≤ j by dsimp [N] at hj; omega)
    have b := (div_lt_iff₀ ep).mp (hk.trans_le a)
    exact (div_le_iff₀ j0).mpr (by nlinarith only [b])
  have em := (deviation m m3).trans (hsmall m hm)
  have en := (deviation n n3).trans (hsmall n hn)
  have hp : |P.partialDensity univ (m/3+1)-P.partialDensity univ (n/3+1)| < ε/2 :=
    hu _ hpm _ hpn
  have hq : |Q.partialDensity univ (m/3+1)-Q.partialDensity univ (n/3+1)| < ε/2 :=
    hv _ hqm _ hqn
  have hs : |S.partialDensity univ (m/3+1)-S.partialDensity univ (n/3+1)| < ε := by
    rw [normalS,normalS,show P.partialDensity univ (m/3+1)+Q.partialDensity univ (m/3+1) -
        (P.partialDensity univ (n/3+1)+Q.partialDensity univ (n/3+1)) =
        (P.partialDensity univ (m/3+1)-P.partialDensity univ (n/3+1))+
        (Q.partialDensity univ (m/3+1)-Q.partialDensity univ (n/3+1)) by ring]
    exact (abs_add_le _ _).trans_lt (by linarith)
  change |R.partialDensity univ m-R.partialDensity univ n|<ε
  let fm := (1/3:ℝ)*S.partialDensity univ (m/3+1)
  let fn := (1/3:ℝ)*S.partialDensity univ (n/3+1)
  have et : |fm-fn| < ε/3 := by
    dsimp only [fm,fn]
    rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)]
    linarith
  rw [show R.partialDensity univ m-R.partialDensity univ n =
    (R.partialDensity univ m-fm) + ((fm-fn)+ -(R.partialDensity univ n-fn)) by ring]
  exact (abs_add_le _ _).trans_lt (by
    have b := abs_add_le (fm-fn) (-(R.partialDensity univ n-fn))
    rw [abs_neg] at b
    linarith)

end OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H3_R1_H1_R1
