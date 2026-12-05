import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1

-- Credit: @donghanee
/-! A cyclic coloring of residues modulo b in which every monochromatic triple
has zero step lets c copies of a short-interval palette cover an interval b times
as long. A short-interval palette can come from any sufficiently long arithmetic
progression in the original four-term coloring. Its colors can be transplanted
to every residue class, independently of the original colors outside that
progression, using the observation in note 224479 that the new cover can ignore
the original colors. The second hypothesis restricts the open problem to colorings for
which every such progression remains too expensive even after recoloring
exceptional points three at a time. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R3

open Finset

/-- The two halves of the residues modulo four separate every triple with
nonzero step modulo four, including triples whose two endpoints coincide. -/
theorem four_residue_template :
    ∃ tag : ℕ → Fin 2, ∀ a d : ℕ,
      tag (a%4) = tag ((a+d)%4) → tag ((a+d)%4) = tag ((a+2*d)%4) → 4 ∣ d := by
  let tag := fun r : ℕ => (⟨r%4/2, by omega⟩ : Fin 2)
  refine ⟨tag,?_⟩
  intro a d e₁ e₂
  have h₁ := congrArg Fin.val e₁
  have h₂ := congrArg Fin.val e₂
  simp only [tag, Nat.mod_mod] at h₁ h₂
  omega

/-- Residue templates multiply. The first tag forces the step to be a multiple
of b. The quotient then advances in exact steps of d/b, so the second tag
detects its residue modulo e. -/
theorem combine_templates {b c e h : ℕ} (hb : 0 < b)
    (low : ∃ tag : ℕ → Fin c, ∀ a d : ℕ, tag (a%b) = tag ((a+d)%b) →
      tag ((a+d)%b) = tag ((a+2*d)%b) → b ∣ d)
    (high : ∃ tag : ℕ → Fin h, ∀ a d : ℕ, tag (a%e) = tag ((a+d)%e) →
      tag ((a+d)%e) = tag ((a+2*d)%e) → e ∣ d) :
    ∃ tag : ℕ → Fin (c*h), ∀ a d : ℕ, tag (a%(b*e)) = tag ((a+d)%(b*e)) →
      tag ((a+d)%(b*e)) = tag ((a+2*d)%(b*e)) → b*e ∣ d := by
  classical
  obtain ⟨f,hf⟩ := low
  obtain ⟨g,hg⟩ := high
  let enc := Fintype.equivFinOfCardEq (α := Fin c × Fin h) (by simp : Fintype.card (Fin c × Fin h) = c*h)
  let tag (x : ℕ) := enc (f (x%b),g ((x/b)%e))
  have atResidue (x : ℕ) : tag (x%(b*e)) = enc (f (x%b),g ((x/b)%e)) := by
    simp only [tag,Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,Nat.mod_mod]
  refine ⟨tag,?_⟩
  intro a d x y
  simp only [atResidue,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at x y
  obtain ⟨u,rfl⟩ := hf a d x.1 y.1
  have xh := x.2
  have yh := y.2
  rw [Nat.add_mul_div_left _ _ hb] at xh yh
  rw [show 2*(b*u)=b*(2*u) by ac_rfl, Nat.add_mul_div_left _ _ hb] at yh
  exact Nat.mul_dvd_mul_left b (hg (a/b) u xh yh)

/-- At every base-four scale two colors per digit suffice, with no dependence
on the lengths of intervals being covered. -/
theorem four_power_template (j : ℕ) :
    ∃ tag : ℕ → Fin (2^j), ∀ a d : ℕ, tag (a%(4^j)) = tag ((a+d)%(4^j)) →
      tag ((a+d)%(4^j)) = tag ((a+2*d)%(4^j)) → 4^j ∣ d := by
  induction j with
  | zero => exact ⟨fun _ => ⟨0,by simp⟩,fun _ _ _ _ => by simp⟩
  | succ j ih =>
    rw [pow_succ (2 : ℕ), pow_succ (4 : ℕ)]
    exact combine_templates (c := 2^j) (h := 2) (by positivity : 0 < (4:ℕ)^j) ih four_residue_template

/- A four-color template on the 37 residues. The kernel checks the finite
table for every start and step. A classical modulus-37 construction appears in
Herwig, Heule, van Lambalgen and van Maaren, A New Method to Construct
Lower Bounds for Van der Waerden Numbers, section 4.2. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem thirtyseven_template :
    ∃ tag : ℕ → Fin 4, ∀ a d : ℕ, tag (a%37) = tag ((a+d)%37) →
      tag ((a+d)%37) = tag ((a+2*d)%37) → 37 ∣ d := by
  let palette : Fin 37 → Fin 4 :=
    ![0,3,0,1,3,3,0,1,2,1,1,0,1,0,0,2,2,3,1,2,2,0,1,1,3,3,2,3,2,2,1,2,3,0,0,2,3]
  have table : ∀ a d : Fin 37, palette a = palette (a+d) →
      palette (a+d) = palette (a+d+d) → d=0 := by
    dsimp only [palette]
    decide
  let res (x : ℕ) : Fin 37 := ⟨x%37,Nat.mod_lt _ (by decide)⟩
  have reduce (x : ℕ) : res (x%37) = res x := Fin.ext (Nat.mod_mod _ _)
  have add (x y : ℕ) : res (x+y) = res x + res y := Fin.ext (Nat.add_mod _ _ _)
  refine ⟨fun x => palette (res x),?_⟩
  intro a d e₁ e₂
  simp only [reduce] at e₁ e₂
  rw [add] at e₁
  rw [show a+2*d=a+d+d by omega,add (a+d) d,add a d] at e₂
  exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val (table _ _ e₁ e₂))

theorem thirtyseven_power_template (j : ℕ) :
    ∃ tag : ℕ → Fin (4^j), ∀ a d : ℕ, tag (a%(37^j)) = tag ((a+d)%(37^j)) →
      tag ((a+d)%(37^j)) = tag ((a+2*d)%(37^j)) → 37^j ∣ d := by
  induction j with
  | zero => exact ⟨fun _ => ⟨0,by simp⟩,fun _ _ _ _ => by simp⟩
  | succ j ih =>
    rw [pow_succ (4 : ℕ),pow_succ (37 : ℕ)]
    exact combine_templates (c := 4^j) (h := 4) (by positivity : 0 < (37:ℕ)^j) ih thirtyseven_template

/-- Lift a short-interval cover using the tag of a residue and the palette
index of its quotient. -/
theorem lift_palette {n m b c t : ℕ} (hb : 0 < b) (hn : n ≤ b*m)
    (tag : ℕ → Fin c) (separates : ∀ a d : ℕ, tag (a%b) = tag ((a+d)%b) →
      tag ((a+d)%b) = tag ((a+2*d)%b) → b ∣ d)
    (B : Fin t → Finset ℕ) (covers : Icc 1 m ⊆ univ.biUnion B)
    (free : ∀ i, ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ A : Fin (c*t) → Finset ℕ, Icc 1 n ⊆ univ.biUnion A ∧
      ∀ j, A j ⊆ Icc 1 n ∧ ((A j : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let enc := Fintype.equivFinOfCardEq (α := Fin c × Fin t) (by simp : Fintype.card (Fin c × Fin t) = c*t)
  let cell (z : Fin c × Fin t) := (Icc 1 n).filter (fun x =>
    tag ((x-1)%b) = z.1 ∧ (x-1)/b+1 ∈ B z.2)
  refine ⟨fun j => cell (enc.symm j), ?_, ?_⟩
  · intro x hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    have sm : (x-1)/b < m := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm]; omega)
    obtain ⟨i,_,hxi⟩ := mem_biUnion.mp (covers (mem_Icc.mpr ⟨Nat.le_add_left 1 _,sm⟩ :
      (x-1)/b+1 ∈ Icc 1 m))
    let z : Fin c × Fin t := ⟨tag ((x-1)%b),i⟩
    exact mem_biUnion.mpr ⟨enc z, mem_univ _, by
      simpa only [Equiv.symm_apply_apply] using (mem_filter.mpr ⟨hx,rfl,hxi⟩ : x ∈ cell z)⟩
  · intro j
    let z := enc.symm j
    refine ⟨filter_subset _ _,?_⟩
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,hd,hm⟩
    have mem (i : ℕ) (hi : i < 3) := mem_filter.mp (show a+i*d ∈ cell z from hm i hi)
    have amin : 1 ≤ a := by simpa using (mem_Icc.mp (mem 0 (by decide)).1).1
    have split (i : ℕ) : a+i*d-1 = (a-1)+i*d := by omega
    have tags (i : ℕ) (hi : i < 3) : tag (((a-1)+i*d)%b) = z.1 := split i ▸ (mem i hi).2.1
    have ta : tag ((a-1)%b) = z.1 := by simpa using tags 0 (by decide)
    have tb : tag (((a-1)+d)%b) = z.1 := by simpa using tags 1 (by decide)
    obtain ⟨u,hu⟩ := separates (a-1) d (ta.trans tb.symm) (tb.trans (tags 2 (by decide)).symm)
    have upos : 0 < u := by by_contra! h; simp [Nat.le_zero.mp h] at hu; omega
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1.no_positive_step
      (by decide : 1 < 3) (free z.2)
    refine ⟨(a-1)/b+1,u,upos,?_⟩
    intro i hi
    have hm' := (mem i hi).2.2
    rw [split,hu,show i*(b*u)=b*(i*u) by ac_rfl, Nat.add_mul_div_left _ _ hb] at hm'
    change (a-1)/b+1+i*u ∈ B z.2
    rw [Nat.add_right_comm]
    exact hm'

/-- Keep the labels in S. Recolor the remaining positions in groups of at
most three. No new label can create a monochromatic four-term progression. -/
theorem restrict_coloring {n m start delta : ℕ} {f : ℕ → ℕ} (S : Finset ℕ) (hd : 0 < delta)
    (inside : ∀ x ∈ Icc 1 m, start+(x-1)*delta ∈ Icc 1 n)
    (avoids : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a) :
    let E := (Icc 1 m).filter (fun x => f (start+(x-1)*delta) ∉ S)
    ∃ g : ℕ → ℕ, (∀ x ∈ Icc 1 m, g x < S.card+(E.card+2)/3) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 m ∧ g (a+i*d) = g a := by
  classical
  intro E
  let pt := fun x : ℕ => start+(x-1)*delta
  let enc := Fintype.equivFinOfCardEq (α := ↥S) (by simp : Fintype.card ↥S = S.card)
  let ord := Fintype.equivFinOfCardEq (α := ↥E) (by simp : Fintype.card ↥E = E.card)
  let key (x : ℕ) := if h : x ∈ E then (ord ⟨_,h⟩).val else 0
  let g (x : ℕ) := if h : f (pt x) ∈ S then (enc ⟨_,h⟩).val else S.card + key x/3
  have memExc (x : ℕ) (hx : x ∈ Icc 1 m) (hn : f (pt x) ∉ S) : x ∈ E :=
    mem_filter.mpr ⟨hx,hn⟩
  have small (x : ℕ) (hx : f (pt x) ∈ S) : g x < S.card := by
    simpa only [g,dif_pos hx] using (enc ⟨_,hx⟩).isLt
  have large (x : ℕ) (hx : f (pt x) ∉ S) : S.card ≤ g x := by simp [g,hx]
  refine ⟨g,?_,?_⟩
  · intro x hx
    by_cases kept : f (pt x) ∈ S
    · exact (small x kept).trans_le (Nat.le_add_right _ _)
    · have he := memExc x hx kept
      have bound := (ord ⟨x,he⟩).isLt
      simp only [g,dif_neg kept,key,dif_pos he]
      omega
  · rintro ⟨a,d,pos,mono⟩
    have ha : a ∈ Icc 1 m := by simpa using (mono 0 (by decide)).1
    have alo := (mem_Icc.mp ha).1
    by_cases kept : f (pt a) ∈ S
    · apply avoids
      refine ⟨pt a,d*delta,Nat.mul_pos pos hd,?_⟩
      intro i hi
      obtain ⟨hx,he⟩ := mono i hi
      have keepx : f (pt (a+i*d)) ∈ S := by
        by_contra missing
        have := large _ missing
        have := small _ kept
        omega
      have shift : pt (a+i*d) = pt a+i*(d*delta) := by
        dsimp [pt]
        rw [show a+i*d-1=(a-1)+i*d by omega, Nat.add_mul]
        ac_rfl
      rw [← shift]
      refine ⟨inside _ hx,?_⟩
      simp only [g,dif_pos keepx,dif_pos kept] at he
      exact congrArg Subtype.val (enc.injective (Fin.ext he))
    · have miss (i : Fin 4) : f (pt (a+i.val*d)) ∉ S := by
        intro h
        have v := small _ h
        rw [(mono i.val i.isLt).2] at v
        exact (Nat.not_lt_of_ge (large a kept)) v
      let xpos (i : Fin 4) : ↥E := ⟨a+i.val*d, memExc _ (mono i.val i.isLt).1 (miss i)⟩
      let idx (i : Fin 4) := (ord (xpos i)).val
      have same (i : Fin 4) : idx i / 3 = key a / 3 := by
        have he := (mono i.val i.isLt).2
        have hm : a+i.val*d ∈ E := memExc _ (mono i.val i.isLt).1 (miss i)
        have ki : key (a+i.val*d) = idx i := by simp only [key,dif_pos hm,idx,xpos]
        simpa only [g,dif_neg (miss i),dif_neg kept,Nat.add_right_inj,ki] using he
      let rem (i : Fin 4) : Fin 3 := ⟨idx i % 3,Nat.mod_lt _ (by decide)⟩
      have inject : Function.Injective rem := by
        intro i j eq
        have rr : idx i % 3 = idx j % 3 := congrArg Fin.val eq
        have qq := (same i).trans (same j).symm
        have ij : idx i = idx j := by omega
        have eqp := congrArg Subtype.val (ord.injective (Fin.ext ij))
        change a+i.val*d = a+j.val*d at eqp
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel eqp))
      have count := Fintype.card_le_of_injective rem inject
      simp at count

/-- Labels used at least three times can be kept. The cost of grouping the
remaining positions in threes is the truncated sum of multiplicities, divided
by three and rounded up. -/
theorem trimmed_palette (A : Finset ℕ) (f : ℕ → ℕ) :
    ∃ S : Finset ℕ, S.card+((A.filter (fun x => f x ∉ S)).card+2)/3 =
      ((∑ z ∈ A.image f, min 3 (A.filter (fun x => f x=z)).card)+2)/3 := by
  classical
  let U := A.image f
  let hits (z : ℕ) := (A.filter (fun x => f x=z)).card
  let S := U.filter (fun z => 3 ≤ hits z)
  let E := A.filter (fun x => f x ∉ S)
  have count : E.card = ∑ z ∈ U, if z ∈ S then 0 else hits z := by
    have maps : (E : Set ℕ).MapsTo f U := fun x hx => mem_image_of_mem f (mem_filter.mp hx).1
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro z hz
    by_cases h : z ∈ S
    · rw [if_pos h,card_eq_zero,eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨he,ex⟩ := mem_filter.mp hx
      exact (mem_filter.mp he).2 (ex ▸ h)
    · rw [if_neg h]
      apply congrArg card
      ext x
      constructor
      · intro hx
        obtain ⟨he,ex⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_filter.mp he).1,ex⟩
      · intro hx
        obtain ⟨ha,ex⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,ex ▸ h⟩,ex⟩
  have heavy : (∑ z ∈ U, if z ∈ S then 3 else 0) = 3*S.card := by
    rw [← Finset.sum_filter]
    have sub : U.filter (fun z => z ∈ S) = S := by
      ext z
      exact mem_filter.trans ⟨And.right,fun hz => ⟨(mem_filter.mp hz).1,hz⟩⟩
    simp [sub,Nat.mul_comm]
  have total : (∑ z ∈ U, min 3 (hits z)) = 3*S.card + E.card := by
    rw [← heavy,count,← sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    by_cases hs : 3 ≤ hits z
    · have h : z ∈ S := mem_filter.mpr ⟨hz,hs⟩
      simp [h,min_eq_left hs]
    · have h : z ∉ S := fun h => hs (mem_filter.mp h).2
      simp [h,min_eq_right (le_of_not_ge hs)]
  refine ⟨S,?_⟩
  change S.card+(E.card+2)/3 = ((∑ z ∈ U, min 3 (hits z))+2)/3
  rw [total]
  omega

def H1 : Prop :=
  ∀ n m b c t : ℕ, 0 < b → n ≤ b*m → ∀ tag : ℕ → Fin c,
    (∀ a d : ℕ, tag (a%b) = tag ((a+d)%b) →
      tag ((a+d)%b) = tag ((a+2*d)%b) → b ∣ d) →
    ∀ B : Fin t → Finset ℕ, Icc 1 m ⊆ univ.biUnion B →
    (∀ i, ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
    ∃ A : Fin (c*t) → Finset ℕ, Icc 1 n ⊆ univ.biUnion A ∧
      ∀ j, A j ⊆ Icc 1 n ∧ ((A j : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3

def H2 : Prop :=
  ∃ σ D : ℝ, 1/2 < σ ∧ 0 < D ∧ ∀ n q : ℕ, 2 ≤ n → ∀ f : ℕ → ℕ,
    (∀ x ∈ Icc 1 n, f x < q) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a) →
    (∀ m b c start delta : ℕ, 2 ≤ m → m < n → 0 < b → n ≤ b*m → 0 < delta →
      (∀ x ∈ Icc 1 m, start+(x-1)*delta ∈ Icc 1 n) →
      ∀ tag : ℕ → Fin c, (∀ a d : ℕ, tag (a%b) = tag ((a+d)%b) →
        tag ((a+d)%b) = tag ((a+2*d)%b) → b ∣ d) →
      let label := fun x : ℕ => f (start+(x-1)*delta)
      let A := Icc 1 m
      let mass := ∑ z ∈ A.image label, min 3 (A.filter (fun x => label x=z)).card
      (q : ℝ) < (c : ℝ)^σ * ((mass+2)/3 : ℕ)) →
    ∃ t : ℕ, ∃ A : Fin t → Finset ℕ, Icc 1 n ⊆ univ.biUnion A ∧
      (∀ j, A j ⊆ Icc 1 n ∧ ((A j : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t : ℝ)^σ ≤ D*q

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1.H2 := by
  classical
  rintro lift ⟨σ,D,hσ,hD,hard⟩
  refine ⟨σ,D,hσ,hD,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hn f bound avoids
    by_cases rich : ∀ m b c start delta : ℕ, 2 ≤ m → m < n → 0 < b → n ≤ b*m → 0 < delta →
        (∀ x ∈ Icc 1 m, start+(x-1)*delta ∈ Icc 1 n) →
        ∀ tag : ℕ → Fin c, (∀ a d : ℕ, tag (a%b) = tag ((a+d)%b) →
          tag ((a+d)%b) = tag ((a+2*d)%b) → b ∣ d) →
        let label := fun x : ℕ => f (start+(x-1)*delta)
        let A := Icc 1 m
        let mass := ∑ z ∈ A.image label, min 3 (A.filter (fun x => label x=z)).card
        (q : ℝ) < (c : ℝ)^σ * ((mass+2)/3 : ℕ)
    · exact hard n q hn f bound avoids rich
    push Not at rich
    obtain ⟨m,b,c,start,delta,hm,smaller,hb,room,hd,inside,tag,sep,price⟩ := rich
    let label := fun x : ℕ => f (start+(x-1)*delta)
    obtain ⟨S,cost⟩ := trimmed_palette (Icc 1 m) label
    let E := (Icc 1 m).filter (fun x => f (start+(x-1)*delta) ∉ S)
    let colors := S.card+(E.card+2)/3
    dsimp only at price
    rw [← cost] at price
    change ¬ (q : ℝ) < (c : ℝ)^σ * colors at price
    obtain ⟨g,gb,gfree⟩ := restrict_coloring S hd inside avoids
    obtain ⟨t,B,cover,free,size⟩ := ih m smaller colors hm g gb gfree
    obtain ⟨A,hA,hfree⟩ := lift n m b c t hb room tag sep B cover (fun i => (free i).2)
    refine ⟨c*t,A,hA,hfree,?_⟩
    calc
      ((c*t : ℕ) : ℝ)^σ = (c : ℝ)^σ * (t : ℝ)^σ := by
        rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      _ ≤ (c : ℝ)^σ * (D*colors) := mul_le_mul_of_nonneg_left size (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = D*((c : ℝ)^σ*colors) := by ring
      _ ≤ D*q := mul_le_mul_of_nonneg_left (le_of_not_gt price) hD.le

theorem cyclic_transfer_unconditional : H1 := by
  intro n m b c t hb room tag sep B cover free
  exact lift_palette hb room tag sep B cover free

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R3
