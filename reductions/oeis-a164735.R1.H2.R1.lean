import OMAReductions.R_oeis_a164735_R1

/-! Count the three exceptional phases of decimal Kaprekar cycles.
Source: OEIS A164735 and Kauers and Koutschan, JIS 26 (2023), section 6.8.
The three phase histograms distinguish their parameters and each other.
The two hypotheses separate coverage of unbalanced periodic histograms from
the forward verification of the three explicit families.
-/

namespace OMA.R_oeis_a164735_R1_H2_R1
open OMA.S_oeis_a164735
open scoped Classical


private theorem sigmaFiber_ext {I A : Type*} {p : I → A → Prop} {i j : I}
    {x : {a // p i a}} {y : {a // p j a}} (hi : i=j) (hv : x.val=y.val) :
    (⟨i,x⟩ : Σ k, {a // p k a})=⟨j,y⟩ := by
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext hv)

private theorem fiberStep {A : Type*} (w : A → ℕ)
    (finite : ∀ k, Finite {x : A // w x = k}) (m : ℕ) :
    Nat.card {z : ℕ × A // 2*z.1 + w z.2 = m} =
      ∑ i ∈ Finset.range (m+1), if 2 ∣ i then Nat.card {x : A // w x=m-i} else 0 := by
  classical
  let F (i : Fin (m+1)) := {x : A // 2 ∣ (i:ℕ) ∧ w x=m-i}
  let e : {z : ℕ × A // 2*z.1+w z.2=m} ≃ Σ i : Fin (m+1), F i := {
    toFun := fun ⟨⟨a,x⟩,hx⟩ => ⟨⟨2*a,by dsimp at hx; omega⟩,⟨x,by
      change 2 ∣ 2*a ∧ w x=m-2*a
      change 2*a+w x=m at hx
      exact ⟨by simp,by omega⟩⟩⟩
    invFun := fun ⟨i,x⟩ => ⟨(i.val/2,x.val),by
      have hi := i.isLt
      obtain ⟨hd,hx⟩ := x.property
      dsimp
      omega⟩
    left_inv := by rintro ⟨⟨a,x⟩,hx⟩; simp
    right_inv := by
      rintro ⟨⟨i,hi⟩,⟨x,hd,hx⟩⟩
      refine sigmaFiber_ext (p := fun (j : Fin (m+1)) y => 2 ∣ j.val ∧ w y=m-j.val) ?_ ?_
      · apply Fin.ext
        change 2*(i/2)=i
        change 2 ∣ i at hd
        omega
      · rfl
  }
  let (i : Fin (m+1)) : Finite (F i) := by
    have := finite (m-i)
    exact Finite.of_injective (fun (x : F i) => (⟨x.1,x.2.2⟩ : {y : A // w y=m-i}))
      (fun _ _ h => Subtype.ext (congrArg (fun z : {y : A // w y=m-i} => z.val) h))
  rw [Nat.card_congr e,Nat.card_sigma,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hd : 2 ∣ (i:ℕ)
  · simp only [hd,if_true]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => by simp [hd]))
  · simp only [hd,if_false]
    let : IsEmpty (F i) := ⟨fun x => hd x.2.1⟩
    exact Nat.card_of_isEmpty

private theorem single_count (m : ℕ) :
    Nat.card {c : ℕ // 2*c=m} =
      ∑ i ∈ Finset.range (m+1), if 2 ∣ i then (if m-i=0 then 1 else 0) else 0 := by
  classical
  have rhs : (∑ i ∈ Finset.range (m+1), if 2 ∣ i then (if m-i=0 then 1 else 0) else 0) =
      if 2 ∣ m then 1 else 0 := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro i hi hn
      have : m-i≠0 := by have := Finset.mem_range.mp hi; omega
      simp [this]
    · simp
  rw [rhs]
  by_cases hd : 2 ∣ m
  · simp only [hd,if_true]
    let : Unique {c : ℕ // 2*c=m} := ⟨⟨⟨m/2,by omega⟩⟩,fun c => Subtype.ext (by have := c.2; dsimp; omega)⟩
    exact Nat.card_unique
  · simp only [hd,if_false]
    let : IsEmpty {c : ℕ // 2*c=m} := ⟨fun c => hd ⟨c.1,c.2.symm⟩⟩
    exact Nat.card_of_isEmpty

private theorem weighted_triples (m : ℕ) :
    Nat.card {z : ℕ × ℕ × ℕ // 2*z.1+(2*z.2.1+2*z.2.2)=m} =
    [2,2,2].foldr (fun d (next : ℕ → ℕ) j => ∑ i ∈ Finset.range (j+1),
      if d ∣ i then next (j-i) else 0) (fun j => if j=0 then 1 else 0) m := by
  classical
  have singleFin (k : ℕ) : Finite {x : ℕ // 2*x=k} :=
    Finite.of_injective (fun x => (⟨x.val,by have := x.property; omega⟩ : Fin (k+1)))
      (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  have pairFin (k : ℕ) : Finite {x : ℕ × ℕ // 2*x.1+2*x.2=k} :=
    Finite.of_injective (fun x => ((⟨x.val.1,by have := x.property; omega⟩ : Fin (k+1)),
      (⟨x.val.2,by have := x.property; omega⟩ : Fin (k+1))))
      (fun _ _ h => Subtype.ext (Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)))
  rw [fiberStep (fun p : ℕ × ℕ => 2*p.1+2*p.2) pairFin]
  simp only [List.foldr_cons,List.foldr_nil]
  simp_rw [fiberStep (fun c : ℕ => 2*c) singleFin,single_count]


private theorem classCount (n : ℕ) (P : (Fin 10 → ℕ) → Prop)
    (cover : ∀ h, P h → ∃ a b c : ℕ, 8+2*(a+b+c)=n ∧
      (h=![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0] ∨
       h=![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0] ∨
       h=![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0]))
    (sound : ∀ a b c : ℕ, 8+2*(a+b+c)=n → ∀ h,
      (h=![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0] ∨
       h=![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0] ∨
       h=![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0]) → P h) :
    Nat.card {h // P h} = 3 * (if 8 ≤ n then
      [2,2,2].foldr (fun d (next : ℕ → ℕ) m => ∑ i ∈ Finset.range (m+1),
        if d ∣ i then next (m-i) else 0) (fun m => if m=0 then 1 else 0) (n-8) else 0) := by
  classical
  let T := {z : ℕ × ℕ × ℕ // 8+2*(z.1+z.2.1+z.2.2)=n}
  let draw (i : Fin 3) (z : ℕ × ℕ × ℕ) : Fin 10 → ℕ :=
    let (a,b,c) := z
    ![![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0],
      ![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0],
      ![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0]] i
  have inj (i j : Fin 3) (z z' : ℕ × ℕ × ℕ) (h : draw i z=draw j z') : i=j ∧ z=z' := by
    obtain ⟨a,b,c⟩ := z
    obtain ⟨a',b',c'⟩ := z'
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    have h7 := congrFun h 7
    clear h
    fin_cases i <;> fin_cases j <;> simp_all [draw]
  let f : (Fin 3 × T) → {h // P h} := fun ⟨i,z⟩ => ⟨draw i z.1, by
    obtain ⟨⟨a,b,c⟩,hw⟩ := z
    apply sound a b c hw
    fin_cases i <;> simp [draw]⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,z⟩ ⟨j,z'⟩ hh
      obtain ⟨hij,hzz⟩ := inj i j z.1 z'.1 (congrArg Subtype.val hh)
      exact Prod.ext hij (Subtype.ext hzz)
    · rintro ⟨h,hh⟩
      obtain ⟨a,b,c,hw,hp⟩ := cover h hh
      rcases hp with he|he|he
      · exact ⟨(0,⟨(a,b,c),hw⟩),Subtype.ext he.symm⟩
      · exact ⟨(1,⟨(a,b,c),hw⟩),Subtype.ext he.symm⟩
      · exact ⟨(2,⟨(a,b,c),hw⟩),Subtype.ext he.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_prod,Nat.card_fin]
  by_cases hn : 8≤n
  · rw [if_pos hn,← weighted_triples]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun z => by omega))
  · rw [if_neg hn]
    let : IsEmpty T := ⟨fun z => by have := z.property; omega⟩
    rw [Nat.card_of_isEmpty]


/-- Every unbalanced period-three state belongs to an explicit exceptional phase. -/
def H1 : Prop := ∀ n : ℕ,
  let output (h : Fin 10 → ℕ) :=
    let ds := (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·)
    Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse
  let step (h : Fin 10 → ℕ) (i : Fin 10) := (Nat.digits 10 (output h)).count i.val
  let live (h : Fin 10 → ℕ) := step (step (step h))=h ∧ step h≠h ∧
    numDigits (output (step (step h)))=n ∧ numDigits (output h)=n ∧ numDigits (output (step h))=n
  ∀ h : Fin 10 → ℕ, live h → ¬(h 1=h 8 ∧ h 2=h 7 ∧ h 3=h 6 ∧ h 4=h 5) →
    ∃ a b c : ℕ, 8+2*(a+b+c)=n ∧
      (h=![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0] ∨
      h=![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0] ∨
      h=![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0])

/-- Each of the three parameterized digit histograms is an actual full-width
period-three state. The three phases have the same width. -/
def H2 : Prop := ∀ a b c : ℕ,
  let n := 8+2*(a+b+c)
  let output (h : Fin 10 → ℕ) :=
    let ds := (∑ i : Fin 10, Multiset.replicate (h i) i.val).sort (· ≤ ·)
    Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse
  let step (h : Fin 10 → ℕ) (i : Fin 10) := (Nat.digits 10 (output h)).count i.val
  let live (h : Fin 10 → ℕ) := step (step (step h))=h ∧ step h≠h ∧
    numDigits (output (step (step h)))=n ∧ numDigits (output h)=n ∧ numDigits (output (step h))=n
  ∀ h : Fin 10 → ℕ,
    (h=![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0] ∨
      h=![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0] ∨
      h=![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0]) → live h

theorem main : H1 → H2 → OMA.R_oeis_a164735_R1.H2 := by
  intro hc hr n
  apply classCount n
  · intro h hh
    exact hc n h hh.2.1 hh.2.2
  · intro a b c hw h hp
    subst n
    have live := hr a b c h hp
    refine ⟨KaprekarHistogram.raw_inDomain live,live,?_⟩
    rcases hp with rfl|rfl|rfl <;> intro hbal
    · have he : a=a+1 := hbal.1
      omega
    · have he : c=c+2 := hbal.1
      omega
    · have he : (0:ℕ)=1 := hbal.1
      omega

end OMA.R_oeis_a164735_R1_H2_R1
