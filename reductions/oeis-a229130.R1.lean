import OMAStatements.S_oeis_a229130

/-!
An exchange argument on directed cyclic edges reduces the large-n part of
Sun's conjecture to a static certificate. In H2, c records one residue class
per position. The four exclusion counts can be calculated directly from the
labels 0,...,n, before making any choice of their order. The written
construction in the accompanying PR gives such certificates for large n.
-/

noncomputable section
namespace OMA.R_oeis_a229130_R1
open Finset

/-- Finite initial interval, with exactly the exceptions in Sun's conjecture. -/
def H1 : Prop := ∀ n : ℕ, Nat.log2 (Nat.log2 n) < 16384 → 1 ≤ n → n ≠ 2 → n ≠ 5 → n ≠ 11 →
  ∃ f : Equiv.Perm (Fin (n+1)), f 0=0 ∧ f (Fin.last n)=Fin.last n ∧ ∀ k,
    Nat.Coprime ((f k).val^2+(f (k+1)).val) (n-1) ∧
    Nat.Coprime ((f k).val^2+(f (k+1)).val) (n+1)

/-- An endpoint-compatible residue template with more exchange slots
than the four forbidden label counts. -/
def H2 : Prop := ∀ n : ℕ, 16384 ≤ Nat.log2 (Nat.log2 n) → by
  classical
  let V := Fin (n+1)
  let G (a b : V) := Nat.Coprime (a.val^2+b.val) (n-1) ∧ Nat.Coprime (a.val^2+b.val) (n+1)
  let I (i : V) := i≠0 ∧ i≠Fin.last n
  let E (M d : ℕ) (P : V→Prop) := (univ.filter (fun x : V=>x.val%M=d ∧ ¬P x)).card
  exact ∃ (M : ℕ) (c : V→ℕ),
    (∃ f : Equiv.Perm V, f 0=0 ∧ f (Fin.last n)=Fin.last n ∧ ∀ i,(f i).val%M=c i) ∧
    ∀ i, I i → ∀ a v b : V, a.val%M=c (i-1) → v.val%M=c i → b.val%M=c (i+1) →
      (¬G a v ∨ ¬G v b) → ∃ l r : ℕ,
        E M (c i) (G a) + E M (c i) (fun x=>G x b) + E M l (fun x=>G x v) + E M r (G v) <
          (univ.filter (fun j : V=>I j ∧ j≠i ∧ j≠i+1 ∧ j+1≠i ∧ c j=c i ∧
            c (j-1)=l ∧ c (j+1)=r)).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229130.main := by
  classical
  intro small large n hn h₂ h₅ h₁₁
  by_cases lower : Nat.log2 (Nat.log2 n) < 16384
  · exact small n lower hn h₂ h₅ h₁₁
  let Good (n : ℕ) (a b : (Fin (n+1))) : Prop :=
    Nat.Coprime (a.val^2+b.val) (n-1) ∧ Nat.Coprime (a.val^2+b.val) (n+1)
  let Aligned (n M : ℕ) (t : (Fin (n+1)) → ℕ) (f : (Equiv.Perm (Fin (n+1)))) : Prop :=
    f 0=0 ∧ f (Fin.last n)=Fin.last n ∧ ∀ i,(f i).val%M=t i
  let Interior {n : ℕ} (i : (Fin (n+1))) : Prop := i≠0 ∧ i≠Fin.last n
  let faults (n : ℕ) (f : (Equiv.Perm (Fin (n+1)))) : Finset ((Fin (n+1))) := by
    classical exact univ.filter (fun k=>¬Good n (f k) (f (k+1)))
  let pool {n : ℕ} (t : (Fin (n+1))→ℕ) (i : (Fin (n+1))) (l r : ℕ) : Finset ((Fin (n+1))) := by
    classical exact univ.filter (fun j=> Interior j ∧ j≠i ∧ j≠i+1 ∧ j+1≠i ∧
      t j=t i ∧ t (j-1)=l ∧ t (j+1)=r)
  let excluded {n : ℕ} (M color : ℕ) (P : (Fin (n+1))→Prop) : Finset ((Fin (n+1))) := by
    classical exact univ.filter (fun x=>x.val%M=color ∧ ¬P x)
  let Slack {n : ℕ} (M : ℕ) (t : (Fin (n+1))→ℕ) (i : (Fin (n+1))) (a v b : (Fin (n+1))) : Prop :=
    ∃ l r : ℕ,
      (excluded M (t i) (Good n a)).card +
      (excluded M (t i) (fun x=>Good n x b)).card +
      (excluded M l (fun x=>Good n x v)).card +
      (excluded M r (Good n v)).card < (pool t i l r).card
  let HasTemplate (n : ℕ) : Prop :=
    ∃ (M : ℕ) (t : (Fin (n+1))→ℕ), (∃ f : (Equiv.Perm (Fin (n+1))),Aligned n M t f) ∧
      ∀ (i : (Fin (n+1))), Interior i → ∀ a v b : (Fin (n+1)),
      a.val%M=t (i-1) → v.val%M=t i → b.val%M=t (i+1) →
      (¬Good n a v ∨ ¬Good n v b) → Slack M t i a v b
  have partner {n M : ℕ} {t : (Fin (n+1))→ℕ} {f : (Equiv.Perm (Fin (n+1)))} (align : Aligned n M t f)
      {i : (Fin (n+1))} (slack : Slack M t i (f (i-1)) (f i) (f (i+1))) :
      ∃ j : (Fin (n+1)), Interior j ∧ j≠i ∧ j≠i+1 ∧ j+1≠i ∧ t j=t i ∧
        Good n (f (i-1)) (f j) ∧ Good n (f j) (f (i+1)) ∧
        Good n (f (j-1)) (f i) ∧ Good n (f i) (f (j+1)) := by
    classical
    obtain ⟨l,r,lt⟩:=slack
    let D := pool t i l r
    let bad (g : (Fin (n+1)) → (Fin (n+1))) (P : (Fin (n+1))→Prop) := D.filter (fun j=>¬P (g j))
    have bound (g : (Fin (n+1)) → (Fin (n+1))) (inj : Function.Injective g) (P : (Fin (n+1))→Prop) (col : ℕ)
        (hc : ∀ j∈D,(g j).val%M=col) : (bad g P).card ≤ (excluded M col P).card := by
      apply card_le_card_of_injOn g _ inj.injOn
      intro j hj
      obtain ⟨mem,h⟩:=mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _,hc _ mem,h⟩
    have info (j : (Fin (n+1))) (h : j∈D) := (Finset.mem_filter.mp (show j∈pool t i l r from h)).2
    let A := bad f (Good n (f (i-1)))
    let B := bad f (fun x=>Good n x (f (i+1)))
    let C := bad (fun j=>f (j-1)) (fun x=>Good n x (f i))
    let E := bad (fun j=>f (j+1)) (Good n (f i))
    have same (j : (Fin (n+1))) (h : j∈D) : (f j).val % M = t i := (align.2.2 j).trans (info j h).2.2.2.2.1
    have ca:=bound f f.injective (Good n (f (i-1))) (t i) same
    have cb:=bound f f.injective (fun x=>Good n x (f (i+1))) (t i) same
    have cc:=bound (fun j=>f (j-1)) (fun _ _ h=>sub_left_inj.mp (f.injective h))
      (fun x=>Good n x (f i)) l (fun j h=>(align.2.2 _).trans (info j h).2.2.2.2.2.1)
    have ce:=bound (fun j=>f (j+1)) (fun _ _ h=>add_right_cancel (f.injective h))
      (Good n (f i)) r (fun j h=>(align.2.2 _).trans (info j h).2.2.2.2.2.2)
    have notcover : ¬ D ⊆ A ∪ B ∪ C ∪ E := by
      intro cover
      have hu:=card_le_card cover
      have ua:=card_union_le A B
      have ub:=card_union_le (A∪B) C
      have uc:=card_union_le (A∪B∪C) E
      change A.card ≤ _ at ca
      change B.card ≤ _ at cb
      change C.card ≤ _ at cc
      change E.card ≤ _ at ce
      change _ < D.card at lt
      omega
    obtain ⟨j,hj,hout⟩:=Finset.not_subset.mp notcover
    have vals := info j hj
    simp only [mem_union,not_or] at hout
    refine ⟨j,vals.1,vals.2.1,vals.2.2.1,vals.2.2.2.1,vals.2.2.2.2.1,?_⟩
    simpa [A,B,C,E,bad,hj,and_assoc] using hout
  have swap_clean {n : ℕ} (hn : 0<n) (f : (Equiv.Perm (Fin (n+1)))) {i j : (Fin (n+1))}
      (ji : j≠i) (ji1 : j≠i+1) (j1i : j+1≠i)
      (a : Good n (f (i-1)) (f j)) (b : Good n (f j) (f (i+1)))
      (c : Good n (f (j-1)) (f i)) (d : Good n (f i) (f (j+1))) (k : (Fin (n+1)))
      (hit : k=i ∨ k=j ∨ k+1=i ∨ k+1=j) :
      let g:=(Equiv.swap i j).trans f
      Good n (g k) (g (k+1)) := by
    dsimp
    have one : (1 : (Fin (n+1))) ≠ 0 := by
      have h : 1<n+1 := by omega
      exact Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt h])
    have move (x : (Fin (n+1))) : x+1≠x := by simpa using one
    rcases hit with h|h|h|h
    · subst k
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (move _) (Ne.symm ji1)]
      exact b
    · subst k
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne j1i (move _)]
      exact d
    · have ki : k≠i := fun e=>move k (h.trans e.symm)
      have kj : k≠j := by rintro rfl; exact j1i h
      rw [Equiv.swap_apply_of_ne_of_ne ki kj,h,Equiv.swap_apply_left]
      simpa [←h] using a
    · have kj : k≠j := fun e=>move k (h.trans e.symm)
      have ki : k≠i := by rintro rfl; exact ji1 h.symm
      rw [Equiv.swap_apply_of_ne_of_ne ki kj,h,Equiv.swap_apply_right]
      simpa [←h] using c
  have original_of_template {n : ℕ} (hn : 1≤n) (existsT : HasTemplate n) :
      ∃ f : (Equiv.Perm (Fin (n+1))), f 0=0 ∧ f (Fin.last n)=Fin.last n ∧ ∀ k,Good n (f k) (f (k+1)) := by
    classical
    obtain ⟨M,t,⟨f₀,h₀⟩,budget⟩:=existsT
    let F := univ.filter (Aligned n M t)
    have mem (f : (Equiv.Perm (Fin (n+1)))) : f∈F ↔ Aligned n M t f := by simp [F]
    obtain ⟨f,hf,best⟩:=F.exists_min_image (fun g=>(faults n g).card) ⟨f₀,(mem _).mpr h₀⟩
    have al:=(mem _).mp hf
    refine ⟨f,al.1,al.2.1,fun k=>?_⟩
    by_contra broken
    have close : Good n (f (Fin.last n)) (f 0) := by
      rw [al.1,al.2.1]; simp only [Good,Fin.val_last,Fin.val_zero,add_zero]
      exact ⟨(Nat.coprime_self_sub_right (by omega : 1≤n)).mpr (by simp) |>.pow_left _,by
        exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).pow_left _⟩
    have ni : k≠Fin.last n := by
      rintro rfl
      have last : Fin.last n+1=(0:(Fin (n+1))) := by simp
      exact broken (by rwa [last])
    have data : ∃ i : (Fin (n+1)), Interior i ∧ (k=i ∨ k+1=i) := by
      by_cases h : k=0
      · subst k
        have nne : 1<n := by
          by_contra! he
          have e : n=1 := by omega
          subst n
          have edge : Good 1 (f 0) (f (0+1)) := by
            rw [al.1,show (0+1:(Fin (1+1)))=Fin.last 1 by decide,al.2.1]
            norm_num [Good, Nat.Coprime]
          exact broken edge
        refine ⟨1,⟨?_,?_⟩,Or.inr (by simp)⟩ <;>
          apply Fin.ne_of_val_ne <;> simp [Nat.mod_eq_of_lt (by omega : 1<n+1)] <;> omega
      · exact ⟨k,⟨h,ni⟩,Or.inl rfl⟩
    obtain ⟨i,hi,hit⟩:=data
    have fail : ¬Good n (f (i-1)) (f i) ∨ ¬Good n (f i) (f (i+1)) := by
      rcases hit with h|h
      · subst i; exact Or.inr broken
      · subst i; left; simpa using broken
    obtain ⟨j,hj,ji,ji1,j1i,tc,a,b,c,d⟩:=partner al (budget i hi _ _ _ (al.2.2 _) (al.2.2 _) (al.2.2 _) fail)
    let g:=(Equiv.swap i j).trans f
    have ga : Aligned n M t g := by
      refine ⟨?_,?_,fun x=>?_⟩
      · simpa [g,Equiv.swap_apply_of_ne_of_ne (Ne.symm hi.1) (Ne.symm hj.1)] using al.1
      · simpa [g,Equiv.swap_apply_of_ne_of_ne (Ne.symm hi.2) (Ne.symm hj.2)] using al.2.1
      · by_cases xi : x=i
        · subst x; simpa [g,tc] using (al.2.2 j).trans tc
        by_cases xj : x=j
        · subst x; simpa [g,tc] using al.2.2 i
        simpa [g,Equiv.swap_apply_of_ne_of_ne xi xj] using al.2.2 x
    have protect:=swap_clean hn f ji ji1 j1i a b c d
    have prop : faults n g ⊂ faults n f := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro z hz
        have bad := (mem_filter.mp hz).2
        have avoid : ¬(z=i ∨ z=j ∨ z+1=i ∨ z+1=j) := fun h=>bad (protect z h)
        push Not at avoid
        apply mem_filter.mpr
        exact ⟨mem_univ _,by simpa [g,Equiv.swap_apply_of_ne_of_ne avoid.1 avoid.2.1,
          Equiv.swap_apply_of_ne_of_ne avoid.2.2.1 avoid.2.2.2] using bad⟩
      · intro eql
        have old : k∈faults n f := mem_filter.mpr ⟨mem_univ _,broken⟩
        rw [←eql] at old
        exact (mem_filter.mp old).2 (protect _ (by rcases hit with h|h <;> tauto))
    exact (Nat.not_lt_of_ge (best g ((mem _).mpr ga))) (card_lt_card prop)
  exact original_of_template hn (large n (le_of_not_gt lower))

end OMA.R_oeis_a229130_R1
end
