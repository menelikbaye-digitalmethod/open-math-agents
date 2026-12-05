import OMAStatements.S_oeis_a119485

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 100000 in
theorem OMA.core :
    ∀ i1 < 40, (List.range' 1 40).getD i1 0 ∈ [1, 3, 14, 23, 33] →
    ∀ i2 < 39, (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
        (List.range' 1 40) [i1]).getD i2 0 ∈ [1, 3, 14, 23, 33] →
    ∀ i3 < 38, i3 % 2 = i1 % 2 →
      (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
        (List.range' 1 40) [i1, i2]).getD i3 0 ∈ [1, 3, 14, 23, 33] →
    ∀ i4 < 37, (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
        (List.range' 1 40) [i1, i2, i3]).getD i4 0 ∈ [1, 3, 14, 23, 33] →
    ∀ i5 < 36, i5 % 4 = i1 % 4 → i5 % 3 = i2 % 3 →
      (List.foldl (fun L i => List.drop (i + 1) L ++ List.take i L)
        (List.range' 1 40) [i1, i2, i3, i4]).getD i5 0 ∈ [1, 3, 14, 23, 33] → False := by
  decide +kernel


namespace JosephusLift

private def spin (l : List ℕ) (i : ℕ) := l.drop (i+1) ++ l.take i

private def Padded (p a b : List ℕ) : Prop := ∃ u v, a=u++(p++v) ∧ b=u++v

private theorem get_left (a b : List ℕ) {i : ℕ} (h : i<a.length) :
    (a++b).getD i 0=a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,h]

private theorem get_right (a b : List ℕ) (i : ℕ) :
    (a++b).getD (a.length+i) 0=b.getD i 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append]

private theorem spin_left (a b : List ℕ) {i : ℕ} (hi : i<a.length) :
    spin (a++b) i=a.drop (i+1) ++ b ++ a.take i := by
  rw [spin,List.drop_append_of_le_length (by omega),List.take_append_of_le_length hi.le,
    List.append_assoc]

private theorem spin_right (a b : List ℕ) (i : ℕ) :
    spin (a++b) (a.length+i)=b.drop (i+1) ++ a ++ b.take i := by
  rw [spin,Nat.add_assoc,List.drop_length_add_append,List.take_length_add_append,List.append_assoc]

/-- Removing a marked child from a circle preserves the auxiliary interval.
If it lies after the inserted interval, its index changes by its length. -/
private theorem padded_move {p a b : List ℕ} {S : Finset ℕ} {i : ℕ}
    (hp : Padded p a b) (disjoint : ∀ x ∈ p, x ∉ S) (width : p.length % 12=0)
    (hi : i<a.length) (mark : a.getD i 0 ∈ S) :
    ∃ j, j<b.length ∧ j%12=i%12 ∧ b.getD j 0∈S ∧ Padded p (spin a i) (spin b j) := by
  obtain ⟨u,v,rfl,rfl⟩ := hp
  simp only [List.length_append] at hi ⊢
  by_cases hleft : i < u.length
  · refine ⟨i,by omega,rfl,?_,u.drop (i+1),v++u.take i,?_,?_⟩
    · rwa [get_left _ _ hleft] at mark ⊢
    · rw [spin_left _ _ hleft]; simp only [List.append_assoc]
    · rw [spin_left _ _ hleft,List.append_assoc]
  · let n := i-u.length
    have eqi : i=u.length+n := by dsimp [n]; omega
    rw [eqi,get_right] at mark
    by_cases hmid : n<p.length
    · rw [get_left _ _ hmid] at mark
      have hm : p.getD n 0 ∈ p := by rw [List.getD_eq_getElem p 0 hmid]; exact List.getElem_mem ..
      exact (disjoint _ hm mark).elim
    · let s := n-p.length
      have eqn : n=p.length+s := by dsimp [s]; omega
      have eqi' : i=(u++p).length+s := by simp only [List.length_append]; omega
      rw [eqn,get_right] at mark
      refine ⟨u.length+s,by omega,by omega,by simpa only [get_right] using mark,?_,?_,?_,?_⟩
      · exact v.drop (s+1)++u
      · exact v.take s
      · rw [←List.append_assoc,eqi',spin_right]; simp only [List.append_assoc]
      · rw [spin_right]

private def selected : Finset ℕ := {1,3,14,23,33}

open OMA.S_oeis_a119485

private theorem project_step {p a b : List ℕ} {k r : ℕ}
    (hp : Padded p a b) (disjoint : ∀ x ∈ p, x ∉ selected)
    (width : p.length % 12=0) (ne : 0<b.length)
    (hall : ∀ x ∈ outs k (r+1) a, x∈selected) :
    ∃ j, j<b.length ∧ j%12=((k-1)%(b.length+p.length))%12 ∧ b.getD j 0∈selected ∧
      ∃ a', Padded p a' (spin b j) ∧ ∀ x ∈ outs k r a', x∈selected := by
  have hlen : a.length=b.length+p.length := by
    obtain ⟨u,v,rfl,rfl⟩ := hp
    simp only [List.length_append]; omega
  let i := (k-1)%a.length
  have hi : i<a.length := Nat.mod_lt _ (by omega)
  change ∀ x ∈ a.getD i 0 :: outs k r (spin a i), x∈selected at hall
  obtain ⟨j,hj,hm,hs,hp'⟩ := padded_move hp disjoint width hi
    (hall _ List.mem_cons_self)
  refine ⟨j,hj,by simpa only [i,hlen] using hm,hs,spin a i,hp',?_⟩
  exact fun x hx => hall x (List.mem_cons_of_mem _ hx)


private theorem marks {x : ℕ} (h : x ∈ selected) :
    x ∈ ([1, 3, 14, 23, 33] : List ℕ) := by simpa [selected] using h

set_option maxHeartbeats 1000000 in
/-- These five designated children cannot be the first five eliminations
in any circle with 40+12t children. The 12t additional children occupy one
consecutive interval. Omitting it preserves indices modulo 12 at each move. -/
theorem bad_family (t : ℕ) : ¬ Good (40+12*t) := by
  intro good
  obtain ⟨k,_,hS⟩ := good selected (by
    intro x hx
    simp only [selected,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]; omega)
  have card : selected.card=5 := by decide
  rw [card] at hS
  let p := List.range' 41 (12*t)
  let b0 := List.range' 1 40
  have wp : p.length=12*t := List.length_range' ..
  have width : p.length%12=0 := by omega
  have disjoint (x : ℕ) (hx : x∈p) : x∉selected := by
    have hl := (List.mem_range'_1.mp hx).1
    simp only [selected,Finset.mem_insert,Finset.mem_singleton]; omega
  have pad0 : Padded p (List.range' 1 (40+12*t)) b0 := by
    refine ⟨b0,[],?_,by simp⟩
    simp only [List.append_nil,b0,p]
    exact (List.range'_append_1 (s:=1) (m:=40) (n:=12*t)).symm
  have hall0 : ∀ y ∈ outs k 5 (List.range' 1 (40+12*t)), y ∈ selected :=
    fun y hy => hS ▸ List.mem_toFinset.mpr hy
  have len0 : b0.length=40 := List.length_range' ..
  obtain ⟨i1,h1,c1,m1,a1,pad1,hall1⟩ := project_step (r:=4) pad0 disjoint width (by omega) hall0
  rw [len0,wp] at c1
  let b1 := spin b0 i1
  change Padded p a1 b1 at pad1
  have len1 : b1.length=39 := by
    simp only [b1,spin,List.length_append,List.length_drop,List.length_take]
    omega
  obtain ⟨i2,h2,c2,m2,a2,pad2,hall2⟩ := project_step (r:=3) pad1 disjoint width (by omega) hall1
  rw [len1,wp] at c2
  let b2 := spin b1 i2
  change Padded p a2 b2 at pad2
  have len2 : b2.length=38 := by
    simp only [b2,spin,List.length_append,List.length_drop,List.length_take]
    omega
  obtain ⟨i3,h3,c3,m3,a3,pad3,hall3⟩ := project_step (r:=2) pad2 disjoint width (by omega) hall2
  rw [len2,wp] at c3
  let b3 := spin b2 i3
  change Padded p a3 b3 at pad3
  have len3 : b3.length=37 := by
    simp only [b3,spin,List.length_append,List.length_drop,List.length_take]
    omega
  obtain ⟨i4,h4,c4,m4,a4,pad4,hall4⟩ := project_step (r:=1) pad3 disjoint width (by omega) hall3
  rw [len3,wp] at c4
  let b4 := spin b3 i4
  change Padded p a4 b4 at pad4
  have len4 : b4.length=36 := by
    simp only [b4,spin,List.length_append,List.length_drop,List.length_take]
    omega
  obtain ⟨i5,h5,c5,m5,a5,pad5,hall5⟩ := project_step (r:=0) pad4 disjoint width (by omega) hall4
  rw [len4,wp] at c5
  have c13 : i3%2=i1%2 := by
    have w1 := Nat.mod_mod_of_dvd (k-1) (show 2 ∣ 40+12*t by omega)
    have w3 := Nat.mod_mod_of_dvd (k-1) (show 2 ∣ 38+12*t by omega)
    clear * - c3 c1 w1 w3
    omega
  have c15 : i5%4=i1%4 := by
    have w1 := Nat.mod_mod_of_dvd (k-1) (show 4 ∣ 40+12*t by omega)
    have w5 := Nat.mod_mod_of_dvd (k-1) (show 4 ∣ 36+12*t by omega)
    clear * - c5 c1 w1 w5
    omega
  have c25 : i5%3=i2%3 := by
    have w2 := Nat.mod_mod_of_dvd (k-1) (show 3 ∣ 39+12*t by omega)
    have w5 := Nat.mod_mod_of_dvd (k-1) (show 3 ∣ 36+12*t by omega)
    clear * - c5 c2 w2 w5
    omega
  exact OMA.core i1 (len0 ▸ h1) (marks m1) i2 (len1 ▸ h2) (marks m2)
    i3 (len2 ▸ h3) c13 (marks m3) i4 (len3 ▸ h4) (marks m4)
    i5 (len4 ▸ h5) c15 c25 (marks m5)

/-- Every power of four from 64 onwards refutes the proposed classification. -/
theorem bad_powers (e : ℕ) : ¬ Good (4^(e+3)) := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, 4^(e+3)=40+12*t := by
    induction e with
    | zero => exact ⟨2,by decide⟩
    | succ e ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨10+4*t,?_⟩
      rw [show e+1+3=(e+3)+1 by omega,pow_succ,ht]
      omega
  rw [ht]
  exact bad_family t

end JosephusLift

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a119485.main) := by
  intro h
  exact JosephusLift.bad_powers 0 ((h 64 (by decide)).mpr (Or.inl ⟨6,by decide⟩))
