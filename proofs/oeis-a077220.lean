import OMAStatements.S_oeis_a077220

namespace TriWalk
open OMA.S_oeis_a077220

def T : ℕ → ℕ
  | 0 => 0
  | n+1 => T n + (n+1)

theorem double_T (i : ℕ) : 2*T i = i*(i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [T]; nlinarith

theorem T_le_self (i : ℕ) : i ≤ T i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [T]

theorem T_strict : StrictMono T :=
  strictMono_nat_of_lt_succ fun n => by simp [T]

theorem triangular_iff (x : ℕ) : isTriangular x ↔ ∃ i, x=T i := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i, by have := double_T i; omega⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,double_T i⟩

noncomputable def used (n : ℕ) : Finset ℕ := ((step^[n]) (1,{1})).2

theorem state (n : ℕ) : ((step^[n]) (1,{1})) = (a n,used n) := rfl

theorem next_state (n : ℕ) : (a (n+1),used (n+1)) = step (a n,used n) := by
  rw [←state (n+1), Function.iterate_succ_apply', state n]

theorem used_succ (n : ℕ) : used (n+1)=insert (a (n+1)) (used n) := by
  have ha := congrArg Prod.fst (next_state n)
  have hb := congrArg Prod.snd (next_state n)
  simpa only [Prod.snd,step] using hb.trans (congrArg (fun k => insert k (used n)) ha.symm)

def eligible (n z : ℕ) : Prop := 1≤z ∧ z∉used n ∧ isTriangular (a n+z)

private theorem exists_eligible (n : ℕ) : ∃ z, eligible n z := by
  let M := (used n).sup id
  let i := a n+M+2
  have hi := T_le_self i
  have hx : a n+M+2 ≤ T i := hi
  refine ⟨T i-a n, by omega, ?_, (triangular_iff _).2 ⟨i,by omega⟩⟩
  intro h
  have hh : T i-a n ≤ M := Finset.le_sup (f := id) h
  omega

theorem next_info (n : ℕ) : eligible n (a (n+1)) ∧
    ∀ z, eligible n z → a (n+1) ≤ z := by
  have h : a (n+1)=sInf {z | eligible n z} := congrArg Prod.fst (next_state n)
  rw [h]
  exact ⟨Nat.sInf_mem (exists_eligible n), fun z hz => Nat.sInf_le hz⟩

theorem a_pos (n : ℕ) : 0<a n := by
  cases n with
  | zero => decide +kernel
  | succ n => exact (next_info n).1.1

theorem used_iff (n z : ℕ) : z∈used n ↔ ∃ j ≤ n, a j=z := by
  induction n with
  | zero => simp [used,a,eq_comm]
  | succ n ih =>
      rw [used_succ,Finset.mem_insert,ih]
      constructor
      · rintro (rfl | ⟨j,hj,rfl⟩)
        · exact ⟨_,le_rfl,rfl⟩
        · exact ⟨j,by omega,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        rcases eq_or_lt_of_le hj with rfl | hj
        · exact .inl rfl
        · exact .inr ⟨j,by omega,rfl⟩

theorem a_inj : Function.Injective a := by
  have hlt {i j : ℕ} (hij : i<j) : a i ≠ a j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    intro h
    exact (next_info k).1.2.1 ((used_iff _ _).2 ⟨i,by omega,h⟩)
  intro i j h
  rcases lt_trichotomy i j with h'|h'|h'
  · exact False.elim (hlt h' h)
  · exact h'
  · exact False.elim (hlt h' h.symm)

def S : Set ℕ := Set.range a

theorem successor_le_of_missing {z n : ℕ} (hz : z ∉ S) (hp : 0<z)
    (h : isTriangular (a n+z)) : a (n+1)<z := by
  have hmem : z∉used n := fun hz' => by
    obtain ⟨j,_,hj⟩ := (used_iff _ _).1 hz'
    exact hz ⟨j,hj⟩
  have hle := (next_info n).2 z ⟨hp,hmem,h⟩
  exact lt_of_le_of_ne hle fun he => hz ⟨n+1, he⟩

end TriWalk

namespace TriWalk
open OMA.S_oeis_a077220
open Finset
open scoped BigOperators
noncomputable section
open Classical

def cut (P : Set ℕ) (l u : ℕ) : Finset ℕ := (Ico l u).filter (· ∈ P)
def cnt (P : Set ℕ) (l u : ℕ) : ℕ := (cut P l u).card
def A (n : ℕ) := cnt S 1 (n+1)
def B (n : ℕ) := cnt Sᶜ 1 (n+1)

@[simp] theorem mem_cut {P : Set ℕ} {l u x : ℕ} :
    x∈cut P l u ↔ l≤x ∧ x<u ∧ x∈P := by
  simp [cut,and_assoc]

theorem cnt_mono (P : Set ℕ) {l u l' u' : ℕ} (hl : l'≤l) (hu : u≤u') :
    cnt P l u ≤ cnt P l' u' := by
  apply card_le_card
  intro x hx
  simp only [mem_cut] at *
  exact ⟨by omega,by omega,hx.2.2⟩

theorem cnt_add (P : Set ℕ) {l v u : ℕ} (hl : l≤v) (hu : v≤u) :
    cnt P l u = cnt P l v + cnt P v u := by
  unfold cnt cut
  rw [← Ico_union_Ico_eq_Ico hl hu,filter_union,card_union_of_disjoint]
  exact (Ico_disjoint_Ico_consecutive l v u).mono (filter_subset _ _) (filter_subset _ _)

theorem cnt_compl (P : Set ℕ) (l u : ℕ) : cnt P l u + cnt Pᶜ l u = u-l := by
  simpa [cnt,cut] using card_filter_add_card_filter_not (s:=Ico l u) (p:=fun x => x∈P)

theorem A_mono : Monotone A := fun _ _ h => cnt_mono _ le_rfl (by omega)
theorem B_mono : Monotone B := fun _ _ h => cnt_mono _ le_rfl (by omega)

theorem AB (n : ℕ) : A n + B n = n := by simpa [A,B] using cnt_compl S 1 (n+1)
theorem A_le (n : ℕ) : A n ≤ n := Nat.le.intro (AB n)

def row (y : ℕ) : ℕ := Nat.find (show ∃ i, y<T i from ⟨y+1,by have := T_le_self (y+1); omega⟩)

theorem row_hi (y : ℕ) : y<T (row y) := by unfold row; exact Nat.find_spec (p := fun i => y < T i) _
theorem row_lo {y i : ℕ} (h : i<row y) : T i≤y := by
  by_contra! hh
  exact (Nat.find_min _ h) hh

theorem row_pos (y : ℕ) : 0<row y := by
  have h := row_hi y
  by_contra! hz
  have : row y=0 := by omega
  simp [this,T] at h

theorem row_bounds (y : ℕ) : T (row y-1) ≤ y ∧ y<T (row y) :=
  ⟨row_lo (by have := row_pos y; omega),row_hi _⟩

theorem row_eq {y i : ℕ} (hlo : T i ≤ y) (hhi : y<T (i+1)) : row y=i+1 := by
  have h1 : row y ≤ i+1 := Nat.find_min' _ hhi
  have h2 := row_hi y
  by_contra! hh
  have h3 := T_strict.monotone (show row y ≤ i by omega)
  omega

theorem row_mono : Monotone row := by
  intro x y h
  exact Nat.find_min' _ (lt_of_le_of_lt h (row_hi y))

def firstNB (y : ℕ) := T (row y)-y
def secondNB (y : ℕ) := firstNB y+row y+1

theorem first_pos (y : ℕ) : 0<firstNB y := by
  unfold firstNB
  have := row_hi y
  omega

theorem first_le (y : ℕ) : firstNB y≤row y := by
  have hr := row_bounds y
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (row_pos y).ne'
  unfold firstNB
  simp [hi,T] at hr ⊢
  omega

theorem first_tri (y : ℕ) : isTriangular (y+firstNB y) := by
  apply (triangular_iff _).2
  exact ⟨row y, by unfold firstNB; have := row_hi y; omega⟩

theorem second_tri (y : ℕ) : isTriangular (y+secondNB y) := by
  apply (triangular_iff _).2
  exact ⟨row y+1,by unfold secondNB firstNB; rw [T]; have := row_hi y; omega⟩

theorem first_min {x y : ℕ} (hx : 0<x) (htri : isTriangular (y+x)) : firstNB y≤x := by
  obtain ⟨i,hi⟩ := (triangular_iff _).1 htri
  have hh := T_strict.monotone (show row y ≤ i from Nat.find_min' _ (by omega))
  unfold firstNB
  omega

theorem first_visited {y : ℕ} (hy : y∈S) : firstNB y∈S := by
  obtain ⟨n,rfl⟩ := hy
  by_contra h
  have h1 := successor_le_of_missing h (first_pos _) (first_tri _)
  have h2 := first_min (a_pos _) (next_info n).1.2.2
  omega

theorem row_holes (i : ℕ) :
    B (i+1) ≤ cnt Sᶜ (T i) (T (i+1)) := by
  unfold B cnt
  apply card_le_card_of_injOn (fun r => T (i+1)-r)
  · intro r hr
    obtain ⟨hr0,hr1,hm⟩ := mem_cut.mp hr
    have hrow : T (i+1)= T i+(i+1) := rfl
    have h0 : T i≤T (i+1)-r := by omega
    have h1 : T (i+1)-r<T (i+1) := by omega
    refine mem_cut.mpr ⟨h0,h1,?_⟩
    intro hy
    have hf := first_visited hy
    have hh : firstNB (T (i+1)-r)=r := by
      unfold firstNB
      rw [row_eq h0 h1]
      omega
    exact hm (hh ▸ hf)
  · intro r hr s hs h
    simp only [Finset.mem_coe,mem_cut] at hr hs
    have hrow : T (i+1)= T i+(i+1) := rfl
    dsimp at h
    omega

end
end TriWalk

namespace TriWalk
open OMA.S_oeis_a077220
open Finset
open scoped BigOperators
noncomputable section
open Classical

theorem sum_rows {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ Ico j k, B (i+1) ≤ cnt Sᶜ (T j) (T k) := by
  induction k, hjk using Nat.le_induction with
  | base => simp [cnt, cut]
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, cnt_add _ (T_strict.monotone hk)
      (T_strict.monotone (Nat.le_succ k))]
    exact Nat.add_le_add ih (row_holes k)

theorem sum_row_width {j k : ℕ} (hjk : j ≤ k) :
    T j + ∑ i ∈ Ico j k, (i+1) = T k := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [sum_Ico_succ_top hk,←Nat.add_assoc,ih,T]

theorem hole_one {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) (hx : m ∉ S) : 1 ≤ B n := by
  have h : m ∈ cut Sᶜ 1 (n+1) := mem_cut.mpr ⟨hm,by omega,hx⟩
  exact card_pos.mpr ⟨_,h⟩

theorem holes_lower {m : ℕ} (hm : 1 ≤ m) (hx : m ∉ S) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ n, m ≤ n → n+4 ≤ Q*B n := by
  have h1 : 1 ∈ S := ⟨0,rfl⟩
  have hm2 : 2 ≤ m := by
    by_contra! h
    have h' : m=1 := by omega
    exact hx (h' ▸ h1)
  let M := T m + 10*m+100
  let Q := T (M+2)+5
  have hQ : 0 < Q := by dsimp [Q]; omega
  refine ⟨Q,hQ,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hmn
    by_cases hb : n+4 ≤ Q
    · have hp := hole_one hm hmn hx
      exact hb.trans (Nat.le_mul_of_pos_right Q hp)
    have hrow := row_bounds n
    have hrow0 := row_pos n
    let k := row n-1
    have hk1 : row n = k+1 := by dsimp [k]; omega
    have hkT : T k ≤ n := hrow.1
    have hnT : n < T k+(k+1) := by simpa only [hk1,T] using hrow.2
    have hM : M < k := by
      by_contra! h
      have h' := T_strict.monotone (show k+1 ≤ M+2 by omega)
      have ht : T (k+1)=T k+(k+1) := rfl
      dsimp [Q] at hb
      omega
    have hk2 : 2 ≤ k := by dsimp [M] at hM; omega
    have hkn : k < n := by
      have hh := double_T k
      nlinarith [Nat.mul_le_mul_right k hk2]
    have hjk : m-1 ≤ k := by dsimp [M] at hM; omega
    have hlow : 1 ≤ T (m-1) := by have := T_le_self (m-1); omega
    have hbnd : ∑ i ∈ Ico (m-1) k, B (i+1) ≤ B n :=
      (sum_rows hjk).trans (cnt_mono _ hlow (by omega))
    have hbulk : ∑ i ∈ Ico (m-1) k, (i+1+4) ≤ Q*B n := by
      calc
        _ ≤ ∑ i ∈ Ico (m-1) k, Q*B (i+1) := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hlo,hhi⟩ := mem_Ico.mp hi
          exact ih (i+1) (by omega) (by omega)
        _ = _ := (mul_sum _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left Q hbnd
    rw [sum_add_distrib] at hbulk
    simp only [sum_const, Nat.card_Ico, smul_eq_mul] at hbulk
    have hw := sum_row_width hjk
    have hsmall := T_strict.monotone (show m-1 ≤ m by omega)
    dsimp [M] at hM
    omega

theorem whole_row_holes {m Q j k : ℕ} (h : ∀ n, m ≤ n → n+4 ≤ Q*B n)
    (hmj : m ≤ j+1) (hjk : j ≤ k) : T k ≤ T j + Q*cnt Sᶜ (T j) (T k) := by
  have hle : ∑ i ∈ Ico j k, (i+1) ≤ Q * cnt Sᶜ (T j) (T k) := by
    calc
      _ ≤ ∑ i ∈ Ico j k, Q*B (i+1) := by
        apply sum_le_sum
        intro i hi
        have hj := (mem_Ico.mp hi).1
        have h' := h (i+1) (by omega)
        omega
      _ = _ := (mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left Q (sum_rows hjk)
  have hw := sum_row_width hjk
  omega

theorem hole_interval {m Q : ℕ} (h : ∀ n, m ≤ n → n+4 ≤ Q*B n)
    (l u : ℕ) (hlu : l ≤ u) :
    u-l ≤ Q*cnt Sᶜ l u + 2*row u + T m + 2 := by
  let j := max m (row l)
  let k := row u-1
  have h1 := row_bounds l
  have h2 := row_bounds u
  have hr := row_mono hlu
  have hru := row_pos u
  have hk : row u = k+1 := by dsimp [k]; omega
  have he : u < T k + (k+1) := by simpa only [hk,T] using h2.2
  have hlo : l ≤ T j := (Nat.le_of_lt h1.2).trans (T_strict.monotone (le_max_right _ _))
  have hhi : T k ≤ u := h2.1
  have hleft : T j ≤ l+row u + T m := by
    by_cases hml : m ≤ row l
    · have hj : j=row l := max_eq_right hml
      have hf := first_le l
      unfold firstNB at hf
      rw [hj]
      omega
    · have hj : j=m := max_eq_left (by omega)
      rw [hj]
      omega
  by_cases hjk : j ≤ k
  · have hw := whole_row_holes h (show m ≤ j+1 by dsimp [j]; omega) hjk
    have hu' := Nat.mul_le_mul_left Q (cnt_mono Sᶜ hlo hhi)
    omega
  · have hT := T_strict.monotone (show k ≤ j by omega)
    omega

end
end TriWalk

namespace TriWalk
open OMA.S_oeis_a077220
open Finset
open scoped BigOperators
noncomputable section
open Classical

def after (y : ℕ) := a (Function.invFun a y + 1)
theorem after_a (n : ℕ) : after (a n)=a (n+1) := by
  rw [after,Function.leftInverse_invFun a_inj n]

theorem after_inj : S.InjOn after := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ h
  simp only [after_a] at h
  have := a_inj h
  congr 1
  omega

theorem after_small {z y : ℕ} (hy : y ∈ S) (hz : z ∉ S)
    (hp : 0<z) (htri : isTriangular (y+z)) : after y < z := by
  obtain ⟨n,rfl⟩ := hy
  rw [after_a]
  exact successor_le_of_missing hz hp htri

theorem pair_sum (k : ℕ) : A (T k) ≤ 2*k+2 +
    ∑ r ∈ cut S 1 (k+1), cnt S (2*r+1) (r+k+2) := by
  let rows := cut S 0 (T k)
  let good := rows.filter (fun y => secondNB y ∈ S)
  let bad := rows.filter (fun y => secondNB y ∉ S)
  have hr {y} (hy : y ∈ rows) : row y ≤ k :=
    Nat.find_min' (p := fun i => y<T i) _ (mem_cut.mp hy).2.1
  have hbad : bad.card ≤ 2*k+1 := by
    rw [←card_range (2*k+1)]
    apply card_le_card_of_injOn after
    · intro y hy
      obtain ⟨hm,hn⟩ := mem_filter.mp hy
      have hp := after_small (mem_cut.mp hm).2.2 hn
        (show 0<secondNB y by simp [secondNB]) (second_tri y)
      have hh := hr hm
      have hf := first_le y
      unfold secondNB at hp
      exact mem_range.mpr (by omega)
    · exact after_inj.mono (fun y hy => (mem_cut.mp (mem_filter.mp hy).1).2.2)
  let target := (cut S 1 (k+1)).sigma fun r => cut S (2*r+1) (r+k+2)
  have hgood : good.card ≤ target.card := by
    apply card_le_card_of_injOn (fun y => (⟨firstNB y,secondNB y⟩ : Σ _ : ℕ, ℕ))
    · intro y hy
      obtain ⟨hm,hs⟩ := mem_filter.mp hy
      have hf := first_le y
      have hp := first_pos y
      have hh := hr hm
      change (⟨firstNB y,secondNB y⟩ : Σ _ : ℕ, ℕ) ∈ target
      apply mem_sigma.mpr
      dsimp only
      refine ⟨mem_cut.mpr ⟨hp,by omega,first_visited (mem_cut.mp hm).2.2⟩,?_⟩
      exact mem_cut.mpr ⟨by dsimp [secondNB]; omega,by dsimp [secondNB]; omega,hs⟩
    · intro y hy z hz h
      have h1 : firstNB y=firstNB z := congrArg Sigma.fst h
      have h2 : secondNB y=secondNB z := congrArg (fun w : Σ _ : ℕ, ℕ => w.2) h
      have hi : row y=row z := by unfold secondNB at h2; omega
      unfold firstNB at h1
      rw [hi] at h1
      have ha := row_hi y
      have hb := row_hi z
      rw [hi] at ha
      omega
  have ht : target.card=∑ r ∈ cut S 1 (k+1),cnt S (2*r+1) (r+k+2) := card_sigma _ _
  have hrows : good.card + bad.card=rows.card := card_filter_add_card_filter_not _
  have hcnt : A (T k) ≤ rows.card+1 := by
    have hh := cnt_mono S (show 0≤1 by omega) (show T k+1≤T k+1 by omega)
    rw [cnt_add S (show 0 ≤ T k by omega) (show T k ≤ T k+1 by omega)] at hh
    have hd := cnt_compl S (T k) (T k+1)
    change A (T k) ≤ rows.card + 1
    change A (T k) ≤ rows.card + cnt S (T k) (T k+1) at hh
    omega
  omega

theorem pair_crude (k : ℕ) : A (T k) ≤ 2*k+2 + A k*A (2*k+1) := by
  apply (pair_sum k).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _r ∈ cut S 1 (k+1), A (2*k+1) := by
      apply sum_le_sum
      intro r hr
      have h := mem_cut.mp hr
      apply cnt_mono S (by omega) (by omega)
    _ = _ := by simp [A,cnt]

theorem sum_weights (k : ℕ) :
    (∑ r ∈ cut S 1 (k+1), (k+1-r)) = ∑ i ∈ Icc 1 k, A i := by
  let t := Icc 1 k
  let s := cut S 1 (k+1)
  let rr := fun (r i : ℕ) => r ≤ i
  have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=s) (t:=t) (r:=rr)
  calc
    _ = ∑ r ∈ s,(t.bipartiteAbove rr r).card := by
      apply sum_congr rfl
      intro r hr
      have hp := mem_cut.mp hr
      have hset : t.bipartiteAbove rr r=Ico r (k+1) := by
        ext i
        simp [t,rr]
        omega
      simp [hset]
    _ = _ := eq
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have hp : 1 ≤ i ∧ i ≤ k := mem_Icc.mp hi
      have hset : s.bipartiteBelow rr i=cut S 1 (i+1) := by
        ext r
        simp only [s,rr,mem_bipartiteBelow,mem_cut]
        constructor
        · rintro ⟨⟨a,_,b⟩,c⟩
          exact ⟨a,by omega,b⟩
        · rintro ⟨a,b,c⟩
          exact ⟨⟨a,by omega,c⟩,by omega⟩
      rw [hset]
      rfl

theorem pair_weighted {m Q : ℕ} (hQ : 0<Q)
    (h : ∀ n, m≤n → n+4≤Q*B n) (k : ℕ) :
    Q*A (T k) ≤ (Q-1)*(∑ i ∈ Icc 1 k,A i) +
      Q*(2*k+2) + k*(2*row (2*k+2)+T m+2) := by
  let E := 2*row (2*k+2)+T m+2
  have hcard := A_le k
  change (cut S 1 (k+1)).card ≤ k at hcard
  have hsum : ∑ r ∈ cut S 1 (k+1), Q * cnt S (2*r+1) (r+k+2) ≤
      ∑ r ∈ cut S 1 (k+1), ((Q-1)*(k+1-r)+E) := by
    apply sum_le_sum
    intro r hr
    have hp := mem_cut.mp hr
    have hb := hole_interval h (2*r+1) (r+k+2) (by omega)
    have hcomp := cnt_compl S (2*r+1) (r+k+2)
    have hl : r+k+2-(2*r+1)=k+1-r := by omega
    have hy := row_mono (show r+k+2≤2*k+2 by omega)
    have hnat : Q=Q-1+1 := by omega
    dsimp [E]
    rw [hl] at hcomp hb
    nlinarith only [hb,hcomp,congrArg (fun n : ℕ => Q*n) hcomp,
      congrArg (fun n : ℕ => n*(k+1-r)) hnat,hy]
  have hle := Nat.mul_le_mul_left Q (pair_sum k)
  rw [Nat.mul_add, mul_sum] at hle
  rw [sum_add_distrib, ←mul_sum, ←mul_sum, sum_weights] at hsum
  rw [←mul_sum] at hle
  simp only [sum_const,smul_eq_mul] at hsum
  have herr := Nat.mul_le_mul_right E hcard
  dsimp [E] at *
  omega

end
end TriWalk

namespace TriWalk
open OMA.S_oeis_a077220
open Finset
open scoped BigOperators
noncomputable section
open Classical

def slope (b : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (A n : ℝ) ≤ b*n+C

theorem row_sq (x : ℕ) : (row x)^2 ≤ 4*x+1 := by
  have h := (row_bounds x).1
  have h0 := row_pos x
  let r := row x-1
  have he : row x = r+1 := by dsimp [r]; omega
  have ht := double_T r
  have hp := Nat.mul_le_mul_left r (show 1 ≤ r+1 by omega)
  change T r ≤ x at h
  rw [he]
  nlinarith

theorem tri_slack (x : ℕ) : T (row x) ≤ x+row x := by
  have h := first_le x
  unfold firstNB at h
  omega

theorem interval_weight (k : ℕ) : ∑ i ∈ Icc 1 k,i = T k := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    rw [sum_Icc_succ_top (show 1 ≤ k+1 by omega),ih,T]

private theorem absorb (D e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, D*x ≤ e*x^2 + C := by
  refine ⟨D^2/(4*e),by positivity,fun x => ?_⟩
  have h := sq_nonneg (2*e*x-D)
  field_simp [he.ne']
  nlinarith

theorem slope_shrink {m Q : ℕ} (hQ : 0 < Q) (h : ∀ n, m ≤ n → n+4 ≤ Q*B n)
    {b : ℝ} (hb : 0 < b) (hs : slope b) : slope ((1-1/(2*(Q:ℝ)))*b) := by
  obtain ⟨C,hC,hA⟩ := hs
  let q := (Q:ℝ)
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast hQ
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let e := b/16
  have he : 0 < e := by dsimp [e]; positivity
  let D := (q-1)*b + (q-1)*C + 2*q + T m + 2 + 8/e
  obtain ⟨C',hC',hlinear⟩ := absorb D e he
  let K := (2*q + 9/e + C' + 2*e)/q
  refine ⟨K, by dsimp [K]; positivity,?_⟩
  intro n
  let k := row n
  let z := row (2*k+2)
  have sumB : (∑ i ∈ Icc 1 k,(A i:ℝ)) ≤ b*T k+C*k := by
    calc
      _ ≤ ∑ i ∈ Icc 1 k,(b*(i:ℝ)+C) := sum_le_sum fun i _ => hA i
      _ = _ := by
        rw [sum_add_distrib,←mul_sum]
        have hcast : (∑ i ∈ Icc 1 k,(i:ℝ)) = T k := by rw [←Nat.cast_sum,interval_weight]
        rw [hcast]
        simp [Nat.card_Icc]
        ring
  have hnat := pair_weighted hQ h k
  have hcast : q*(A (T k):ℝ) ≤ (q-1)*(∑ i ∈ Icc 1 k,(A i:ℝ))+
      q*(2*k+2)+(k:ℝ)*(2*z+T m+2) := by
    dsimp [q,z]
    have hz := (Nat.cast_le (α:=ℝ)).mpr hnat
    push_cast [Nat.cast_sub (show 1 ≤ Q by omega)] at hz
    exact hz
  have hA0 : (A n:ℝ) ≤ A (T k) := by
    exact_mod_cast A_mono (row_hi n).le
  have ht : (T k:ℝ) ≤ n+k := by exact_mod_cast tri_slack n
  have hk : (k:ℝ)^2 ≤ 4*n+1 := by exact_mod_cast row_sq n
  have hz : (z:ℝ)^2 ≤ 8*k+9 := by
    have ht := row_sq (2*k+2)
    dsimp [z]
    exact_mod_cast (show (row (2*k+2))^2 ≤ 8*k+9 by omega)
  have hcross : 2*(k:ℝ)*z ≤ e*(k:ℝ)^2+(z:ℝ)^2/e := by
    have hh := sq_nonneg (e*(k:ℝ)-z)
    field_simp [he.ne']
    nlinarith
  have hz' := div_le_div_of_nonneg_right hz he.le
  have hL := hlinear (k:ℝ)
  have htri := mul_le_mul_of_nonneg_left ht (show 0 ≤ (q-1)*b by positivity)
  have hsum := mul_le_mul_of_nonneg_left sumB (show 0 ≤ q-1 by linarith)
  have hbase := mul_le_mul_of_nonneg_left hA0 hqp.le
  have hkk := mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*e by positivity)
  have hbound : q*(A n:ℝ) ≤ (q-1/2)*b*n + (2*q+9/e+C'+2*e) := by
    dsimp [D] at hL
    have heq : 16*e=b := by dsimp [e]; ring
    have hne := congrArg (fun w : ℝ => w*(n:ℝ)) heq
    simp only [div_eq_mul_inv] at hcross hz' hL ⊢
    nlinarith only [hbase,hcast,hsum,htri,hcross,hz',hL,hkk,hne]
  dsimp only [K]
  change (A n:ℝ) ≤ (1-1/(2*q))*b*n+(2*q+9/e+C'+2*e)/q
  apply le_of_mul_le_mul_left (a:=q) ?_ hqp
  field_simp [hqp.ne'] at hbound ⊢
  nlinarith

theorem small_counts {m Q : ℕ} (hQ : 0 < Q) (h : ∀ n, m ≤ n → n+4 ≤ Q*B n) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (A n:ℝ) ≤ ε*n := by
  let θ := 1-1/(2*(Q:ℝ))
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hθp : 0 < θ := by
    dsimp [θ]
    have := (div_lt_one (show 0 < 2*(Q:ℝ) by positivity)).mpr (by linarith : (1:ℝ) < 2*Q)
    linarith
  have hθ1 : θ < 1 := sub_lt_self _ (show 0 < 1/(2*(Q:ℝ)) by positivity)
  have hall (k : ℕ) : slope (θ^k) := by
    induction k with
    | zero =>
      refine ⟨0,by norm_num,fun n => ?_⟩
      simpa using (show (A n:ℝ) ≤ n by exact_mod_cast A_le n)
    | succ k ih =>
      rw [pow_succ']
      exact slope_shrink hQ h (pow_pos hθp k) ih
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity) hθ1
  obtain ⟨C,hC,hbound⟩ := hall k
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/ε)
  refine ⟨N,fun n hn => ?_⟩
  have hN' := (div_lt_iff₀ hε).mp hN
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [hbound n,mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_right hn' hε.le]

end
end TriWalk

namespace TriWalk
open OMA.S_oeis_a077220
noncomputable section

theorem root_step {n : ℕ} (hn : 100 ≤ n) :
    ∃ u : ℕ, u < n ∧ n ≤ u*u ∧ u*u ≤ 100*n ∧ A n ≤ 2*u+(A u)^2 := by
  let k := row n
  let u := 2*k+1
  have hk : k^2 ≤ 4*n+1 := row_sq n
  have hk0 : 0 < k := row_pos n
  have htk : n < T k := row_hi n
  have hd := double_T k
  have hm := A_mono htk.le
  have hb := pair_crude k
  have hkU : k ≤ u := by dsimp [u]; omega
  have hA := Nat.mul_le_mul_right (A u) (A_mono hkU)
  have hu : u*u ≤ 100*n := by
    dsimp [u]
    nlinarith [Nat.mul_le_mul_left k (show 1 ≤ k by omega)]
  have hut : u < n := by
    by_contra! h
    have hh := Nat.mul_le_mul h h
    by_cases he : 100=n
    · subst n
      dsimp [u] at h
      nlinarith
    · nlinarith [Nat.mul_le_mul_left n (show 101 ≤ n by omega)]
  refine ⟨u,hut,?_,hu,?_⟩
  · dsimp [u]
    nlinarith
  · dsimp [u] at hA ⊢
    nlinarith only [hb,hA,hm]

theorem power_saving (small : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (A n : ℝ) ≤ ε*n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, (A n:ℝ) ≤ (n:ℝ)^(1-δ) := by
  obtain ⟨N₀,hN₀⟩ := small (1/800) (by norm_num)
  let N := max N₀ (16000^4+100)
  let J := N^2+1
  let δ : ℝ := 1/(J:ℝ)
  have hN : 16000^4+100 ≤ N := le_max_right _ _
  have hN0 : N₀ ≤ N := le_max_left _ _
  have hJ : 4 ≤ J := by dsimp [J]; nlinarith
  have hJp : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδle : δ ≤ 1/4 := by
    dsimp [δ]
    apply (div_le_iff₀ hJp).mpr
    have : (4:ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  let γ := 1-δ
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
  have hγ3 : 3/4 ≤ γ := by dsimp [γ]; linarith
  have hpow {n : ℕ} (hn : n ≤ J) : (n:ℝ)^δ ≤ 2 := by
    have ht : (n:ℝ) ≤ (2:ℝ)^J := by exact_mod_cast hn.trans (Nat.lt_two_pow_self.le)
    calc
      _ ≤ ((2:ℝ)^J)^δ := Real.rpow_le_rpow (by positivity) ht hδ.le
      _ = 2 := by
        rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        have h : (J:ℝ)*δ=1 := by dsimp [δ]; field_simp
        rw [h,Real.rpow_one]
  have hall (n : ℕ) : N ≤ n → (A n:ℝ) ≤ (1/400)*(n:ℝ)^γ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      by_cases hsmall : n ≤ J
      · have hb := hN₀ n (hN0.trans hn)
        have hid : (n:ℝ)^γ*(n:ℝ)^δ=(n:ℝ) := by
          rw [←Real.rpow_add hnpos]; dsimp [γ]; simp
        have h' := mul_le_mul_of_nonneg_left (hpow hsmall) (Real.rpow_nonneg hnpos.le γ)
        nlinarith
      obtain ⟨u,hun,hnu,hu2,hrec⟩ := root_step (show 100 ≤ n by omega)
      have huN : N ≤ u := by
        by_contra! hh
        have hh' := Nat.mul_le_mul hh.le hh.le
        dsimp [J] at hsmall
        nlinarith
      have huA := ih u hun huN
      have hu0 : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
      have hu2R : (u:ℝ)^2 ≤ 100*n := by exact_mod_cast (show u^2 ≤ 100*n by simpa [sq] using hu2)
      have huRoots : (u:ℝ) ≤ 10*(n:ℝ)^(1/2:ℝ) := by
        have hroot : ((n:ℝ)^(1/2:ℝ))^2=(n:ℝ) := by
          rw [←Real.rpow_natCast,←Real.rpow_mul hnpos.le]
          norm_num
        nlinarith [Real.rpow_nonneg hnpos.le (1/2:ℝ)]
      have hfourth : (16000:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
        have hn' : ((16000:ℝ)^4) ≤ n := by exact_mod_cast (show 16000^4 ≤ n by omega)
        have h' := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 16000^4) hn' (by norm_num : (0:ℝ) ≤ 1/4)
        rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 16000)] at h'
        norm_num at h'
        exact h'
      have hquarter : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/4:ℝ)=(n:ℝ)^(3/4:ℝ) := by
        rw [←Real.rpow_add hnpos]
        norm_num
      have hgn := Real.rpow_le_rpow_of_exponent_le hn1 hγ3
      have hlarge : 2*(u:ℝ) ≤ (1/800)*(n:ℝ)^γ := by
        nlinarith [mul_le_mul_of_nonneg_left hfourth (Real.rpow_nonneg hnpos.le (1/2:ℝ))]
      have hw : ((u:ℝ)^γ)^2 ≤ 100*(n:ℝ)^γ := by
        calc
          _ = ((u:ℝ)^2)^γ := by
            rw [←Real.rpow_natCast,←Real.rpow_mul hu0.le]
            conv_rhs => rw [←Real.rpow_natCast,←Real.rpow_mul hu0.le]
            congr 1; ring
          _ ≤ (100*(n:ℝ))^γ := Real.rpow_le_rpow (by positivity) hu2R hγ0.le
          _ = (100:ℝ)^γ*(n:ℝ)^γ := Real.mul_rpow (by norm_num) hnpos.le
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hnpos.le γ)
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 100) hγ1
      have ha2 := mul_self_le_mul_self (Nat.cast_nonneg (A u) : (0:ℝ) ≤ A u) huA
      have hh : (A n:ℝ) ≤ 2*u+((A u:ℝ))^2 := by exact_mod_cast hrec
      linarith only [hh,hlarge,show (A u:ℝ)^2 ≤ (1/400)^2*((u:ℝ)^γ)^2 by nlinarith only [ha2],
        hw,Real.rpow_nonneg hnpos.le γ]
  refine ⟨δ,hδ,N,fun n hn => ?_⟩
  exact (hall n hn).trans (by have := Real.rpow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) γ; linarith)

end
end TriWalk

namespace TriWalk
open OMA.S_oeis_a077220
open Finset
noncomputable section
open Classical

theorem unbounded (H : ℕ) : ∃ t, H < a t := by
  obtain ⟨y,⟨t,rfl⟩,hy⟩ := (Set.infinite_range_of_injective a_inj).exists_gt H
  exact ⟨t,hy⟩

def hit (H : ℕ) : ℕ := Nat.find (unbounded H)

theorem at_hit (H : ℕ) : H < a (hit H) := by unfold hit; exact Nat.find_spec (unbounded H)

theorem before_hit {H t : ℕ} (h : t < hit H) : a t ≤ H := by
  by_contra! hh
  exact Nat.find_min (unbounded H) h hh

theorem hit_pos {H : ℕ} (hH : 1 ≤ H) : 0 < hit H := by
  have hh := at_hit H
  have h0 : a 0=1 := rfl
  by_contra! hc
  have hz : hit H=0 := by omega
  rw [hz,h0] at hh
  omega

def src (H : ℕ) : ℕ := a (hit H-1)

theorem src_le {H : ℕ} (hH : 1 ≤ H) : src H ≤ H :=
  before_hit (by have := hit_pos hH; omega)

theorem src_next {H : ℕ} (hH : 1 ≤ H) : after (src H)=a (hit H) := by
  unfold src
  rw [after_a]
  congr 1
  have := hit_pos hH
  omega

theorem hit_le {H : ℕ} (hH : 1 ≤ H) : a (hit H) ≤ H + row (2*H) := by
  let x := src H
  let z := H+firstNB (x+H)
  have hhp := hit_pos hH
  have heq : hit H-1+1=hit H := by omega
  have hnot : z ∉ used (hit H-1) := by
    intro hu
    obtain ⟨j,hj,he⟩ := (used_iff _ _).1 hu
    have hb := before_hit (show j < hit H by omega)
    have hp := first_pos (x+H)
    dsimp [z] at he
    omega
  have htri : isTriangular (x+z) := by
    simpa [z,Nat.add_assoc] using first_tri (x+H)
  have hbound := (next_info (hit H-1)).2 z ⟨by dsimp [z]; omega,hnot,htri⟩
  rw [heq] at hbound
  have hx : x ≤ H := src_le hH
  have hu := row_mono (show x+H ≤ 2*H by omega)
  have hf := first_le (x+H)
  dsimp [z] at hbound
  omega

def sources (k : ℕ) : Finset ℕ :=
  (range k).image (fun i => src (100*k*k+100*k*i))

theorem row_scale {x k : ℕ} (hk : 0 < k) (hx : x ≤ 400*k*k) : row x ≤ 40*k := by
  apply Nat.find_min' (p:=fun i=>x < T i)
  have ht := double_T (40*k)
  nlinarith [Nat.mul_pos hk hk]

theorem bounds_threshold {k i : ℕ} (hk : 0 < k) (hi : i < k) :
    1 ≤ 100*k*k+100*k*i ∧ 100*k*k+100*k*i ≤ 200*k*k := by
  constructor
  · nlinarith [Nat.mul_pos hk hk]
  · nlinarith [Nat.mul_le_mul_left k hi.le]

theorem hit_far {k i j : ℕ} (hi : i < j) (hj : j < k) :
    a (hit (100*k*k+100*k*i)) ≤ 100*k*k+100*k*j := by
  have hk : 0 < k := by omega
  obtain ⟨hpos,hle⟩ := bounds_threshold hk (hi.trans hj)
  have h := hit_le hpos
  have hr := row_scale hk (x:=2*(100*k*k+100*k*i)) (by nlinarith)
  have hs := Nat.mul_le_mul_left k (show i+1 ≤ j by omega)
  nlinarith

theorem sources_card (k : ℕ) : (sources k).card=k := by
  unfold sources
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  simp only [Finset.mem_coe,mem_range] at hi hj
  dsimp at he
  have no {b c : ℕ} (hbc : b < c) (hck : c < k) :
      src (100*k*k+100*k*b) ≠ src (100*k*k+100*k*c) := by
    intro eq
    have h := congrArg after eq
    have hk : 0 < k := by omega
    rw [src_next (bounds_threshold hk (hbc.trans hck)).1,
        src_next (bounds_threshold hk hck).1] at h
    have h1 := hit_far hbc hck
    have h2 := at_hit (100*k*k+100*k*c)
    omega
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (no h hj he)
  · exact h
  · exact False.elim (no h hi he.symm)

theorem sources_info {x k : ℕ} (hx : x ∈ sources k) :
    x ∈ S ∧ x ≤ 200*k*k ∧ 100*k*k < after x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' := mem_range.mp hi
  have hk : 0 < k := by omega
  obtain ⟨hpos,hle⟩ := bounds_threshold hk hi'
  refine ⟨⟨_,rfl⟩,(src_le hpos).trans hle,?_⟩
  rw [src_next hpos]
  have := at_hit (100*k*k+100*k*i)
  omega

def nb (k x : ℕ) := (cut S 1 (100*k*k+1)).filter (fun u => isTriangular (x+u))

theorem T_diff_bound {r j : ℕ} : T (r+j) ≤ T r+j*(r+j+1) := by
  have h := double_T (r+j)
  have hr := double_T r
  nlinarith

theorem nb_lower {k x : ℕ} (hx : x ∈ sources k) : k ≤ (nb k x).card := by
  obtain ⟨hi,hbound,hnext⟩ := sources_info hx
  have hk : 0 < k := by
    by_contra! hz
    have he : k=0 := by omega
    simp [he,sources] at hx
  have hr := row_scale hk (x:=x) (by nlinarith)
  have hrow := row_hi x
  have hf := first_le x
  unfold firstNB at hf
  calc
    k = (range k).card := (card_range k).symm
    _ ≤ _ := ?_
  apply card_le_card_of_injOn (fun j => T (row x+j)-x)
  · intro j hj
    have hj' := mem_range.mp hj
    have hT := T_strict.monotone (show row x ≤ row x+j by omega)
    have hp : 0 < T (row x+j)-x := by omega
    have hdiff := T_diff_bound (r:=row x) (j:=j)
    have hmul := Nat.mul_le_mul (show j ≤ k by omega) (show row x+j+1 ≤ 41*k+1 by omega)
    have he : T (row x+j)-x ≤ 100*k*k := by
      have hh : T (row x+j) ≤ x+40*k + k*(41*k+1) := by omega
      have hh2 : x+40*k+k*(41*k+1) ≤ x+100*k*k := by
        nlinarith [Nat.mul_le_mul_left k (show 1 ≤ k by omega)]
      omega
    have ht : isTriangular (x+(T (row x+j)-x)) := (triangular_iff _).2 ⟨row x+j,by omega⟩
    change (T (row x+j)-x) ∈ nb k x
    apply mem_filter.mpr
    refine ⟨mem_cut.mpr ⟨hp,by omega,?_⟩,ht⟩
    by_contra hn
    have hle := after_small hi hn hp ht
    omega
  · intro i hi j hj he
    dsimp at he
    have h1 := T_strict.monotone (show row x ≤ row x+i by omega)
    have h2 := T_strict.monotone (show row x ≤ row x+j by omega)
    have h := T_strict.injective (show T (row x+i) = T (row x+j) by omega)
    omega

theorem nb_upper {k x : ℕ} (hx : x ∈ sources k) : (nb k x).card ≤ 40*k+1 := by
  obtain ⟨hi,hbound,hnext⟩ := sources_info hx
  have hk : 0 < k := by
    by_contra! hz
    have he : k=0 := by omega
    simp [he,sources] at hx
  rw [←card_range (40*k+1)]
  apply card_le_card_of_injOn (fun u => row (x+u))
  · intro u hu
    obtain ⟨hm,ht⟩ := mem_filter.mp hu
    have hh := mem_cut.mp hm
    have h := row_scale hk (x:=x+u) (by nlinarith)
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  · intro u hu v hv he
    obtain ⟨i,hi⟩ := (triangular_iff _).1 (mem_filter.mp hu).2
    obtain ⟨j,hj⟩ := (triangular_iff _).1 (mem_filter.mp hv).2
    dsimp at he
    rw [hi,hj,row_eq le_rfl (T_strict (Nat.lt_succ_self i)),
      row_eq le_rfl (T_strict (Nat.lt_succ_self j))] at he
    have hij : i=j := by omega
    rw [hij] at hi
    omega

end
end TriWalk

namespace TriWalk
open Finset
open OMA.S_oeis_a077220
noncomputable section
open Classical

def ti (v : ℕ) := row v - 1

theorem tri_value {v : ℕ} (h : isTriangular v) : T (ti v)=v := by
  obtain ⟨j,rfl⟩ := (triangular_iff _).1 h
  rw [ti,row_eq le_rfl (T_strict (Nat.lt_succ_self j))]
  simp

private theorem diff_factor {x z u : ℕ} (hx : isTriangular (x+u))
    (hz : isTriangular (z+u)) (hlt : z < x) :
    2*(x-z) = (ti (x+u)-ti (z+u))*(ti (x+u)+ti (z+u)+1) := by
  let i := ti (x+u)
  let j := ti (z+u)
  have hi : T i=x+u := tri_value hx
  have hj : T j=z+u := tri_value hz
  have hji : j < i := T_strict.lt_iff_lt.mp (by omega)
  have hxz : x-z+z=x := by omega
  have hij : i-j+j=i := by omega
  change 2*(x-z)=(i-j)*(i+j+1)
  have h1 := double_T i
  have h2 := double_T j
  rw [hi] at h1
  rw [hj] at h2
  nlinarith [congrArg (fun n : ℕ => n*(i+j+1)) hij]

theorem nb_overlap_ordered {k x z : ℕ} (hlt : z < x) :
    ((nb k x) ∩ (nb k z)).card ≤ (2*(x-z)).divisors.card := by
  apply card_le_card_of_injOn (fun u => ti (x+u)-ti (z+u))
  · intro u hu
    obtain ⟨hx,hz⟩ := mem_inter.mp hu
    have h := diff_factor (mem_filter.mp hx).2 (mem_filter.mp hz).2 hlt
    exact Nat.mem_divisors.mpr ⟨⟨_,h⟩,by omega⟩
  · intro u hu v hv heq
    obtain ⟨hxu,hzu⟩ := mem_inter.mp hu
    obtain ⟨hxv,hzv⟩ := mem_inter.mp hv
    have h1 := diff_factor (mem_filter.mp hxu).2 (mem_filter.mp hzu).2 hlt
    have h2 := diff_factor (mem_filter.mp hxv).2 (mem_filter.mp hzv).2 hlt
    dsimp at heq
    rw [←heq] at h2
    have hp : 0 < ti (x+u)-ti (z+u) := by
      by_contra! hh
      have h0 : ti (x+u)-ti (z+u)=0 := by omega
      rw [h0,Nat.zero_mul] at h1
      omega
    have hs := Nat.eq_of_mul_eq_mul_left hp (h1.symm.trans h2)
    have hj : ti (x+u)=ti (x+v) := by omega
    have hxu' := tri_value (mem_filter.mp hxu).2
    have hxv' := tri_value (mem_filter.mp hxv).2
    rw [hj] at hxu'
    omega

def divMax (k : ℕ) := (range (400*k*k+1)).sup (fun d => d.divisors.card)

theorem nb_overlap {k x z : ℕ} (hx : x ∈ sources k) (hz : z ∈ sources k) (hne : x≠z) :
    ((nb k x) ∩ (nb k z)).card ≤ divMax k := by
  have h {a b : ℕ} (ha : a ∈ sources k) (hab : b < a) :
      ((nb k a) ∩ (nb k b)).card ≤ divMax k := by
    have ha' := (sources_info ha).2.1
    have hs : 2*(a-b) < 400*k*k+1 := by
      have h1 := Nat.sub_le a b
      nlinarith
    exact (nb_overlap_ordered hab).trans (le_sup (f:=fun d : ℕ => d.divisors.card) (mem_range.mpr hs))
  rcases lt_or_gt_of_ne hne with hh | hh
  · rw [inter_comm]; exact h hz hh
  · exact h hx hh

end
end TriWalk

namespace TriWalk
open Finset
open OMA.S_oeis_a077220
open scoped BigOperators
noncomputable section
open Classical

theorem record_lower (k : ℕ) (hk : 0 < k) :
    k*k ≤ A (100*k*k)*(41+divMax k) := by
  let U := cut S 1 (100*k*k+1)
  let P := sources k
  let w (x u : ℕ) : ℕ := if u ∈ nb k x then 1 else 0
  let D (u : ℕ) := ∑ x ∈ P, w x u
  have hP : P.card=k := sources_card k
  have hU : U.card=A (100*k*k) := rfl
  have hsubset (x : ℕ) : nb k x ⊆ U := filter_subset _ _
  have hsum (x : ℕ) : ∑ u ∈ U,w x u = (nb k x).card := by
    calc
      _ = ∑ u ∈ nb k x,w x u := by
        apply (sum_subset (hsubset x) ?_).symm
        intro u _ hn
        simp [w,hn]
      _ = _ := by simp [w]
  have htwo (x z : ℕ) : ∑ u ∈ U,w x u *w z u = ((nb k x) ∩ (nb k z)).card := by
    have sub : (nb k x) ∩ (nb k z) ⊆ U := inter_subset_left.trans (hsubset x)
    calc
      _ = ∑ u ∈ (nb k x) ∩ (nb k z), w x u*w z u := by
        apply (sum_subset sub ?_).symm
        intro u hu hn
        by_cases hh : u ∈ nb k x
        · have hz : u ∉ nb k z := fun hz => hn (mem_inter.mpr ⟨hh,hz⟩)
          simp [w,hz]
        · simp [w,hh]
      _ = ∑ _u ∈ (nb k x) ∩ (nb k z), (1 : ℕ) := by
        apply sum_congr rfl
        intro u hu
        obtain ⟨ha,hb⟩ := mem_inter.mp hu
        simp [w,ha,hb]
      _ = _ := by simp
  have htotal : k*k ≤ ∑ u ∈ U,D u := by
    dsimp [D]
    rw [sum_comm]
    simp_rw [hsum]
    calc
      _ = ∑ _x ∈ P,k := by simp [hP]
      _ ≤ _ := sum_le_sum fun x hx => nb_lower hx
  have hsquare : ∑ u ∈ U, (D u)^2 =
      ∑ x ∈ P, ∑ z ∈ P, ((nb k x) ∩ (nb k z)).card := by
    simp only [D,sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by simpa only [mul_comm] using htwo x z
  have hone (x : ℕ) (hx : x ∈ P) : ∑ z ∈ P,((nb k x) ∩ (nb k z)).card ≤ 
      (40*k+1)+k*(divMax k) := by
    calc
      _ ≤ ∑ z ∈ P, ((if z=x then 40*k+1 else 0)+divMax k) := by
        apply sum_le_sum
        intro z hz
        by_cases hh : z=x
        · subst z
          simpa using (nb_upper hx).trans (Nat.le_add_right (40*k+1) (divMax k))
        · simpa [hh] using nb_overlap hx hz (Ne.symm hh)
      _ = _ := by simp [sum_add_distrib,hx,hP]
  have htop : ∑ u ∈ U,(D u)^2 ≤ k*k*(41+divMax k) := by
    rw [hsquare]
    calc
      _ ≤ ∑ _x ∈ P,((40*k+1)+k*(divMax k)) := sum_le_sum fun x hx => hone x hx
      _ ≤ _ := by simp [hP]; nlinarith [Nat.mul_le_mul_left k hk]
  have hc : (∑ u ∈ U,D u)^2 ≤ U.card*(∑ u ∈ U, (D u)^2) := sq_sum_le_card_mul_sum_sq
  rw [hU] at hc
  have hfin := (Nat.pow_le_pow_left htotal 2).trans (hc.trans
    (Nat.mul_le_mul_left (A (100*k*k)) htop))
  apply Nat.le_of_mul_le_mul_left (c:=k*k) _ (Nat.mul_pos hk hk)
  nlinarith only [hfin]

end
end TriWalk

namespace TriWalk
open Finset

private theorem succ_le_two_pow (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ]; omega

theorem divisor_power_bound (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ k ≤ (k^k)^(2^k) * n := by
  classical
  let c (p : ℕ) := if p < 2^k then k^k else 1
  have single (p e : ℕ) (hp : 2 ≤ p) : (e+1)^k ≤ c p * p^e := by
    by_cases small : p < 2^k
    · have modlt := Nat.mod_lt e hk
      have div := Nat.mod_add_div e k
      have hs : e+1 ≤ k * (e/k+1) := by rw [Nat.mul_add]; omega
      have hke : k*(e/k) ≤ e := by omega
      have hs' := hs.trans (Nat.mul_le_mul_left k (succ_le_two_pow (e/k)))
      calc
        (e+1)^k ≤ (k*2^(e/k))^k := Nat.pow_le_pow_left hs' k
        _ = k^k * 2^(k*(e/k)) := by rw [mul_pow, ← pow_mul, Nat.mul_comm (e/k) k]
        _ ≤ k^k * p^e := Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_right (by decide : 0 < 2) hke).trans (Nat.pow_le_pow_left hp e))
        _ = _ := by simp [c, small]
    · calc
        (e+1)^k ≤ (2^e)^k := Nat.pow_le_pow_left (succ_le_two_pow e) k
        _ = (2^k)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e k]
        _ ≤ p^e := Nat.pow_le_pow_left (by omega) e
        _ = _ := by simp [c,small]
  have hc : ∏ p ∈ n.primeFactors, c p ≤ (k^k)^(2^k) := by
    have ind : (n.primeFactors.filter (fun p => p < 2^k)).card ≤ 2^k := by
      simpa using (Finset.card_le_card (show n.primeFactors.filter (fun p => p < 2^k) ⊆
        Finset.range (2^k) from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2))
    simp only [c, ← Finset.prod_filter, Finset.prod_const]
    exact Nat.pow_le_pow_right (by positivity) ind
  calc
    n.divisors.card ^ k = ∏ p ∈ n.primeFactors, (n.factorization p+1)^k := by
      rw [Nat.card_divisors hn, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (c p * p^n.factorization p) :=
      Finset.prod_le_prod' (fun p hp => single p _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = (∏ p ∈ n.primeFactors, c p)*n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right n hc

end TriWalk

namespace TriWalk

theorem record_density_contra (A : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ)
    (upper : ∃ N : ℕ, ∀ n ≥ N, (A n : ℝ) ≤ (n : ℝ)^(1-δ))
    (records : ∀ k : ℕ, 1 ≤ k → k*k ≤ A (100*k*k) *
      (41 + (Finset.range (400*k*k+1)).sup (fun d : ℕ => d.divisors.card))) : False := by
  classical
  obtain ⟨N, hN⟩ := upper
  obtain ⟨u,hu⟩ := exists_nat_gt (2/δ)
  have ue : 2 < (u : ℝ)*δ := (div_lt_iff₀ hδ).mp hu
  let h := u+2
  let C := (h^h)^(2^h)
  let M := 100^h * 42^h * (4*C)
  obtain ⟨k, hkN, hkM, hk⟩ : ∃ k : ℕ, N ≤ k ∧ M < k ∧ 1 ≤ k :=
    ⟨N+M+1, by omega, by omega, by omega⟩
  let x := 100*k*k
  let I := Finset.range (400*k*k+1)
  let D := I.sup (fun d : ℕ => d.divisors.card)
  have kx : k ≤ x := by dsimp [x]; nlinarith
  have hx : 1 ≤ x := by omega
  have xN : N ≤ x := hkN.trans kx
  have xr : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hj : (A x)^h ≤ x^u := by
    have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ A x by positivity) (hN x xN) h
    have he : (1-δ)*(h : ℝ) ≤ (u : ℝ) := by dsimp [h]; push_cast; nlinarith
    have hb := Real.rpow_le_rpow_of_exponent_le xr he
    -- hh uses natural powers on real numbers, hb uses real powers.
    have hh' : (A x : ℝ)^h ≤ (x : ℝ)^(u : ℝ) := by
      calc
        _ ≤ ((x : ℝ)^(1-δ))^h := hh
        _ = (x : ℝ)^((1-δ)*(h : ℝ)) := by
          rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ ≤ _ := hb
    rw [Real.rpow_natCast] at hh'
    exact_mod_cast hh'
  have hone : 1 ∈ I := by
    apply Finset.mem_range.mpr
    nlinarith [Nat.mul_pos hk hk]
  have dpos : 1 ≤ D := by
    have := Finset.le_sup (f := fun d : ℕ => d.divisors.card) hone
    simpa [D] using this
  have dh : D^h ≤ C*(4*x) := by
    obtain ⟨d,hd,eq⟩ := Finset.exists_mem_eq_sup I ⟨1,hone⟩ (fun d : ℕ => d.divisors.card)
    have le : d ≤ 4*x := by
      have hd' := Finset.mem_range.mp hd
      dsimp [x]
      nlinarith
    change D = _ at eq
    have hn : d ≠ 0 := by rintro rfl; simp at eq; omega
    rw [eq]
    exact (divisor_power_bound h (by dsimp [h]; omega) d hn).trans (Nat.mul_le_mul_left _ le)
  have rr : k*k ≤ A x*(41+D) := records k hk
  have fac : (41+D)^h ≤ 42^h*(C*(4*x)) := by
    have b := Nat.pow_le_pow_left (show 41+D ≤ 42*D by omega) h
    rw [mul_pow] at b
    exact b.trans (Nat.mul_le_mul_left _ dh)
  have bound : x^h ≤ 100^h * (x^u * (42^h * (C*(4*x)))) := by
    calc
      x^h = 100^h * (k*k)^h := by dsimp [x]; rw [Nat.mul_assoc, mul_pow]
      _ ≤ 100^h*(A x*(41+D))^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rr h)
      _ ≤ _ := by rw [mul_pow (A x)]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hj fac)
  have endbound : x^(u+1)*x ≤ x^(u+1)*M := by
    calc
      x^(u+1)*x = x^h := by simp [h, pow_succ]
      _ ≤ _ := bound
      _ = x^(u+1)*M := by dsimp [M]; rw [pow_succ]; ring
  have endle := Nat.le_of_mul_le_mul_left endbound (show 0 < x^(u+1) from pow_pos hx _)
  exact (not_lt_of_ge endle) (hkM.trans_le kx)

end TriWalk

namespace TriWalk
open OMA.S_oeis_a077220

theorem finish (m : ℕ) (hm : 1 ≤ m) : ∃! n : ℕ, a n = m := by
  have hmem : m ∈ S := by
    by_contra hx
    obtain ⟨Q,hQ,h⟩ := holes_lower hm hx
    obtain ⟨δ,hδ,hu⟩ := power_saving (small_counts hQ h)
    exact record_density_contra A δ hδ hu (fun k hk => record_lower k hk)
  obtain ⟨n,hn⟩ := hmem
  exact ⟨n,hn,fun j hj => a_inj (hj.trans hn.symm)⟩

end TriWalk

theorem OMA.solution : type_of% @OMA.S_oeis_a077220.main := TriWalk.finish
