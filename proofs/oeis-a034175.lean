import OMAStatements.S_oeis_a034175

-- Problem: A034175: a(n) is minimal such that a(n)+a(n-1) is a square and a(n) is not in {a(0), ..., a(n-1)}.
-- Upstream: formal-conjectures statements/oeis-a034175.lean:0 (declaration OMA.S_oeis_a034175.main)
-- Credit: @Medrov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The counting and record-value argument adapts Robert Leshner (@rleshner) and
OpenAI Codex's checked proof for the triangular-sum walk A077220 (commit
35718d72e7eb7bf2bedd3f94eb7eb2b350bd2624, PR #105153):
https://github.com/lefttosolve2/open-math-agents/pull/105153 .
This file proves the square-sum conjecture of Dean Hickerson, A034175.
The parity-sensitive counting argument uses the square-block reflection and
arithmetic-progression observations of @umarsxlim in the public A034175 brief:
https://lefttosolve.com/p/oeis-a034175/agent.txt .
-/

/-!
Square-sum adaptation of Robert Leshner (@rleshner) and OpenAI Codex's triangular-walk
proof, PR #105153, https://github.com/lefttosolve2/open-math-agents/pull/105153 .
The square-block reflection was also described by @umarsxlim in the A034175
agent brief, https://lefttosolve.com/p/oeis-a034175/agent.txt .
-/
namespace SquareWalk
open OMA.S_oeis_a034175

def T (i : ℕ) : ℕ := i^2

theorem T_next (i : ℕ) : T (i+1) = T i + 2*i+1 := by unfold T; ring

theorem T_le_self (i : ℕ) : i ≤ T i := by cases i with | zero => decide | succ j => unfold T; nlinarith

theorem T_strict : StrictMono T := strictMono_nat_of_lt_succ fun i => by rw [T_next]; omega

theorem square_iff (x : ℕ) : IsSquare x ↔ ∃ i, x=T i := by simp [IsSquare,T,pow_two]

noncomputable def used (n : ℕ) : Finset ℕ := (L n).toFinset

private theorem list_next (n : ℕ) : L (n+1) = L n ++ [a (n+1)] := by
  simp [a,L]

theorem used_succ (n : ℕ) : used (n+1)=insert (a (n+1)) (used n) := by
  ext z
  simp [used,list_next,or_comm]

def eligible (n z : ℕ) : Prop := 1≤z ∧ z∉used n ∧ IsSquare (a n+z)

private theorem zero_mem (n : ℕ) : 0 ∈ used n := by
  induction n with
  | zero => decide +kernel
  | succ n ih => rw [used_succ]; exact Finset.mem_insert_of_mem ih

private theorem exists_eligible (n : ℕ) : ∃ z, eligible n z := by
  let M := (used n).sup id
  let i := a n+M+2
  have hi := T_le_self i
  have hx : a n+M+2 ≤ T i := hi
  refine ⟨T i-a n, by omega, ?_, (square_iff _).2 ⟨i,by omega⟩⟩
  intro h
  have hh : T i-a n ≤ M := Finset.le_sup (f := id) h
  omega

theorem next_info (n : ℕ) : eligible n (a (n+1)) ∧
    ∀ z, eligible n z → a (n+1) ≤ z := by
  have eqn : {m : ℕ | IsSquare (m + a n) ∧ m ∉ L n} = {m | eligible n m} := by
    ext m
    simp only [Set.mem_ofPred_eq,eligible,used,List.mem_toFinset,add_comm m (a n)]
    constructor
    · rintro ⟨hs,hn⟩
      have h0 : 0 ∈ L n := List.mem_toFinset.mp (zero_mem n)
      exact ⟨by by_contra! h; exact hn ((show m=0 by omega) ▸ h0),hn,hs⟩
    · rintro ⟨_,hn,hs⟩; exact ⟨hs,hn⟩
  have h : a (n+1)=sInf {z | eligible n z} := by
    change (L n ++ [sInf {m : ℕ | IsSquare (m + a n) ∧ m ∉ L n}]).getLastD 0 = _
    simp [eqn]
  rw [h]
  exact ⟨Nat.sInf_mem (exists_eligible n), fun z hz => Nat.sInf_le hz⟩

theorem used_iff (n z : ℕ) : z∈used n ↔ ∃ j ≤ n, a j=z := by
  induction n with
  | zero => simp [used,a,L,eq_comm]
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
    (h : IsSquare (a n+z)) : a (n+1)<z := by
  have hmem : z∉used n := fun hz' => by
    obtain ⟨j,_,hj⟩ := (used_iff _ _).1 hz'
    exact hz ⟨j,hj⟩
  have hle := (next_info n).2 z ⟨hp,hmem,h⟩
  exact lt_of_le_of_ne hle fun he => hz ⟨n+1, he⟩

end SquareWalk

namespace SquareWalk
open OMA.S_oeis_a034175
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
def secondNB (y : ℕ) := firstNB y+2*row y+1

theorem first_pos (y : ℕ) : 0<firstNB y := by
  unfold firstNB
  have := row_hi y
  omega

theorem first_le (y : ℕ) : firstNB y≤2*row y-1 := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (row_pos y).ne'
  have hr := (row_bounds y).1
  rw [hi,Nat.succ_sub_one] at hr
  unfold firstNB
  rw [hi,T_next]
  omega

theorem first_tri (y : ℕ) : IsSquare (y+firstNB y) := by
  apply (square_iff _).2
  exact ⟨row y, by unfold firstNB; have := row_hi y; omega⟩

theorem second_tri (y : ℕ) : IsSquare (y+secondNB y) := by
  apply (square_iff _).2
  exact ⟨row y+1,by unfold secondNB firstNB; rw [T_next]; have := row_hi y; omega⟩

theorem first_min {x y : ℕ} (hx : 0<x) (htri : IsSquare (y+x)) : firstNB y≤x := by
  obtain ⟨i,hi⟩ := (square_iff _).1 htri
  have hh := T_strict.monotone (show row y ≤ i from Nat.find_min' _ (by omega))
  unfold firstNB
  omega

theorem first_visited {y : ℕ} (hy : y∈S) : firstNB y∈S := by
  obtain ⟨n,rfl⟩ := hy
  by_contra h
  have h1 := successor_le_of_missing h (first_pos _) (first_tri _)
  have h2 := first_min (next_info n).1.1 (next_info n).1.2.2
  omega

theorem reflect_missing (i r : ℕ) (hr : 0<r) (hw : r≤2*i+1) (hm : r∉S) :
    (i+1)^2-r∉S := by
  intro hy
  have hT := T_next i
  change T (i+1)-r ∈ S at hy
  have hlo : T i ≤ T (i+1)-r := by omega
  have hhi : T (i+1)-r < T (i+1) := by omega
  have hv := first_visited hy
  unfold firstNB at hv
  rw [row_eq hlo hhi] at hv
  exact hm (by simpa [Nat.sub_sub_self (show r≤T (i+1) by omega)] using hv)

theorem row_sq (x : ℕ) : (row x)^2 ≤ 4*x+1 := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (row_pos x).ne'
  have h := (row_bounds x).1
  rw [hi,Nat.succ_sub_one] at h
  unfold T at h
  rw [hi]
  cases i with | zero => simp | succ i => nlinarith

theorem square_slack (x : ℕ) : T (row x) ≤ x+2*row x := by
  have h := first_le x; unfold firstNB at h; omega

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
    (hp : 0<z) (htri : IsSquare (y+z)) : after y < z := by
  obtain ⟨n,rfl⟩ := hy
  rw [after_a]
  exact successor_le_of_missing hz hp htri


end
end SquareWalk

/-! Square-row reflection and densities along progressions were proposed for
A034175 by @umarsxlim on 2026-11-28 at 13:18 UTC:
https://lefttosolve.com/p/oeis-a034175?activity=1 .
The interval counts and prefix induction adapt Robert Leshner's (@rleshner)
A077220 proof, PR #105153, lines 203–357:
https://github.com/lefttosolve2/open-math-agents/blob/35718d72e7eb7bf2bedd3f94eb7eb2b350bd2624/proofs/oeis-a077220.lean .
The paired square rows below give a uniform bound for arbitrary subintervals of
each parity class, with a square-root endpoint loss. -/

namespace SquareHoles
open Finset Classical
noncomputable section

private def interval (P : Set ℕ) (l u : ℕ) : Finset ℕ := (Ico l u).filter (· ∈ P)
private def count (P : Set ℕ) (l u : ℕ) : ℕ := (interval P l u).card
private def holes (S : Set ℕ) (n : ℕ) := count Sᶜ 1 (n+1)

private theorem mem_interval {P : Set ℕ} {l u x : ℕ} :
    x ∈ interval P l u ↔ l ≤ x ∧ x < u ∧ x ∈ P := by simp [interval,and_assoc]

private theorem count_mono (P : Set ℕ) {l u v w : ℕ} (hl : v ≤ l) (hu : u ≤ w) :
    count P l u ≤ count P v w := by
  apply card_le_card
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := mem_interval.mp hz
  exact mem_interval.mpr ⟨by omega,by omega,h₃⟩

private theorem count_add (P : Set ℕ) {l v u : ℕ} (hl : l ≤ v) (hu : v ≤ u) :
    count P l u = count P l v + count P v u := by
  unfold count interval
  rw [← Ico_union_Ico_eq_Ico hl hu,filter_union,card_union_of_disjoint]
  exact (Ico_disjoint_Ico_consecutive l v u).mono (filter_subset _ _) (filter_subset _ _)

private def Forced (S : Set ℕ) : Prop :=
  ∀ i r : ℕ, 0 < r → r ≤ 2*i+1 → r∉S → (i+1)^2-r∉S

private theorem single_row {S : Set ℕ} (force : Forced S) (i : ℕ) :
    holes S (2*i+1) ≤ count Sᶜ (i^2) ((i+1)^2) := by
  unfold holes count
  apply card_le_card_of_injOn (fun r => (i+1)^2-r)
  · intro r hr
    obtain ⟨h₁,h₂,h₃⟩ := mem_interval.mp hr
    have hsq : (i+1)^2 = i^2+(2*i+1) := by ring
    apply mem_interval.mpr
    change i^2 ≤ (i+1)^2-r ∧ (i+1)^2-r < (i+1)^2 ∧ (i+1)^2-r∉S
    exact ⟨by omega,by omega,force i r h₁ (by omega) h₃⟩
  · intro r hr s hs h
    have h₁ := (mem_interval.mp hr).2.1
    have h₂ := (mem_interval.mp hs).2.1
    have hsq : (i+1)^2 = i^2+(2*i+1) := by ring
    dsimp at h
    omega

private theorem rows {S : Set ℕ} (force : Forced S) {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ Ico j k, holes S (2*i+1) ≤ count Sᶜ (j^2) (k^2) := by
  induction k, hjk using Nat.le_induction with
  | base => simp [count,interval]
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, count_add _ (Nat.pow_le_pow_left hk 2)
      (Nat.pow_le_pow_left (Nat.le_succ k) 2)]
    exact Nat.add_le_add ih (single_row force k)

private theorem widths {j k : ℕ} (hjk : j ≤ k) :
    j^2 + ∑ i ∈ Ico j k, (2*i+1) = k^2 := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [sum_Ico_succ_top hk,←Nat.add_assoc,ih]; ring

private theorem prefix_bound {S : Set ℕ} {m : ℕ} (hm : 0 < m) (hmiss : m∉S) (force : Forced S) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ n, m ≤ n → n+4 ≤ Q*holes S n := by
  let M := m^2+4*m+20
  let Q := (M+2)^2+5
  refine ⟨Q,by dsimp [Q]; omega,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hmn
    by_cases hb : n+4 ≤ Q
    · have hmem : m ∈ interval Sᶜ 1 (n+1) := mem_interval.mpr ⟨hm,by omega,hmiss⟩
      have hpos : 0 < holes S n := card_pos.mpr ⟨m,hmem⟩
      exact hb.trans (Nat.le_mul_of_pos_right Q hpos)
    let k := Nat.sqrt n
    have hlo : k^2 ≤ n := Nat.sqrt_le' n
    have hhi : n < (k+1)^2 := Nat.lt_succ_sqrt' n
    have hM : M < k := by
      by_contra! hc
      have hbound := Nat.pow_le_pow_left (show k+1 ≤ M+2 by omega) 2
      dsimp [Q] at hb
      omega
    have hmk : m ≤ k := by dsimp [M] at hM; omega
    have hsmall : 2*k < n := by
      have hk : 3 ≤ k := by dsimp [M] at hM; omega
      nlinarith [Nat.mul_le_mul_right k hk]
    have hlow : 1 ≤ m^2 := Nat.pow_pos hm
    have hc : ∑ i ∈ Ico m k, holes S (2*i+1) ≤ holes S n :=
      (rows force hmk).trans (count_mono _ hlow (by omega))
    have hsum : ∑ i ∈ Ico m k, (2*i+1+4) ≤ Q*holes S n := by
      calc
        _ ≤ ∑ i ∈ Ico m k, Q*holes S (2*i+1) := by
          apply sum_le_sum
          intro i hi
          obtain ⟨h₀,h₁⟩ := mem_Ico.mp hi
          exact ih (2*i+1) (by omega) (by omega)
        _ = _ := (mul_sum _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left Q hc
    rw [sum_add_distrib] at hsum
    simp only [sum_const,Nat.card_Ico,smul_eq_mul] at hsum
    have hw := widths hmk
    have hgap : (k+1)^2 = k^2+2*k+1 := by ring
    dsimp [M] at hM
    omega

/-- Two square rows exhaust the two possible residue classes for each omitted r. -/
private theorem paired_row {S : Set ℕ} (force : Forced S) (i b : ℕ) :
    holes S (4*i+1) ≤ count {y | y ∉ S ∧ y%2=b%2} ((2*i)^2) ((2*(i+1))^2) := by
  let A := (2*i)^2
  let B := (2*i+1)^2
  let C := (2*(i+1))^2
  have hB : B = A+(4*i+1) := by dsimp [A,B]; ring
  have hC : C = B+(4*i+3) := by dsimp [B,C]; ring
  let f := fun r => if (B-r)%2=b%2 then B-r else C-r
  unfold holes count
  apply card_le_card_of_injOn f
  · intro r hr
    obtain ⟨h₁,h₂,h₃⟩ := mem_interval.mp hr
    apply mem_interval.mpr
    change A ≤ f r ∧ f r < C ∧ f r ∉ S ∧ f r % 2 = b%2
    dsimp only [f]
    split
    · next he =>
      exact ⟨by omega,by omega,force (2*i) r h₁ (by omega) h₃,he⟩
    · next he =>
      have hf := force (2*i+1) r h₁ (by omega) h₃
      have hpow : (2*i+1+1)^2 = C := by dsimp [C]; ring
      rw [hpow] at hf
      exact ⟨by omega,by omega,hf,by omega⟩
  · intro r hr s hs he
    have h₁ := mem_interval.mp hr
    have h₂ := mem_interval.mp hs
    dsimp only [f] at he
    split at he <;> split at he <;> omega

private theorem paired_bounds {S : Set ℕ} (force : Forced S) {m Q : ℕ}
    (hQ : ∀ n, m ≤ n → n+4 ≤ Q*holes S n) (b : ℕ) {j k : ℕ} (hmj : m ≤ j) (hjk : j ≤ k) :
    (2*k)^2 ≤ (2*j)^2 + 2*Q*count {y | y ∉ S ∧ y%2=b%2} ((2*j)^2) ((2*k)^2) := by
  let P : Set ℕ := {y | y ∉ S ∧ y%2=b%2}
  induction k, hjk using Nat.le_induction with
  | base => simp [count,interval]
  | succ k hk ih =>
    have hgap : (2*(k+1))^2 = (2*k)^2+(8*k+4) := by ring
    have hr := (hQ (4*k+1) (by omega)).trans (Nat.mul_le_mul_left Q (paired_row force k b))
    have h₁ : (2*j)^2 ≤ (2*k)^2 := Nat.pow_le_pow_left (by omega) 2
    have h₂ : (2*k)^2 ≤ (2*(k+1))^2 := by omega
    rw [count_add _ h₁ h₂,Nat.mul_add (2*Q)]
    simp only [Nat.mul_assoc] at ih ⊢
    omega

private theorem prog_count (S : Set ℕ) (b l u : ℕ) :
    count {y | y ∉ S ∧ y%2=b%2} (b+2*l) (b+2*u) ≤
      ((Ico l u).filter (fun j => b+2*j ∉ S)).card := by
  unfold count
  apply card_le_card_of_injOn (fun r => (r-b)/2)
  · intro r hr
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_interval.mp hr
    apply mem_filter.mpr
    have he : b+2*((r-b)/2)=r := by omega
    change (r-b)/2 ∈ Ico l u ∧ b+2*((r-b)/2) ∉ S
    rw [he]
    exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,h₃⟩
  · intro r hr s hs he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_interval.mp hr
    obtain ⟨g₁,g₂,g₃,g₄⟩ := mem_interval.mp hs
    dsimp at he
    omega

theorem progression {S : Set ℕ} {m : ℕ} (hm : 0 < m) (hmiss : m ∉ S)
    (force : ∀ i r : ℕ, 0 < r → r ≤ 2*i+1 → r∉S → (i+1)^2-r∉S) :
    ∃ Q C : ℕ, 0 < Q ∧ ∀ b l u : ℕ, l ≤ u →
      u-l ≤ Q * (((Finset.Ico l u).filter (fun j => b+2*j ∉ S)).card) +
        C * (Nat.sqrt (b+2*u)+1) := by
  obtain ⟨Q,hQ,hpre⟩ := prefix_bound hm hmiss force
  refine ⟨2*Q,8+(2*m)^2,by omega,?_⟩
  intro b l u hlu
  let L := b+2*l
  let U := b+2*u
  let v := Nat.sqrt L
  let w := Nat.sqrt U
  let j := max m (v/2+1)
  let k := w/2
  have hLU : L ≤ U := by dsimp [L,U]; omega
  have hvw : v ≤ w := Nat.sqrt_le_sqrt hLU
  have hdL := Nat.sqrt_le' L
  have huL := Nat.lt_succ_sqrt' L
  have hdU := Nat.sqrt_le' U
  have huU := Nat.lt_succ_sqrt' U
  change v^2 ≤ L at hdL
  change L < (v+1)^2 at huL
  change w^2 ≤ U at hdU
  change U < (w+1)^2 at huU
  have hleft : L ≤ (2*j)^2 := by
    have hj : v/2+1 ≤ j := le_max_right _ _
    exact huL.le.trans (Nat.pow_le_pow_left (by omega) 2)
  have hright : (2*k)^2 ≤ U :=
    (Nat.pow_le_pow_left (show 2*k ≤ w by dsimp [k]; omega) 2).trans hdU
  have hloss : (2*j)^2 ≤ L+4*(w+1)+(2*m)^2 := by
    rcases le_total m (v/2+1) with h|h
    · have hj : j=v/2+1 := max_eq_right h
      have hb := Nat.pow_le_pow_left (show 2*j ≤ v+2 by omega) 2
      have he : (v+2)^2 = v^2+4*v+4 := by ring
      omega
    · have hj : j=m := max_eq_left h
      rw [hj]
      omega
  have htail : U ≤ (2*k)^2+4*(w+1) := by
    have h₂ : w+1 ≤ 2*k+2 := by dsimp [k]; omega
    have hsq := huU.le.trans (Nat.pow_le_pow_left h₂ 2)
    have hs : (2*k+2)^2=(2*k)^2+8*k+4 := by ring
    have hh : 2*k ≤ w := by dsimp [k]; omega
    omega
  have hmid : U ≤ L+2*Q*count {y | y ∉ S ∧ y%2=b%2} L U +
      8*(w+1)+(2*m)^2 := by
    by_cases hjk : j ≤ k
    · have hrow := paired_bounds force hpre b (le_max_left m (v/2+1)) hjk
      have hcnt := Nat.mul_le_mul_left (2*Q) (count_mono {y | y ∉ S ∧ y%2=b%2} hleft hright)
      change (2*k)^2 ≤ (2*j)^2 + 2*Q*count {y | y ∉ S ∧ y%2=b%2} ((2*j)^2) ((2*k)^2) at hrow
      omega
    · have horder := Nat.pow_le_pow_left (show 2*k ≤ 2*j by omega) 2
      omega
  have hc := Nat.mul_le_mul_left (2*Q) (prog_count S b l u)
  change 2*Q*count {y | y ∉ S ∧ y%2=b%2} L U ≤ _ at hc
  have he : (2*m)^2 ≤ (2*m)^2*(w+1) := Nat.le_mul_of_pos_right _ (by omega)
  have ha : u-l ≤ U-L := by dsimp [L,U]; omega
  change u-l ≤ _+(8+(2*m)^2)*(w+1)
  rw [Nat.add_mul]
  omega

end
end SquareHoles

namespace SquareWalk
open OMA.S_oeis_a034175 Finset
noncomputable section
open Classical

def J (k r : ℕ) := Ico ((r+2)/2) (k+1)
def goodRows (k r : ℕ) := (J k r).filter (fun j => r+1+2*j ∈ S)

/-- Every visited entry outside the small exceptional set yields two visited
positive complements to consecutive squares. -/
theorem pair_sum (k : ℕ) : A (T k) ≤ 4*k+2 +
    ∑ r ∈ cut S 1 (2*k+1), (goodRows k r).card := by
  let rows := cut S 0 (T k)
  let good := rows.filter (fun y => secondNB y ∈ S)
  let bad := rows.filter (fun y => secondNB y ∉ S)
  have hr {y} (hy : y ∈ rows) : row y ≤ k := Nat.find_min' _ (mem_cut.mp hy).2.1
  have hbad : bad.card ≤ 4*k+1 := by
    rw [←card_range (4*k+1)]
    apply card_le_card_of_injOn after
    · intro y hy
      obtain ⟨hm,hn⟩ := mem_filter.mp hy
      have h := after_small (mem_cut.mp hm).2.2 hn
        (show 0<secondNB y by simp [secondNB]) (second_tri y)
      have f := first_le y
      have j := hr hm
      unfold secondNB at h
      exact mem_range.mpr (by omega)
    · exact after_inj.mono (fun y hy => (mem_cut.mp (mem_filter.mp hy).1).2.2)
  let target := (cut S 1 (2*k+1)).sigma (goodRows k)
  have hgood : good.card ≤ target.card := by
    apply card_le_card_of_injOn (fun y => (⟨firstNB y,row y⟩ : Σ _ : ℕ, ℕ))
    · intro y hy
      obtain ⟨hm,hs⟩ := mem_filter.mp hy
      have hf := first_le y
      have hp := first_pos y
      have hh := hr hm
      have hj := row_pos y
      change (⟨firstNB y,row y⟩ : Σ _ : ℕ, ℕ) ∈ target
      apply mem_sigma.mpr
      dsimp only
      refine ⟨mem_cut.mpr ⟨by omega,by omega,first_visited (mem_cut.mp hm).2.2⟩,?_⟩
      apply mem_filter.mpr
      exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by simpa only [secondNB,Nat.add_right_comm] using hs⟩
    · intro y hy z hz h
      have h1 : firstNB y=firstNB z := congrArg Sigma.fst h
      have h2 : row y=row z := congrArg (fun w : Σ _ : ℕ, ℕ => w.2) h
      have ha := row_hi y
      have hb := row_hi z
      unfold firstNB at h1
      rw [h2] at h1 ha
      omega
  have ht : target.card=∑ r ∈ cut S 1 (2*k+1),(goodRows k r).card := card_sigma _ _
  have hrows : good.card + bad.card=rows.card := card_filter_add_card_filter_not _
  have hcnt : A (T k) ≤ rows.card+1 := by
    have hh := cnt_mono S (show 0≤1 by omega) (show T k+1≤T k+1 by omega)
    rw [cnt_add S (show 0 ≤ T k by omega) (show T k ≤ T k+1 by omega)] at hh
    have hd := cnt_compl S (T k) (T k+1)
    change A (T k) ≤ rows.card + 1
    change A (T k) ≤ rows.card + cnt S (T k) (T k+1) at hh
    omega
  omega

theorem pair_crude (k : ℕ) : A (T k) ≤ 4*k+2 + A (2*k)*A (4*k+1) := by
  apply (pair_sum k).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _r ∈ cut S 1 (2*k+1), A (4*k+1) := by
      apply sum_le_sum
      intro r hr
      have h := mem_cut.mp hr
      change (goodRows k r).card ≤ (cut S 1 (4*k+1+1)).card
      apply card_le_card_of_injOn (fun j => r+1+2*j)
      · intro j hj
        obtain ⟨hm,hs⟩ := mem_filter.mp hj
        have hjk := (mem_Ico.mp hm).2
        change r+1+2*j ∈ cut S 1 (4*k+1+1)
        exact mem_cut.mpr ⟨by omega,by omega,hs⟩
      · intro i hi j hj he; dsimp at he; omega
    _ = _ := by simp [A,cnt]

theorem sum_weights (k : ℕ) :
    (∑ r ∈ cut S 1 (2*k+1), (J k r).card) = ∑ j ∈ Icc 1 k, A (2*j-1) := by
  let t := Icc 1 k
  let s := cut S 1 (2*k+1)
  let rr := fun (r j : ℕ) => r+1 ≤ 2*j
  have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=s) (t:=t) (r:=rr)
  calc
    _ = ∑ r ∈ s,(t.bipartiteAbove rr r).card := by
      apply sum_congr rfl
      intro r hr
      have hp := mem_cut.mp hr
      have hset : t.bipartiteAbove rr r=J k r := by
        ext j; simp [t,rr,J]; omega
      rw [hset]
    _ = _ := eq
    _ = ∑ j ∈ Icc 1 k,A (2*j-1) := by
      apply sum_congr rfl
      intro j hj
      have hp := mem_Icc.mp hj
      have hset : s.bipartiteBelow rr j=cut S 1 (2*j-1+1) := by
        ext r
        simp only [s,rr,mem_bipartiteBelow,mem_cut]
        constructor
        · rintro ⟨⟨a,_,b⟩,c⟩; exact ⟨a,by omega,b⟩
        · rintro ⟨a,b,c⟩; exact ⟨⟨a,by omega,c⟩,by omega⟩
      rw [hset]; rfl

def ProgressionBound (Q C : ℕ) : Prop := ∀ b l u : ℕ, l≤u →
    u-l ≤ Q * (((Ico l u).filter (fun j => b+2*j ∉ S)).card) + C*(Nat.sqrt (b+2*u)+1)

theorem pair_weighted {Q C : ℕ} (hQ : 0<Q) (h : ProgressionBound Q C) (k : ℕ) :
    Q*A (T k) ≤ (Q-1)*(∑ j ∈ Icc 1 k,A (2*j-1)) +
      Q*(4*k+2) + (2*k)*(C*(Nat.sqrt (4*k+3)+1)) := by
  let E := C*(Nat.sqrt (4*k+3)+1)
  have hcard := A_le (2*k)
  change (cut S 1 (2*k+1)).card ≤ 2*k at hcard
  have hsum : ∑ r ∈ cut S 1 (2*k+1), Q * (goodRows k r).card ≤
      ∑ r ∈ cut S 1 (2*k+1), ((Q-1)*(J k r).card+E) := by
    apply sum_le_sum
    intro r hr
    have hp := mem_cut.mp hr
    have hb := h (r+1) ((r+2)/2) (k+1) (by omega)
    have hc := card_filter_add_card_filter_not (s:=J k r) (p:=fun j => r+1+2*j∈S)
    have hr' := Nat.sqrt_le_sqrt (show r+1+2*(k+1) ≤ 4*k+3 by omega)
    have hE := Nat.mul_le_mul_left C (Nat.succ_le_succ hr')
    have hj : (J k r).card = k+1-(r+2)/2 := Nat.card_Ico ..
    change (goodRows k r).card + ((J k r).filter (fun j => r+1+2*j ∉ S)).card = (J k r).card at hc
    change k+1-(r+2)/2 ≤ Q * ((J k r).filter (fun j => r+1+2*j ∉ S)).card + C*((r+1+2*(k+1)).sqrt+1) at hb
    have hn := congrArg (fun v : ℕ => Q*v) hc
    have hnat : Q=Q-1+1 := by omega
    rw [Nat.mul_add] at hn
    dsimp [E]
    nlinarith only [hE, hb, hc, hn, hj,congrArg (fun n : ℕ => n*(J k r).card) hnat]
  have hle := Nat.mul_le_mul_left Q (pair_sum k)
  rw [Nat.mul_add,mul_sum] at hle
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_weights] at hsum
  rw [←mul_sum] at hle
  simp only [sum_const,smul_eq_mul] at hsum
  have herr := Nat.mul_le_mul_right E hcard
  dsimp [E] at *
  omega

end
end SquareWalk

/-! The slope contraction follows Robert Leshner's proof for A077220, PR #105153,
lines 515–638. Here the row weights are odd numbers and the error in the
square-row pair count is controlled by the square root of 4k+3.
https://github.com/lefttosolve2/open-math-agents/blob/35718d72e7eb7bf2bedd3f94eb7eb2b350bd2624/proofs/oeis-a077220.lean -/

namespace SquareWalk
open Finset
noncomputable section
open Classical

private def AffineBound (b : ℝ) : Prop :=
  ∃ H : ℝ, 0 ≤ H ∧ ∀ n : ℕ, (A n : ℝ) ≤ b*n+H

private theorem odds (k : ℕ) : ∑ j ∈ Icc 1 k, (2*j-1) = T k := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    rw [sum_Icc_succ_top (show 1 ≤ k+1 by omega),ih,show 2*(k+1)-1=2*k+1 by omega]
    unfold T
    ring

private theorem absorb_linear (d e : ℝ) (he : 0<e) :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ x : ℝ, d*x ≤ e*x^2+v := by
  refine ⟨d^2/(4*e),by positivity,fun x => ?_⟩
  have h := sq_nonneg (2*e*x-d)
  field_simp [he.ne']
  nlinarith

private theorem shrink {Q C : ℕ} (hQ : 0<Q) (h : ProgressionBound Q C)
    {b : ℝ} (hb : 0<b) (bound : AffineBound b) :
    AffineBound ((1-1/(2*(Q:ℝ)))*b) := by
  obtain ⟨H,hH,hA⟩ := bound
  let q := (Q:ℝ)
  let c := (C:ℝ)
  let e := b/16
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast hQ
  have hp : 0 < q := by linarith
  have hc : 0 ≤ c := Nat.cast_nonneg C
  have he : 0 < e := by dsimp [e]; positivity
  let f := c^2/e
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hef : e*f=c^2 := by dsimp [f]; field_simp
  let d := 2*(q-1)*b+(q-1)*H+4*q+2*c+4*f
  obtain ⟨v,hv,absorb⟩ := absorb_linear d e he
  let K := (2*q+3*f+v+2*e)/q
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro n
  let k := row n
  let z := Nat.sqrt (4*k+3)
  have weights : (∑ j ∈ Icc 1 k, (A (2*j-1):ℝ)) ≤ b*T k+H*k := by
    calc
      _ ≤ ∑ j ∈ Icc 1 k,(b*((2*j-1:ℕ):ℝ)+H) := sum_le_sum fun j _ => hA (2*j-1)
      _ = _ := by
        rw [sum_add_distrib,←mul_sum]
        have hcast : (∑ j ∈ Icc 1 k, ((2*j-1:ℕ):ℝ)) = T k := by rw [←Nat.cast_sum,odds]
        rw [hcast]
        simp [Nat.card_Icc]
        ring
  have raw : q*(A (T k):ℝ) ≤ (q-1)*(∑ j ∈ Icc 1 k,(A (2*j-1):ℝ))+
      q*(4*k+2)+2*(k:ℝ)*(c*(z+1)) := by
    have hh := (Nat.cast_le (α:=ℝ)).mpr (pair_weighted hQ h k)
    push_cast [Nat.cast_sub (show 1≤Q by omega)] at hh
    exact hh
  have square : (T k:ℝ) ≤ n+2*k := by exact_mod_cast square_slack n
  have ksq : (k:ℝ)^2 ≤ 4*n+1 := by exact_mod_cast row_sq n
  have zsq : (z:ℝ)^2 ≤ 4*k+3 := by exact_mod_cast Nat.sqrt_le' (4*k+3)
  have cross : 2*(k:ℝ)*c*z ≤ e*(k:ℝ)^2+f*(z:ℝ)^2 := by
    apply le_of_mul_le_mul_left (a:=e) ?_ he
    have het := congrArg (fun a : ℝ => a*(z:ℝ)^2) hef
    nlinarith only [sq_nonneg (e*(k:ℝ)-c*z),het]
  have source : (A n:ℝ) ≤ A (T k) := by exact_mod_cast A_mono (row_hi n).le
  have hbase := mul_le_mul_of_nonneg_left source hp.le
  have hweighted := mul_le_mul_of_nonneg_left weights (show 0 ≤ q-1 by linarith)
  have hrow := mul_le_mul_of_nonneg_left square (show 0 ≤ (q-1)*b by positivity)
  have hroot := mul_le_mul_of_nonneg_left zsq hf
  have hlinear := absorb (k:ℝ)
  have hlast := mul_le_mul_of_nonneg_left ksq (show 0 ≤ 2*e by positivity)
  have hbound : q*(A n:ℝ) ≤ (q-1/2)*b*n+(2*q+3*f+v+2*e) := by
    dsimp only [d] at hlinear
    have hscale : 16*e=b := by dsimp [e]; ring
    have hsc := congrArg (fun a : ℝ => a*(n:ℝ)) hscale
    nlinarith only [hbase,raw,hweighted,hrow,cross,hroot,hlinear,hlast,hsc]
  change (A n:ℝ) ≤ (1-1/(2*q))*b*n+(2*q+3*f+v+2*e)/q
  apply le_of_mul_le_mul_left (a:=q) ?_ hp
  field_simp [hp.ne'] at hbound ⊢
  nlinarith

theorem small_counts {Q C : ℕ} (hQ : 0<Q) (h : ProgressionBound Q C) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n → (A n : ℝ) ≤ ε*n := by
  let θ := 1-1/(2*(Q:ℝ))
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hθp : 0 < θ := by
    dsimp [θ]
    have := (div_lt_one (show 0 < 2*(Q:ℝ) by positivity)).mpr (by linarith : (1:ℝ) < 2*Q)
    linarith
  have hθ1 : θ < 1 := sub_lt_self _ (show 0 < 1/(2*(Q:ℝ)) by positivity)
  have hall (k : ℕ) : AffineBound (θ^k) := by
    induction k with
    | zero =>
      refine ⟨0,by norm_num,fun n => ?_⟩
      simpa using (show (A n:ℝ) ≤ n by exact_mod_cast A_le n)
    | succ k ih =>
      rw [pow_succ']
      exact shrink hQ h (pow_pos hθp k) ih
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity) hθ1
  obtain ⟨v,hv,hbound⟩ := hall k
  obtain ⟨N,hN⟩ := exists_nat_gt (2*v/ε)
  refine ⟨N,fun n hn => ?_⟩
  have hN' := (div_lt_iff₀ hε).mp hN
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [hbound n,mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_right hn' hε.le]

end
end SquareWalk

namespace SquareWalk
open OMA.S_oeis_a034175
noncomputable section

theorem root_step {n : ℕ} (hn : 100 ≤ n) :
    ∃ u : ℕ, u < n ∧ n ≤ u*u ∧ u*u ≤ 100*n ∧ A n ≤ 2*u+(A u)^2 := by
  let k := row n
  let u := 4*k+1
  have hk : k^2 ≤ 4*n+1 := row_sq n
  have hk0 : 0 < k := row_pos n
  have htk : n < k^2 := row_hi n
  have hm := A_mono (row_hi n).le
  have hb := pair_crude k
  have hA := Nat.mul_le_mul_right (A u) (A_mono (show 2*k≤u by dsimp [u]; omega))
  have hkk : k ≤ k^2 := T_le_self k
  have hu : u*u ≤ 100*n := by dsimp [u]; nlinarith
  have hut : u < n := by
    by_contra! h
    have hh := Nat.mul_le_mul h h
    by_cases he : 100=n
    · subst n; dsimp [u] at h; nlinarith
    · nlinarith [Nat.mul_le_mul_left n (show 101 ≤ n by omega)]
  refine ⟨u,hut,?_,hu,?_⟩
  · dsimp [u]; nlinarith
  · change A (k^2) ≤ 4*k+2 + A (2*k)*A u at hb
    change A n ≤ A (k^2) at hm
    change A (2*k)*A u ≤ A u*A u at hA
    rw [pow_two]; dsimp only [u]; dsimp only [u] at hA hb
    omega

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
end SquareWalk

namespace SquareWalk
open OMA.S_oeis_a034175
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
  have h0 : a 0=0 := rfl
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

theorem hit_le {H : ℕ} (hH : 1 ≤ H) : a (hit H) ≤ H + 2*row (2*H) := by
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
  have htri : IsSquare (x+z) := by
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

theorem row_scale {x k : ℕ} (hk : 0 < k) (hx : x ≤ 400*k*k) : row x ≤ 21*k := by
  apply Nat.find_min' (p:=fun i=>x < T i)
  change x < (21*k)^2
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

def nb (k x : ℕ) := (cut S 1 (100*k*k+1)).filter (fun u => IsSquare (x+u))

theorem T_diff_bound {r j : ℕ} : T (r+j) ≤ T r+j*(2*r+j) := by
  unfold T
  exact le_of_eq (by ring)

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
    have hmul := Nat.mul_le_mul (show j ≤ k by omega) (show 2*row x+j ≤ 43*k by omega)
    have he : T (row x+j)-x ≤ 100*k*k := by
      have hh : T (row x+j) ≤ x+42*k + k*(43*k) := by omega
      have hh2 : x+42*k+k*(43*k) ≤ x+100*k*k := by
        nlinarith [Nat.mul_le_mul_left k (show 1 ≤ k by omega)]
      omega
    have ht : IsSquare (x+(T (row x+j)-x)) := (square_iff _).2 ⟨row x+j,by omega⟩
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
    apply mem_range.mpr
    change row (x+u)<40*k+1
    omega
  · intro u hu v hv he
    obtain ⟨i,hi⟩ := (square_iff _).1 (mem_filter.mp hu).2
    obtain ⟨j,hj⟩ := (square_iff _).1 (mem_filter.mp hv).2
    dsimp at he
    rw [hi,hj,row_eq le_rfl (T_strict (Nat.lt_succ_self i)),
      row_eq le_rfl (T_strict (Nat.lt_succ_self j))] at he
    have hij : i=j := by omega
    rw [hij] at hi
    omega

end
end SquareWalk

namespace SquareWalk
open Finset
open OMA.S_oeis_a034175
noncomputable section
open Classical

def ti (v : ℕ) := row v - 1

theorem tri_value {v : ℕ} (h : IsSquare v) : T (ti v)=v := by
  obtain ⟨j,rfl⟩ := (square_iff _).1 h
  rw [ti,row_eq le_rfl (T_strict (Nat.lt_succ_self j))]
  simp

private theorem diff_factor {x z u : ℕ} (hx : IsSquare (x+u))
    (hz : IsSquare (z+u)) (hlt : z < x) :
    (x-z) = (ti (x+u)-ti (z+u))*(ti (x+u)+ti (z+u)) := by
  let i := ti (x+u)
  let j := ti (z+u)
  have hi : T i=x+u := tri_value hx
  have hj : T j=z+u := tri_value hz
  have hji : j < i := T_strict.lt_iff_lt.mp (by omega)
  have hxz : x-z+z=x := by omega
  have hij : i-j+j=i := by omega
  change x-z=(i-j)*(i+j)
  change i^2=x+u at hi
  change j^2=z+u at hj
  nlinarith only [hxz,hi,hj,congrArg (fun n : ℕ => n*(i+j)) hij]

theorem nb_overlap_ordered {k x z : ℕ} (hlt : z < x) :
    ((nb k x) ∩ (nb k z)).card ≤ (x-z).divisors.card := by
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
    have hs : a-b < 400*k*k+1 := by
      have h1 := Nat.sub_le a b
      nlinarith
    exact (nb_overlap_ordered hab).trans (le_sup (f:=fun d : ℕ => d.divisors.card) (mem_range.mpr hs))
  rcases lt_or_gt_of_ne hne with hh | hh
  · rw [inter_comm]; exact h hz hh
  · exact h hx hh

end
end SquareWalk

namespace SquareWalk
open Finset
open OMA.S_oeis_a034175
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
end SquareWalk

namespace SquareWalk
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

end SquareWalk

namespace SquareWalk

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

end SquareWalk

namespace SquareWalk
open OMA.S_oeis_a034175

theorem coverage : Function.Bijective a := by
  refine ⟨a_inj,?_⟩
  intro m
  change m ∈ S
  by_contra hmiss
  have hm : 0 < m := by
    by_contra! h
    exact hmiss ⟨0, by change 0 = m; omega⟩
  obtain ⟨Q,C,hQ,h⟩ := SquareHoles.progression hm hmiss reflect_missing
  obtain ⟨δ,hδ,hu⟩ := power_saving (small_counts hQ (show ProgressionBound Q C from h))
  exact record_density_contra A δ hδ hu (fun k hk => record_lower k hk)

end SquareWalk

theorem OMA.solution : type_of% @OMA.S_oeis_a034175.main := SquareWalk.coverage
