import OMAStatements.S_mo_491521
import Mathlib

/-!
# Removing one or two changes in the center of a Hamming ball

Source: https://mathoverflow.net/questions/491521
Credit: @Rainbows4Blood

H1 concerns centers with at most three changes, and also four changes at an
even cutoff. H2 compares two sets of candidates within one Hamming ball.
Select one or two changing edges of its center. Count the words entering and
leaving the transition cutoff when exactly those edges are toggled. If the
entrants cover the losses, the move removes changes from the center without
decreasing its volume. Induction reaches the families in H1.

With two selected edges, an entrant changes at both and originally has k+1
or k+2 changes. A loss changes at neither and has j ≤ k < j+2. With one
selected edge only words at levels k and k+1 contribute. The existence of a
suitable selection in H2 is the unresolved part of this reduction.
-/
namespace OMA.R_mo_491521_R2
open Finset OMA.S_mo_491521

/-- The comparison for centers with a bounded number of changes. -/
def H1 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n-1 → 2*d<n →
    (jumps y ≤ 3 ∨ (k%2=0 ∧ jumps y ≤ 4)) →
    volume n k d y ≤ volume n k d (fun _=>1)

/-- In the old ball, select one or two changing edges so at least as many
words enter the admissible transition range as leave it. -/
def H2 : Prop :=
  ∀ (m k d : ℕ) (y : Fin (m+1) → Fin 2), k ≤ m → 2*d < m+1 →
    3 < jumps y → (k%2=0 → 4 < jumps y) →
    ∃ S : Finset (Fin m), 0<S.card ∧ S.card≤2 ∧
      (∀ i ∈ S, y i.castSucc≠y i.succ) ∧
      let ball := univ.filter (fun x : Fin (m+1) → Fin 2 => hammingDist x y≤d)
      let hits (x : Fin (m+1) → Fin 2) := ∑ i : Fin m,
        if i∈S ∧ x i.castSucc≠x i.succ then 1 else 0
      (ball.filter (fun x => jumps x≤k ∧ k+2*hits x < jumps x+S.card)).card ≤
      (ball.filter (fun x => k<jumps x ∧ jumps x+S.card≤k+2*hits x)).card

theorem adjacent_sum {m : ℕ} (x : Fin (m+1) → Fin 2) :
    jumps x=∑ i : Fin m, if x i.castSucc≠x i.succ then 1 else 0 := by
  have eq (i : Fin m) : (∃ j : Fin (m+1), j.val=i.castSucc.val+1 ∧ x i.castSucc≠x j) ↔ x i.castSucc≠x i.succ := by
    constructor
    · rintro ⟨j,h,ne⟩; exact (Fin.ext h : j=i.succ) ▸ ne
    · intro h; exact ⟨_,rfl,h⟩
  have last : ¬ ∃ j : Fin (m+1), j.val=(Fin.last m).val+1 ∧ x (Fin.last m)≠x j := by
    rintro ⟨j,h,_⟩; have := j.isLt; simp at h; omega
  unfold jumps
  rw [card_filter,Fin.sum_univ_castSucc]
  simp only [last,if_false,add_zero]
  exact sum_congr rfl (fun i _ => if_congr (eq i) rfl rfl)

theorem realize_edges {m : ℕ} (S : Finset (Fin m)) :
    ∃ t : Fin (m+1) → Fin 2, ∀ i : Fin m, t i.castSucc≠t i.succ ↔ i∈S := by
  induction m with
  | zero => exact ⟨fun _=>0,fun i=>i.elim0⟩
  | succ m ih =>
    let T := univ.filter (fun i : Fin m => i.succ∈S)
    obtain ⟨t,ht⟩ := ih T
    let a : Fin 2 := if 0∈S then 1-t 0 else t 0
    refine ⟨Fin.cons a t,Fin.cases ?_ (fun j=>?_)⟩
    · change (a≠t 0) ↔ 0∈S
      unfold a; by_cases h : 0∈S
      · generalize t 0=c; fin_cases c <;> simp [h]
      · simp [h]
    · change (t j.castSucc≠t j.succ) ↔ j.succ∈S
      simpa [T] using ht j

theorem edge_cost {m : ℕ} (S : Finset (Fin m)) (t x : Fin (m+1) → Fin 2)
    (ht : ∀ i : Fin m, t i.castSucc≠t i.succ ↔ i∈S) :
    jumps (fun i=>x i+t i) + 2*(∑ i : Fin m, if i∈S ∧ x i.castSucc≠x i.succ then 1 else 0)
      = jumps x+S.card := by
  have count : (∑ i : Fin m, if i∈S then 1 else 0)=S.card := by simp
  rw [adjacent_sum,adjacent_sum,←count,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl; intro i _
  have E := ht i
  generalize t i.castSucc=a at E ⊢
  generalize t i.succ=b at E ⊢
  generalize x i.castSucc=c
  generalize x i.succ=e
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> by_cases i∈S <;> simp_all

theorem exchange {α : Type*} (A : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (good : (A.filter (fun x => P x ∧ ¬Q x)).card ≤ (A.filter (fun x=>¬P x ∧ Q x)).card) :
    (A.filter P).card ≤ (A.filter Q).card := by
  have L := card_filter_add_card_filter_not (s:=A.filter P) Q
  have R := card_filter_add_card_filter_not (s:=A.filter Q) P
  simp only [filter_filter] at L R
  have common : A.filter (fun x=>Q x ∧ P x)=A.filter (fun x=>P x ∧ Q x) := by ext; simp [and_comm]
  have gained : A.filter (fun x=>Q x ∧ ¬P x)=A.filter (fun x=>¬P x ∧ Q x) := by ext; simp [and_comm]
  rw [common,gained] at R
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_491521.main := by
  classical
  intro base step n k d y hk hd
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  let W := Fin (m+1) → Fin 2
  have descend (r : ℕ) : ∀ z : W, jumps z=r → volume (m+1) k d z ≤ volume (m+1) k d (fun _=>1) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro z hr
      by_cases endCase : jumps z≤3 ∨ (k%2=0 ∧ jumps z≤4)
      · exact base _ _ _ z hk hd endCase
      obtain ⟨S,nonempty,_,subset,enough⟩ := step m k d z (by omega) hd (by omega) (by omega)
      obtain ⟨t,ht⟩ := realize_edges S
      let hits (x : W) := ∑ i : Fin m, if i∈S ∧ x i.castSucc≠x i.succ then 1 else 0
      let F : W ≃ W := ⟨fun x i=>x i+t i,fun x i=>x i-t i,
        fun x=>by funext i; simp,fun x=>by funext i; simp⟩
      have dist (x : W) : hammingDist (F x) (F z)=hammingDist x z :=
        hammingDist_comp (x:=x) (y:=z) (fun i a=>a+t i) (fun _ _ _ eq=>add_right_cancel eq)
      have cost (x : W) : jumps (F x)+2*hits x=jumps x+S.card := edge_cost S t x ht
      have allHit : hits z=S.card := by
        have E (i : Fin m) : (i∈S ∧ z i.castSucc≠z i.succ) ↔ i∈S := ⟨And.left,fun h=>⟨h,subset i h⟩⟩
        simp [hits,E]
      have smaller : jumps (F z)<r := by have := cost z; omega
      let ball := univ.filter (fun x : W=> hammingDist x z≤d)
      let pre (x : W) := jumps x≤k
      let post (x : W) := jumps x+S.card≤k+2*hits x
      have compare : (ball.filter pre).card ≤ (ball.filter post).card := by
        apply exchange
        simpa only [pre,post,not_le,ball,hits] using enough
      have before : volume (m+1) k d z=(ball.filter pre).card := by
        unfold volume; congr 1; ext x; simp [ball,pre,and_comm]
      have after : (ball.filter post).card=volume (m+1) k d (F z) := by
        apply card_equiv F; intro x
        have E := cost x
        change (x∈ball.filter post) ↔ F x∈univ.filter (fun w : W=>jumps w≤k ∧ hammingDist w (F z)≤d)
        simp only [ball,post,mem_filter,mem_univ,true_and,dist]
        omega
      rw [before]
      exact compare.trans (after.le.trans (ih (jumps (F z)) smaller (F z) rfl))
  exact descend (jumps y) y rfl

end OMA.R_mo_491521_R2
