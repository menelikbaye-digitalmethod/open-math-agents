import OMAReductions.R_oeis_a064537_R1

namespace RacerSwap
open OMA.S_oeis_a064537 OMA.R_oeis_a064537_R1

def next (n : ℕ) := if n%3=1 then 5*(n/3) else 5*(n/3)+3
def good (t n : ℕ) := ∀ j < t, next^[j] n % 3 ≠ 0

theorem split_last (t n : ℕ) : good (t+1) n ↔ good t n ∧ next^[t] n % 3 ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega),h t (by omega)⟩
  · rintro ⟨h,h'⟩ j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact h j hj
    · exact h'

theorem jump (n k : ℕ) : next (n+3*k) = next n+5*k := by
  simp [next, Nat.add_mul_div_left, Nat.add_mul_mod_self_left, Nat.mul_comm 3 k]
  split <;> omega

theorem shift (j n k : ℕ) : next^[j] (n+3^j*k)=next^[j] n+5^j*k := by
  induction j generalizing n k with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      show n+3^(j+1)*k=n+3*(3^j*k) by ring,jump,
      show next n+5*(3^j*k)=next n+3^j*(5*k) by ring,ih]
    ring

theorem good_shift (t n k : ℕ) : good t (n+3^t*k) ↔ good t n := by
  induction t generalizing k with
  | zero => simp [good]
  | succ t ih =>
    rw [split_last,split_last,show n+3^(t+1)*k=n+3^t*(3*k) by ring,ih,shift]
    rw [show next^[t] n+5^t*(3*k)=next^[t] n+3*(5^t*k) by ring]
    simp

theorem good_mod (t n : ℕ) : good t (n%3^t) ↔ good t n := by
  have h := good_shift t (n%3^t) (n/3^t)
  rw [Nat.mod_add_div] at h
  exact h.symm

instance (t n : ℕ) : Decidable (good t n) := by unfold good; infer_instance
def rows (t : ℕ) : Finset ℕ := (Finset.range (3^t)).filter (good t ·)

def lift (t r : ℕ) : Finset ℕ :=
  ((Finset.range 3).filter (fun k => (next^[t] r+5^t*k)%3≠0)).image (fun k => r+3^t*k)

theorem five (t : ℕ) : 5^t%3=1 ∨ 5^t%3=2 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ,Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide

theorem card_lift (t r : ℕ) : (lift t r).card=2 := by
  unfold lift
  rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^t) (Nat.add_left_cancel h))]
  have E : Finset.range 3 = {0,1,2} := by decide
  rw [E]
  have key (k : ℕ) : (next^[t] r+5^t*k)%3 = ((next^[t] r%3)+(5^t%3)*(k%3))%3 := by
    calc
      _ = (next^[t] r % 3 + (5^t*k)%3)%3 := Nat.add_mod _ _ _
      _ = _ := by rw [Nat.mul_mod (5^t) k 3, Nat.add_mod_mod]
  have l := Nat.mod_lt (next^[t] r) (by decide : 0<3)
  rcases five t with h|h <;> interval_cases e : (next^[t] r%3) <;>
    simp [key,h,e,Finset.filter_insert] <;> decide

theorem rows_succ (t : ℕ) : rows (t+1) = (rows t).biUnion (lift t) := by
  classical
  ext n
  simp only [rows,Finset.mem_filter,Finset.mem_range,Finset.mem_biUnion,lift,Finset.mem_image]
  have p : 0 < 3^t := by positivity
  constructor
  · rintro ⟨hn,hg⟩
    let r := n%3^t
    let k := n/3^t
    have de : r+3^t*k=n := Nat.mod_add_div _ _
    have k3 : k < 3 := (Nat.div_lt_iff_lt_mul p).mpr (by simpa [pow_succ,Nat.mul_comm] using hn)
    obtain ⟨go,tail⟩ := (split_last t n).mp hg
    refine ⟨r,⟨Nat.mod_lt _ p,(good_mod t n).2 go⟩,k,⟨k3,?_⟩,de⟩
    rwa [←shift,de]
  · rintro ⟨r,⟨hr,gr⟩,k,⟨hk,he⟩,rfl⟩
    refine ⟨?_,(split_last _ _).2 ⟨(good_shift t r k).2 gr,by simpa only [shift] using he⟩⟩
    have a := Nat.mul_le_mul_left (3^t) (show k+1≤3 by omega)
    rw [pow_succ]
    nlinarith

theorem card_rows (t : ℕ) : (rows t).card=2^t := by
  induction t with
  | zero => simp [rows,good]
  | succ t ih =>
    rw [rows_succ,Finset.card_biUnion,Finset.sum_congr rfl (fun r _ => card_lift t r)]
    · simp [ih,pow_succ]
    · intro a ha b hb ne
      apply Finset.disjoint_left.mpr
      intro n hna hnb
      obtain ⟨i,_,ei⟩ := Finset.mem_image.mp hna
      obtain ⟨j,_,ej⟩ := Finset.mem_image.mp hnb
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have eq := congrArg (· % 3^t) (ei.trans ej.symm)
      exact ne (by simpa [Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] using eq)

def label (k d : ℕ) := B (k-1) (k+d)

theorem first (k d : ℕ) (hk : 4≤k) (hd : 0 < d) (hu : d≤k) :
    B k (2*k+d) = label k d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  simp only [label,Nat.succ_sub_one,B]
  congr 1
  unfold P
  split_ifs <;> omega

theorem ordinary (k d : ℕ) (hk : 4≤k) (hd : 3≤d) (hu : d≤k) :
    label (k+2) (d-3) = label k d := by
  change B (k+1) ((k+2)+(d-3)) = _
  rw [B,←first k d hk (by omega) hu]
  congr 1
  unfold P
  split_ifs <;> omega

theorem boundary (k d : ℕ) (hk : 4≤k) (hd : 0 < d) (hu : d≤2) :
    label (k+3) (k+d-4) = label k d := by
  change B (k+2) ((k+3)+(k+d-4)) = _
  rw [B,B,←first k d hk hd (by omega)]
  congr 1
  unfold P
  split_ifs <;> omega

theorem fixed (k : ℕ) : a (k+2)=label (k+2) 0 := by
  change B (k+2) (k+2) = B (k+1) (k+2+0)
  rw [B, Nat.add_zero, show P (k+2) (k+2)=k+2 by unfold P; split_ifs <;> omega]

theorem reach (j k d : ℕ) (hk : 4≤k) (hd : 0 < d) (hu : d≤k)
    (stop : next^[j] (3*k+2*d)%3=0) : ∃ i, 0 < i ∧ a i=label k d := by
  induction j generalizing k d with
  | zero =>
    change (3*k+2*d)%3=0 at stop
    induction d using Nat.strong_induction_on generalizing k with
    | h d ih =>
      have h3 : 3≤d := by omega
      rw [←ordinary k d hk h3 hu]
      by_cases eq : d=3
      · subst d
        exact ⟨k+2,by omega,fixed k⟩
      · apply ih (d-3) (by omega) (k+2) (by omega) (by omega) (by omega)
        omega
  | succ j prev =>
    induction d using Nat.strong_induction_on generalizing k with
    | h d ih =>
      by_cases h3 : 3≤d
      · rw [←ordinary k d hk h3 hu]
        by_cases eq : d=3
        · subst d
          exact ⟨k+2,by omega,fixed k⟩
        · apply ih (d-3) (by omega) (k+2) (by omega) (by omega) (by omega)
          rwa [show 3*(k+2)+2*(d-3)=3*k+2*d by omega]
      · rw [←boundary k d hk hd (by omega)]
        apply prev (k+3) (k+d-4) (by omega) (by omega) (by omega)
        rw [Function.iterate_succ_apply] at stop
        have he : next (3*k+2*d)=3*(k+3)+2*(k+d-4) := by
          unfold next
          split_ifs <;> omega
        rwa [←he]

end RacerSwap

theorem OMA.solution : OMA.R_oeis_a064537_R1.H1 := by
  classical
  intro t
  refine ⟨RacerSwap.rows t,Finset.filter_subset _ _,RacerSwap.card_rows t,?_,?_⟩
  · intro n
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))))).trans
      (RacerSwap.good_mod t n)
  · intro k d hk hd hu out
    have ng : ¬ RacerSwap.good t (3*k+2*d) := fun h => out (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),(RacerSwap.good_mod _ _).2 h⟩)
    unfold RacerSwap.good at ng
    push_neg at ng
    obtain ⟨j,_,stop⟩ := ng
    exact RacerSwap.reach j k d hk hd hu stop
