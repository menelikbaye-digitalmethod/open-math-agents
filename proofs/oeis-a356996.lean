import OMAStatements.S_oeis_a356996
import Mathlib

/- The Narayana ramp formula through a_eq and start_eq is adapted from Squee451,
Left to Solve PR 34958, commit 1f71a7f1e370cbdd42b018607c8b254af1f630bb.
That proof determines A356989. The derived sequence A356996 is classified below. -/
open OMA.S_oeis_a356996

namespace NarayanaRamp

abbrev C := A000930

lemma C_rec (j : ℕ) : C (j + 3) = C (j + 2) + C j := by rfl

lemma C_pos (j : ℕ) : 1 ≤ C j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | _ | j
    · decide
    · decide
    · decide
    · rw [C_rec]; have := ih (j + 2) (by omega); omega

lemma C_mono : Monotone C := by
  apply monotone_nat_of_le_succ
  intro j
  rcases j with _ | _ | j
  · decide
  · decide
  · change C (j + 2) ≤ C (j + 3)
    rw [C_rec]; omega

lemma C_strict : StrictMono (fun j => C (j + 2)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  change C (j + 2) < C (j + 3)
  rw [C_rec]
  have := C_pos j
  omega

lemma C_lt {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) : C i < C j := by
  have := C_strict (show i - 2 < j - 2 by omega)
  simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel (show 2 ≤ j by omega)] using this

lemma C_lower (j : ℕ) : j + 1 ≤ C (j + 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have := C_strict (Nat.lt_succ_self j)
    dsimp at this
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

lemma cover (n : ℕ) : ∃ j, n ≤ C (j + 4) := by
  refine ⟨n, ?_⟩
  have := C_lower (n + 2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at this
  omega

def rank (n : ℕ) : ℕ := Nat.find (cover n)

def F (n : ℕ) : ℕ :=
  if n ≤ 1 then n else min (n - C (rank n)) (C (rank n + 3))

lemma rank_upper (n : ℕ) : n ≤ C (rank n + 4) := Nat.find_spec (cover n)

lemma rank_le {n j : ℕ} (h : n ≤ C (j + 4)) : rank n ≤ j :=
  Nat.find_min' (cover n) h

lemma rank_lower {n : ℕ} (hn : 2 ≤ n) : C (rank n + 3) ≤ n := by
  cases hr : rank n with
  | zero => norm_num [hr, C, A000930]; omega
  | succ k =>
    have h := Nat.find_min (cover n) (show k < rank n by omega)
    have : ¬ n ≤ C (k + 4) := h
    simpa [hr, Nat.add_assoc] using (show C (k + 4) ≤ n by omega)

lemma F_spec (j n : ℕ) (hl : C (j + 3) ≤ n) (hu : n ≤ C (j + 4)) :
    F n = min (n - C j) (C (j + 3)) := by
  have htwo : 2 ≤ C (j + 3) := by
    have := C_mono (show 3 ≤ j + 3 by omega)
    have h : C 3 = 2 := rfl
    omega
  have hn : ¬ n ≤ 1 := by omega
  rw [F, if_neg hn]
  have hr := rank_le hu
  by_cases he : rank n = j
  · rw [he]
  · have hnear : j ≤ rank n + 1 := by
      by_contra hh
      have := C_lt (show 2 ≤ rank n + 4 by omega) (show rank n + 4 < j + 3 by omega)
      have := rank_upper n
      omega
    have hj : j = rank n + 1 := by omega
    have hnval : n = C (rank n + 4) := by
      have := rank_upper n
      rw [hj] at hl
      simp only [Nat.add_assoc, Nat.reduceAdd] at hl
      omega
    have hrec := C_rec (rank n + 1)
    have hmono := C_mono (show rank n ≤ rank n + 1 by omega)
    have hmono2 := C_mono (show rank n + 3 ≤ rank n + 4 by omega)
    simp only [hj, Nat.add_assoc, Nat.reduceAdd] at *
    omega

lemma F_offset (j t : ℕ) (ht : t ≤ C (j + 1)) :
    F (C (j + 3) + t) = C (j + 2) + min t (C j) := by
  have hr := C_rec j
  have hr' := C_rec (j + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hr'
  have hs := F_spec j (C (j + 3) + t) (by omega) (by omega)
  omega

lemma F_iter (q j t : ℕ) (ht : t ≤ C (j + q + 1)) :
    F^[q + 1] (C (j + q + 3) + t) = C (j + 2) + min t (C j) := by
  induction q generalizing j t with
  | zero => simpa using F_offset j t ht
  | succ q ih =>
    rw [Function.iterate_succ_apply]
    have hs := F_offset (j + q + 1) t
    simp only [Nat.add_assoc, Nat.reduceAdd] at hs ht ⊢
    rw [hs ht]
    have hi := ih j (min t (C (j + q + 1))) (min_le_right _ _)
    simp only [Nat.add_assoc] at hi
    rw [hi]
    have hm := C_mono (show j ≤ j + q + 1 by omega)
    simp only [Nat.add_assoc] at *
    omega

@[simp] lemma F_zero : F 0 = 0 := by norm_num [F]
@[simp] lemma F_one : F 1 = 1 := by norm_num [F]
@[simp] lemma F_two : F 2 = 1 := by
  have := F_spec 0 2 (by decide) (by decide)
  simpa [C, A000930] using this
@[simp] lemma F_three : F 3 = 2 := by
  have := F_spec 0 3 (by decide) (by decide)
  simpa [C, A000930] using this
@[simp] lemma F_four : F 4 = 3 := by
  have := F_spec 1 4 (by decide) (by decide)
  simpa [C, A000930] using this
@[simp] lemma F_five : F 5 = 4 := by
  have := F_spec 2 5 (by decide) (by decide)
  simpa [C, A000930] using this
@[simp] lemma F_six : F 6 = 4 := by
  have := F_spec 2 6 (by decide) (by decide)
  simpa [C, A000930] using this

lemma F_bounds {n : ℕ} (hn : 1 ≤ n) : 1 ≤ F n ∧ F n ≤ n := by
  by_cases h : n ≤ 1
  · have : n = 1 := by omega
    simp [this]
  · have hl := rank_lower (show 2 ≤ n by omega)
    have hr := C_rec (rank n)
    have hp := C_pos (rank n + 2)
    have hp' := C_pos (rank n + 3)
    rw [F, if_neg h]
    omega

lemma F_le (n : ℕ) : F n ≤ n := by
  cases n with
  | zero => simp
  | succ n => exact (F_bounds (by omega)).2

lemma iter_bounds (q n : ℕ) (hn : 1 ≤ n) : 1 ≤ F^[q] n ∧ F^[q] n ≤ n := by
  induction q with
  | zero => simpa using And.intro hn (Nat.le_refl n)
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    have := F_bounds ih.1
    omega

lemma iter_congr (f : ℕ → ℕ) (m : ℕ) (hf : ∀ k, k ≤ m → f k = F k)
    (q x : ℕ) (hx : x ≤ m) : f^[q] x = F^[q] x := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hf x hx]
    exact ih _ (le_trans (F_le x) hx)

lemma F_recur_interval (j t : ℕ) (ht : t < C (j + 4)) :
    F (C (j + 6) + t + 1) =
      C (j + 6) + t + 1 - F^[3] (C (j + 6) + t + 1 - F^[4] (C (j + 6) + t)) := by
  have h4 := F_iter 3 j t (by simpa [Nat.add_assoc] using Nat.le_of_lt ht)
  have hF := F_offset (j + 3) (t + 1) (by simpa using ht)
  have r0 := C_rec j
  have r3 := C_rec (j + 3)
  have r1 := C_rec (j + 1)
  have p0 := C_pos j
  have p2 := C_pos (j + 2)
  have m0 := C_mono (show j ≤ j + 1 by omega)
  have m1 := C_mono (show j + 1 ≤ j + 4 by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h4 hF r0 r3 r1
  rw [h4]
  have hu : C (j + 6) + t + 1 - (C (j + 2) + min t (C j)) =
      C (j + 5) + (1 + max t (C j)) := by omega
  rw [hu]
  by_cases hc : t + 1 ≤ C (j + 3)
  · have hv : 1 + max t (C j) ≤ C (j + 3) := by omega
    have h3 := F_iter 2 j (1 + max t (C j)) (by simpa using hv)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h3
    rw [h3]
    simp only [Nat.add_assoc] at *
    omega
  · have hu' : C (j + 5) + (1 + max t (C j)) =
        C (j + 6) + (t + 1 - C (j + 3)) := by omega
    have hv : t + 1 - C (j + 3) ≤ C (j + 1) := by omega
    have h3 := F_iter 2 (j + 1) (t + 1 - C (j + 3)) (by
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h3
    rw [hu', h3]
    simp only [Nat.add_assoc] at *
    omega

lemma rank_strict_lower {n : ℕ} (hn : 0 < rank n) : C (rank n + 3) < n := by
  have h := Nat.find_min (cover n) (show rank n - 1 < rank n by omega)
  have he : rank n - 1 + 4 = rank n + 3 := by omega
  change ¬ n ≤ C (rank n - 1 + 4) at h
  rw [he] at h
  omega

lemma F_recur (n : ℕ) (hn : 1 ≤ n) :
    F (n + 1) = n + 1 - F^[3] (n + 1 - F^[4] n) := by
  by_cases hs : n ≤ 5
  · interval_cases n <;> norm_num [Function.iterate_succ_apply]
  · have hu := rank_upper (n + 1)
    have hr : 3 ≤ rank (n + 1) := by
      by_contra hh
      have hm := C_mono (show rank (n + 1) + 4 ≤ 6 by omega)
      have hb : C 6 = 6 := rfl
      omega
    have hl := rank_strict_lower (show 0 < rank (n + 1) by omega)
    let j := rank (n + 1) - 3
    have hj : rank (n + 1) = j + 3 := by dsimp [j]; omega
    rw [hj] at hu hl
    simp only [Nat.add_assoc, Nat.reduceAdd] at hu hl
    have hrec := C_rec (j + 4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at hrec
    have ht : n - C (j + 6) < C (j + 4) := by omega
    have he : C (j + 6) + (n - C (j + 6)) = n := by omega
    simpa only [he] using F_recur_interval j (n - C (j + 6)) ht

lemma lookup (m k : ℕ) (hk : k ≤ m) :
    ((List.range (m + 1)).map F).getD k 0 = F k := by
  simp [List.getD_eq_getElem?_getD, show k < m + 1 by omega]

lemma prefix_eq (n : ℕ) : nestedPrefix n = (List.range (n + 1)).map F := by
  induction n with
  | zero => simp [nestedPrefix, List.range_succ]
  | succ n ih =>
    rw [nestedPrefix, ih, List.range_succ (n := n + 1), List.map_append, List.map_singleton]
    apply congrArg (fun v => (List.range (n + 1)).map F ++ [v])
    by_cases hz : n = 0
    · subst n; simp
    · rw [if_neg hz]
      have hf : ∀ k, k ≤ n → ((List.range (n + 1)).map F).getD k 0 = F k := lookup n
      rw [iter_congr _ n hf 4 n (by omega)]
      have hb := iter_bounds 4 n (show 1 ≤ n by omega)
      rw [iter_congr _ n hf 3 (n + 1 - F^[4] n) (by omega)]
      exact (F_recur n (by omega)).symm

lemma a_eq (n : ℕ) : base n = F n := by
  rw [base, prefix_eq]
  exact lookup n n (by omega)

lemma start_eq (j : ℕ) : A179070 (j + 4) = C (j + 3) + C j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | _ | j
    · decide
    · decide
    · decide
    · have h0 := ih j (by omega)
      have h2 := ih (j + 2) (by omega)
      have hr : A179070 (j + 7) = A179070 (j + 6) + A179070 (j + 4) := by rfl
      have hc0 := C_rec j
      have hc3 := C_rec (j + 3)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega


end NarayanaRamp

namespace NarayanaBinary
open OMA.S_oeis_a356996

def count (n : ℕ) (f : List Bool → Bool) := (words n).countP f

lemma count_succ (n : ℕ) (f : List Bool → Bool) :
    count (n+1) f=count n (fun w=>f (true::w))+count n (fun w=>f (false::w)) := by
  simp [count,words,List.countP_map,Function.comp_def]

lemma clean_true (w : List Bool) : allowed (true::w)=allowed w := by
  cases w with
  | nil => rfl
  | cons a xs => cases xs <;> simp [allowed]

lemma count_no (n : ℕ) : count n (fun _=>false)=0 := by simp [count]

lemma avoids_rec (n : ℕ) : A164316 (n+3)=A164316 (n+2)+A164316 n := by
  change count ((n+2)+1) allowed=count (n+2) allowed+count n allowed
  rw [count_succ]
  simp only [clean_true]
  congr 1
  rw [count_succ,count_succ n,count_succ n]
  simp only [allowed,Bool.false_or,Bool.true_and,Bool.false_and,clean_true,count_no,Nat.add_zero]

end NarayanaBinary

namespace BalaDerived
open OMA.S_oeis_a356996 NarayanaRamp NarayanaBinary

lemma rb (k t : ℕ) (ht : t ≤ C (k+4)) :
    derived (C (k+6)+t) =
      ((min t (C (k+3)):ℕ):ℤ) - (min t (C (k+2)):ℕ) - (min (t-C (k+3)) (C k):ℕ) := by
  have r0:=C_rec k
  have r1:=C_rec (k+1); have r2:=C_rec (k+2); have r3:=C_rec (k+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at r1 r2 r3
  have B := F_offset (k+3) t (by simpa [Nat.add_assoc] using ht)
  simp only [Nat.add_assoc,Nat.reduceAdd] at B
  have U : min t (C (k+3)) ≤ C (k+3) := min_le_right .. 
  have BB:= F_offset (k+2) (min t (C (k+3))) (by simp [Nat.add_assoc])
  simp only [Nat.add_assoc,Nat.reduceAdd] at BB
  have V : C (k+6)+t - (C (k+5)+min t (C (k+3)))=C (k+3)+(t-C (k+3)) := by omega
  have Vb := F_offset k (t-C (k+3)) (by omega)
  unfold derived; simp only [a_eq]; rw [B,BB,V,Vb]
  have mm : min (min t (C (k+3))) (C (k+2))=min t (C (k+2)) := by omega
  rw [mm]; push_cast; omega

lemma length_eq (k : ℕ) : A164316 (k+2)=C (k+4)+C k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _|_|_|k
    · decide
    · decide
    · decide
    · have S:=avoids_rec (k+2)
      have X:=C_rec (k+4); have Y:=C_rec k
      have t:=ih (k+2) (by omega); have v:=ih k (by omega)
      simp only [Nat.add_assoc,Nat.reduceAdd] at S X t ⊢
      omega

lemma starts_len (k : ℕ) : rowStart (k+1)=rowStart k+A164316 (k+2) := by
  have h:=C_rec (k+4); have g:=C_rec k
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  simp only [rowStart,length_eq,Nat.add_assoc,Nat.reduceAdd];dsimp only [C] at *;omega

lemma room (k : ℕ) : 2*C k+1 ≤ A164316 (k+2) := by
  rw [length_eq]
  have hl:=C_mono (show k ≤ k+3 by omega)
  have hr:=C_rec (k+1); have hp:=C_pos (k+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at hr; omega

lemma shape (k t : ℕ) (ht : t < A164316 (k+2)) :
    derived (rowStart k+t)=((if t<C k then t+1 else 2*C k-1-t:ℕ):ℤ) := by
  have h0:=C_rec k; have h1:=C_rec (k+1); have h4:=C_rec (k+4)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h4
  have p:=C_pos k
  have mono:=C_mono (show k ≤ k+1 by omega)
  rw [length_eq] at ht
  let v:=C (k+2)+1+t
  have he : rowStart k+t=C (k+6)+v := by unfold rowStart v;dsimp only [C];omega
  rw [he]
  by_cases hv : v ≤ C (k+4)
  · rw [rb k v hv]; dsimp [v]
    split <;> omega
  · let u:=v-C (k+4)
    have le : u ≤ C (k+5) := by dsimp [u,v]; have := C_mono (show k+3 ≤ k+5 by omega);omega
    have h := rb (k+1) u (by simpa only [Nat.add_assoc,Nat.reduceAdd] using le)
    simp only [Nat.add_assoc,Nat.reduceAdd] at h
    have eq : C (k+6)+v=C (k+7)+u := by dsimp [u];omega
    rw [eq,h]; dsimp [u,v] at *; split <;> omega

end BalaDerived

namespace BalaDerived
open OMA.S_oeis_a356996 NarayanaRamp NarayanaBinary

def tent (h t : ℕ) := if t<h then t+1 else 2*h-1-t

lemma shape' (k t : ℕ) (h : t<A164316 (k+2)) :
    derived (rowStart k+t)=(tent (C k) t:ℤ) := shape k t h

lemma initial {n : ℕ} (hn : 3 ≤ n) (hu : n<8) : derived n=0 := by
  interval_cases n <;> decide

lemma grows (k : ℕ) : k+8 ≤ rowStart k := by
  induction k with
  | zero => decide
  | succ k ih => rw [starts_len]; have := room k;omega

lemma row_cover {n : ℕ} (hn : 8 ≤ n) :
    ∃ k t : ℕ, n=rowStart k+t ∧ t<A164316 (k+2) := by
  have ex : ∃ k : ℕ, n<rowStart (k+1) := ⟨n,by have := grows (n+1);omega⟩
  let j:=Nat.find ex
  have upper : n<rowStart (j+1) := Nat.find_spec ex
  have lower : rowStart j ≤ n := by
    by_cases h : j=0
    · rw [h]; exact hn
    · have bad := Nat.find_min ex (show j-1<j by omega)
      have he : j-1+1=j := by omega
      change ¬ n<rowStart (j-1+1) at bad;rw [he] at bad;omega
  rw [starts_len] at upper
  exact ⟨j,n-rowStart j,by omega,by omega⟩

lemma row_first (k : ℕ) : derived (rowStart k)=1 := by
  have h := shape' k 0 (by have := room k;omega)
  simpa [tent,show 0<C k by have := C_pos k;omega] using h

lemma row_before (k : ℕ) : derived (rowStart k-1)=0 := by
  cases k with
  | zero => decide
  | succ k =>
    have r:=room k
    have e : rowStart (k+1)-1=rowStart k+(A164316 (k+2)-1) := by rw [starts_len];omega
    rw [e,shape' k _ (by omega)]
    unfold tent;split <;> omega

lemma row_previous (k t : ℕ) (ht : t<A164316 (k+2)) :
    derived (rowStart k+t-1) = ((if t=0 then 0 else tent (C k) (t-1):ℕ):ℤ) := by
  by_cases z : t=0
  · subst t;simpa using row_before k
  · rw [if_neg z,show rowStart k+t-1=rowStart k+(t-1) by omega,shape' k _ (by omega)]

lemma row_next (k t : ℕ) (ht : t<A164316 (k+2)) :
    derived (rowStart k+t+1) = ((if t+1<A164316 (k+2) then tent (C k) (t+1) else 1:ℕ):ℤ) := by
  by_cases small : t+1<A164316 (k+2)
  · rw [if_pos small,Nat.add_assoc,shape' k _ small]
  · rw [if_neg small,show rowStart k+t+1=rowStart (k+1) by rw [starts_len];omega,row_first];rfl

lemma at_peak (k t : ℕ) (ht : t<A164316 (k+2)) :
    strictPeak (rowStart k+t) ↔ t+1=C k := by
  have g:=grows k;have r:=room k;have pos:=C_pos k
  unfold strictPeak;rw [row_previous k t ht,row_next k t ht,shape' k t ht]
  unfold tent;split_ifs <;> omega

lemma abscissa (k : ℕ) : A179070 (k+7)=rowStart k+(C k-1) := by
  have h:=start_eq (k+3);have v:=C_rec k;have p:=C_pos k
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  unfold rowStart;dsimp only [C] at *;omega

lemma exact_peaks (n : ℕ) :
    strictPeak n ↔ ∃ k : ℕ, n=A179070 (k+7) ∧ derived n=(C k:ℤ) := by
  constructor
  · intro H
    have hn : 8 ≤ n := by
      by_contra! h
      have h4:=H.1;have hlt:=H.2.1
      rw [initial (by omega) h,initial (n:=n-1) (by omega) (by omega)] at hlt
      omega
    obtain ⟨k,t,rfl,ht⟩ := row_cover hn
    have peak:=(at_peak k t ht).mp H
    refine ⟨k,by rw [abscissa];omega,?_⟩
    rw [shape' k t ht];unfold tent;split <;> omega
  · rintro ⟨k,rfl,_⟩
    have p:=C_pos k; have r:=room k
    rw [abscissa,at_peak k _ (by omega)];omega

lemma step (n : ℕ) (hn : 3 ≤ n) :
    -1 ≤ derived (n+1)-derived n ∧ derived (n+1)-derived n ≤ 1 := by
  by_cases h : n<8
  · interval_cases n <;> decide
  obtain ⟨k,t,rfl,ht⟩ := row_cover (n:=n) (by omega)
  have pos:=C_pos k; have r:=room k
  rw [row_next k t ht,shape' k t ht]
  unfold tent;split_ifs <;> omega

theorem result : OMA.S_oeis_a356996.Statement :=
  ⟨fun _ => initial,fun k=>⟨starts_len k,shape k⟩,exact_peaks,step⟩

end BalaDerived

theorem OMA.solution : type_of% @OMA.S_oeis_a356996.main := BalaDerived.result
