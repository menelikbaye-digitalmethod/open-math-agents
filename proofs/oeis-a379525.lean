import OMAStatements.S_oeis_a379525

/-!
# Every positive integer occurs in the digit-square sequence

First visits send distinct values into the much smaller range of decimal digit-square sums. A counting argument at successively larger powers of ten forces some value to recur infinitely. Decimal shifts preserve digit-square sums, and the resulting recurrent values lead to one. Its successive visits produce every positive integer.

Source: https://oeis.org/A379525
-/

-- Credit: @KoaOkano

namespace A379525Walk

open OMA.S_oeis_a379525

theorem digit_bound {x t : ℕ} (hx : x < 10^t) : ds x ≤ 81*t := by
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 10) x).2 hx
  have aux (l : List ℕ) (h : ∀ d ∈ l, d < 10) :
      (l.map (· ^ 2)).sum ≤ 81*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := h a (by simp)
      have hb := ih (fun d hd => h d (by simp [hd]))
      have hc : a^2 ≤ 9^2 := Nat.pow_le_pow_left (by omega) 2
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact (aux _ (fun _ h => Nat.digits_lt_base (by decide) h)).trans (by omega)

theorem digit_pos {x : ℕ} (hx : 0 < x) : 0 < ds x := by
  let l := Nat.digits 10 x
  have hn : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  let d := l.getLast hn
  have hd : 0 < d := Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hx.ne')
  have hm : d^2 ∈ l.map (· ^ 2) := List.mem_map.mpr ⟨d,List.getLast_mem hn,rfl⟩
  exact (show 0 < d^2 by positivity).trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm)

theorem digit_split (a b t : ℕ) (hb : b < 10^t) :
    ds (b + 10^t*a) = ds b + ds a := by
  by_cases ha : a = 0
  · simp [ha,ds]
  have h := (Nat.digits_length_le_iff (by decide : 1 < 10) b).2 hb
  have he := Nat.digits_append_zeroes_append_digits (b := 10) (n := b)
    (k := t - (Nat.digits 10 b).length) (m := a) (by decide) (by omega)
  rw [Nat.add_sub_of_le h] at he
  simp [ds, ←he]

theorem digit_shift (a t : ℕ) : ds (10^t*a) = ds a := by
  simpa [ds] using digit_split a 0 t (by positivity)

theorem digit_nines (t : ℕ) : ds (10^t-1) = 81*t := by
  induction t with
  | zero => simp [ds]
  | succ t ih =>
    have hp : 0 < 10^t := by positivity
    have he : 10^(t+1)-1 = 9+10^1*(10^t-1) := by rw [pow_succ]; omega
    rw [he,digit_split _ _ _ (by decide),ih]
    have : ds 9 = 81 := by decide +kernel
    omega

theorem grow_nines {x t : ℕ} (hx : 0 < x) (ht : x ≤ 10^t) (j : ℕ) :
    ds (x*(10^(t+j)-1)) = ds (x*(10^t-1)) + 81*j := by
  have hp : 0 < 10^t := by positivity
  have hq : 0 < 10^j := by positivity
  have hr : 10^t-x < 10^t := by omega
  have e₁ : x*(10^t-1) = (10^t-x) + 10^t*(x-1) := by
    zify [show 1 ≤ x by omega, ht,show 1 ≤ 10^t by omega]; ring
  have e₂ : x*(10^(t+j)-1) =
      (10^t-x) + 10^t*((10^j-1)+10^j*(x-1)) := by
    have hqt : 1 ≤ (10:ℕ)^(t+j) := by exact Nat.succ_le_of_lt (pow_pos (by decide) _)
    zify [hqt,ht,show 1 ≤ x by omega,show 1 ≤ 10^j by omega]
    rw [pow_add]; ring
  rw [e₁,e₂,digit_split _ _ _ hr,digit_split _ _ _ hr,
    digit_split _ _ _ (by omega : 10^j-1 < 10^j),digit_nines]
  omega

end A379525Walk

namespace A379525Walk

open OMA.S_oeis_a379525 Finset

def seq (t : ℕ) := (build t).headD 0
def visits (x : ℕ) : Set ℕ := {t | seq t = x}
def Seen (x : ℕ) := ∃ t, seq t = x

theorem nonempty_build (t : ℕ) : build t ≠ [] := by
  induction t with
  | zero => decide
  | succ t ih => cases e : build t <;> simp_all [build]

theorem extend_build (t : ℕ) : build (t+1) = seq (t+1) :: build t := by
  cases e : build t with
  | nil => exact False.elim (nonempty_build t e)
  | cons x l => simp [seq,build,e]

theorem transition (t : ℕ) : seq (t+1) =
    if (build t).count (seq t) = 1 then ds (seq t) else (build t).count (seq t) * seq t := by
  cases e : build t with
  | nil => exact False.elim (nonempty_build t e)
  | cons x l => simp [seq,build,e]

theorem count_build (x t : ℕ) :
    (build t).count x = ((range (t+1)).filter (fun i => seq i = x)).card := by
  induction t with
  | zero =>
    rw [show range (0+1) = {0} by decide,filter_singleton]
    change [1].count x = (if 1 = x then ({0}:Finset ℕ) else ∅).card
    by_cases h : 1 = x
    · subst x;decide
    · simp [h,Ne.symm h]
  | succ t ih =>
    rw [extend_build, List.count_cons, ih, range_add_one (n:=t+1),filter_insert]
    by_cases h : seq (t+1) = x <;> simp [h,beq_iff_eq,Finset.mem_filter]

theorem first_transition {x : ℕ} (hx : Seen x) :
    ∃ t, seq t = x ∧ seq (t+1) = ds x := by
  let t := Nat.find hx
  have ht : seq t = x := Nat.find_spec hx
  have hset : ((range (t+1)).filter (fun i => seq i = x)) = {t} := by
    ext i
    simp only [mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨hi,hx'⟩
      have := Nat.find_min' hx hx'
      change t ≤ i at this
      omega
    · rintro rfl
      exact ⟨by omega,ht⟩
  refine ⟨t,ht,?_⟩
  rw [transition,ht,count_build,hset];simp

theorem digit_seen {x : ℕ} (hx : Seen x) : Seen (ds x) := by
  obtain ⟨t,_,h⟩ := first_transition hx
  exact ⟨t+1,h⟩

theorem multiple_before {x j t : ℕ} (hj : 2 ≤ j) (h : j ≤ (build t).count x) : Seen (j*x) := by
  induction t with
  | zero =>
    have hle := List.count_le_length (l := build 0) (a := x)
    have : (build 0).length = 1 := rfl
    omega
  | succ t ih =>
    by_cases prev : j ≤ (build t).count x
    · exact ih prev
    have he : seq (t+1) = x := by
      by_contra hn
      rw [extend_build,List.count_cons] at h
      simp [hn,beq_iff_eq] at h
      omega
    have hc : (build (t+1)).count x = j := by
      rw [extend_build,he,List.count_cons_self] at h ⊢
      omega
    refine ⟨t+2,?_⟩
    rw [transition,he,hc,if_neg (by omega)]

theorem enough_visits {x j : ℕ} (h : ¬ (visits x).Finite ∨ j ≤ (visits x).ncard) :
    ∃ t, j ≤ (build t).count x := by
  classical
  obtain ⟨s,hs,hc⟩ : ∃ s : Finset ℕ, (s : Set ℕ) ⊆ visits x ∧ j ≤ s.card := by
    by_cases hf : (visits x).Finite
    · refine ⟨hf.toFinset, by simp, ?_⟩
      rw [←Set.ncard_eq_toFinset_card _ hf]
      exact h.resolve_left (fun hn => hn hf)
    · obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hf j
      exact ⟨s,hs,he.ge⟩
  let t := s.sup id
  refine ⟨t,?_⟩
  rw [count_build]
  apply hc.trans (card_le_card _)
  intro i hi
  exact mem_filter.mpr ⟨mem_range.mpr (by have := le_sup (f:=id) hi; change i ≤ t at this; omega), hs hi⟩

theorem multiple_seen {x j : ℕ} (hj : 2 ≤ j)
    (h : ¬ (visits x).Finite ∨ j ≤ (visits x).ncard) : Seen (j*x) := by
  obtain ⟨t,ht⟩ := enough_visits h
  exact multiple_before hj ht

end A379525Walk

namespace A379525Walk

open OMA.S_oeis_a379525

/-- A multiple with two successive digit-square sums, first above B and then at most 243. -/
theorem jump_certificate (B : ℕ) : ∃ K : ℕ, ∀ x t : ℕ, 0 < x → x < 10^t →
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 10^(K*(t+1)) ∧ B < ds (j*x) ∧ ds (ds (j*x)) ≤ 243 := by
  let b : ℕ := 1000000000
  refine ⟨1+161*b*(B+164),?_⟩
  intro x t hx ht
  have htpos : 0 < t := by by_contra! h; simp [show t=0 by omega] at ht;omega
  let s := ds (x*(10^t-1))
  have hs : s ≤ 162*t := by
    apply le_trans (digit_bound (t:=t+t) ?_) (by omega)
    rw [pow_add]
    exact (Nat.mul_le_mul_left x (Nat.sub_le _ _)).trans_lt
      (Nat.mul_lt_mul_of_pos_right ht (by positivity))
  let R := B+162*t+1
  let k := Nat.log b R + 1
  let q := b^k
  have hq : R < q := Nat.lt_pow_succ_log_self (by decide : 1 < 1000000000) R
  have hq' : q ≤ b*R := by
    dsimp [q,k];rw [pow_succ'];exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by dsimp [R];omega))
  let c := 81 + s%81
  have hc : 81 ≤ c ∧ c ≤ 161 := by dsimp [c];omega
  have hqmod : q % 81 = 1 := by
    change (1000000000:ℕ)^k % 81 = 1
    rw [Nat.pow_mod];norm_num
  have hsmod : (c*q)%81 = s%81 := by rw [Nat.mul_mod,hqmod];simp [c,Nat.add_mod]
  have hsle : s ≤ c*q := by
    have h : q ≤ c*q := Nat.le_mul_of_pos_left _ (by omega)
    dsimp [R] at hq;omega
  let z := (c*q-s)/81
  have hz : s+81*z = c*q := by dsimp [z];omega
  have hz' : t+z ≤ (1+161*b*(B+164))*(t+1) := by
    have hr : R ≤ (B+164)*(t+1) := by dsimp [R];nlinarith [Nat.zero_le (B*t)]
    have hu := Nat.mul_le_mul hc.2 (hq'.trans (Nat.mul_le_mul_left b hr))
    nlinarith
  let j := 10^(t+z)-1
  have hj : 2 ≤ j := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ t+z by omega)
    dsimp [j];norm_num at h;omega
  have hj' : j ≤ 10^((1+161*b*(B+164))*(t+1)) :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hz')
  have he : ds (j*x) = c*q := by
    rw [Nat.mul_comm j x];exact (grow_nines hx ht.le z).trans hz
  have hshift : q=10^(9*k) := by dsimp [q,b];rw [pow_mul];norm_num
  refine ⟨j,hj,hj',?_,?_⟩
  · rw [he];have := Nat.le_mul_of_pos_left q (show 0<c by omega)
    dsimp [R] at hq;omega
  · rw [he,hshift,Nat.mul_comm c,digit_shift]
    exact digit_bound (t:=3) (by norm_num;omega)

end A379525Walk

namespace A379525Walk
open Finset OMA.S_oeis_a379525
open scoped Classical

noncomputable def below (N : ℕ) := (range N).filter Seen
noncomputable abbrev freq (x : ℕ) := (visits x).ncard

theorem seq_pos (t : ℕ) : 0 < seq t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [transition];split
    · exact digit_pos ih
    · apply Nat.mul_pos _ ih
      apply List.count_pos_iff.mpr
      cases e : build t with
      | nil => exact False.elim (nonempty_build t e)
      | cons x l => simp [seq,e]

noncomputable def firstIndex (x : ℕ) := if h : Seen x then (first_transition h).choose else 0

theorem first_props {x : ℕ} (hx : Seen x) :
    seq (firstIndex x) = x ∧ seq (firstIndex x+1) = ds x := by
  simpa [firstIndex,hx] using (first_transition hx).choose_spec

noncomputable def arrivals (hf : ∀ x, (visits x).Finite) (Y : ℕ) :=
    (below Y).biUnion (fun y => (hf y).toFinset)

theorem first_arrival {x Y : ℕ} (hf : ∀ x, (visits x).Finite) (hx : Seen x) (hd : ds x < Y) :
    firstIndex x + 1 ∈ arrivals hf Y := by
  apply mem_biUnion.mpr
  refine ⟨ds x, mem_filter.mpr ⟨mem_range.mpr hd,digit_seen hx⟩,?_⟩
  apply (hf _).mem_toFinset.mpr
  exact (first_props hx).2

theorem small_digits_bounded (hf : ∀ x, (visits x).Finite) :
    ∃ B, ∀ x, Seen x → ds x ≤ 243 → x ≤ B := by
  let s := (arrivals hf 244).image (fun i => seq (i-1))
  refine ⟨s.sup id,?_⟩
  intro x hx hd
  have mem : x ∈ s := mem_image.mpr
    ⟨firstIndex x+1, first_arrival hf hx (by omega), by simpa using (first_props hx).1⟩
  exact le_sup (f:=id) mem

theorem count_bound (hf : ∀ x, (visits x).Finite) (X Y H : ℕ)
    (h : ∀ x < X, ds x < Y) (hfq : ∀ y < Y, freq y ≤ H) :
    (below X).card ≤ (below Y).card * H := by
  have hinj : (below X).card ≤ (arrivals hf Y).card := by
    apply card_le_card_of_injOn (fun x => firstIndex x + 1)
    · intro x hx
      obtain ⟨hb,hx⟩ := mem_filter.mp hx
      exact first_arrival hf hx (h _ (mem_range.mp hb))
    · intro a ha b hb hab
      have he : firstIndex a = firstIndex b := Nat.succ.inj hab
      exact (first_props (mem_filter.mp ha).2).1.symm.trans (he ▸ (first_props (mem_filter.mp hb).2).1)
  apply hinj.trans
  apply (card_biUnion_le ..).trans
  calc
    _ ≤ ∑ _y ∈ below Y, H := sum_le_sum (fun y hy => by
        rw [←Set.ncard_eq_toFinset_card _ (hf y)]
        exact hfq y (mem_range.mp (mem_filter.mp hy).1))
    _ = _ := by simp

theorem frequency_bound (hf : ∀ x, (visits x).Finite) :
    ∃ K, ∀ x t : ℕ, x < 10^t → freq x ≤ 10^(K*(t+1)) := by
  obtain ⟨B,hB⟩ := small_digits_bounded hf
  obtain ⟨K,hK⟩ := jump_certificate B
  refine ⟨K,?_⟩
  intro x t ht
  by_cases hx : x = 0
  · subst x
    have : visits 0 = ∅ := by
      ext i;change (seq i=0) ↔ False; exact iff_false_intro (Nat.ne_of_gt (seq_pos i))
    simp [freq,this]
  obtain ⟨j,hj,hcap,hl,hs⟩ := hK x t (by omega) ht
  by_contra! h
  have hm := multiple_seen (x:=x) hj (Or.inr (hcap.trans h.le))
  exact (hl.not_ge (hB _ (digit_seen hm) hs))

theorem freq_le_below {x X : ℕ} (hx : 0 < x) (hX : freq x * x < X) :
    freq x ≤ (below X).card := by
  classical
  rw [←card_range (freq x)]
  apply card_le_card_of_injOn (fun i => (i+1)*x)
  · intro i hi
    have h := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_le_mul_right _ h).trans_lt hX),?_⟩
    rcases i with _ | i
    · simp only [zero_add,one_mul]
      by_contra hn
      have he : visits x = ∅ := by
        ext t; change (seq t=x) ↔ False
        exact ⟨fun ht => hn ⟨t,ht⟩,False.elim⟩
      simp [freq,he] at h
    · exact multiple_seen (by omega) (Or.inr h)
  · intro a _ b _ he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hx he)

end A379525Walk

namespace A379525Walk
open Finset OMA.S_oeis_a379525
open scoped Classical

abbrev block (m : ℕ) : ℕ := 10^(10^m)

theorem block_estimates (hf : ∀ x, (visits x).Finite) :
    ∃ D : ℕ, 2 ≤ D ∧
    (∀ m x : ℕ, x < block m → freq x ≤ 10^(D*(m+1))) ∧
    ∀ m : ℕ, (below (block (10^m))).card ≤ 10^(D*(m+1)) := by
  obtain ⟨K,hK⟩ := frequency_bound hf
  let C := 3*K+3
  have coarse (m : ℕ) : (below (block m)).card ≤ 10^(C*(m+1)) := by
    have hsmall (x : ℕ) (hx : x < block m) : ds x < 10^(m+2) := by
      have := digit_bound hx
      rw [pow_add];norm_num
      have : 0 < (10:ℕ)^m := by positivity
      omega
    have h := count_bound hf (block m) (10^(m+2)) (10^(K*(m+2+1))) hsmall
      (fun y hy => hK y _ hy)
    have hcard : (below (10^(m+2))).card ≤ 10^(m+2) :=
      (card_filter_le ..).trans_eq (card_range _)
    apply h.trans
    calc
      _ ≤ 10^(m+2)*10^(K*(m+2+1)) := Nat.mul_le_mul_right _ hcard
      _ ≤ _ := by rw [←pow_add];apply Nat.pow_le_pow_right (by decide);dsimp [C];nlinarith
  let J := 2*K+1
  let E := C*(J+1)
  have hE (m x : ℕ) (hx : x < block m) : freq x ≤ 10^(E*(m+1)) := by
    by_cases h0 : x=0
    · subst x
      apply le_trans (hK 0 0 (by decide))
      apply Nat.pow_le_pow_right (by decide)
      simpa using (show K ≤ C from by dsimp [C];omega).trans
        ((Nat.le_mul_of_pos_right C (Nat.succ_pos J)).trans (Nat.le_mul_of_pos_right E (Nat.succ_pos m)))
    have hy : freq x * x < block (m+J) := by
      have h := Nat.mul_lt_mul_of_le_of_lt (hK x _ hx) hx (by positivity : 0 < 10^(K*(10^m+1)))
      apply h.trans_le
      change 10^(K*(10^m+1))*10^(10^m) ≤ _
      rw [←pow_add];apply Nat.pow_le_pow_right (by decide)
      rw [pow_add]
      have hp : 1 ≤ (10:ℕ)^m := Nat.succ_le_of_lt (pow_pos (by decide) _)
      have hJ : J ≤ (10:ℕ)^J := (Nat.lt_pow_self (by decide : 1 < 10)).le
      apply le_trans _ (Nat.mul_le_mul_left (10^m) hJ)
      dsimp [J];nlinarith [Nat.mul_le_mul_left K hp]
    apply (freq_le_below (by omega : 0 < x) hy).trans ((coarse (m+J)).trans _)
    apply Nat.pow_le_pow_right (by decide);dsimp [E];nlinarith [Nat.zero_le (C*m*J)]
  let D := 3*(C+E)+2
  refine ⟨D,by dsimp [D];omega,?_,?_⟩
  · intro m x hx
    apply (hE m x hx).trans
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (by dsimp [D];omega)
  intro m
  have hd (x : ℕ) (hx : x < block (10^m)) : ds x < block (m+2) := by
    have h := digit_bound hx
    have hz : 81*(10:ℕ)^(10^m) < 10^(2+10^m) := by
      rw [pow_add];norm_num
    apply h.trans_lt (hz.trans_le _)
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_add];norm_num
    have := pow_pos (by decide : 0 < 10) m;omega
  have h := count_bound hf _ _ _ hd (hE (m+2))
  apply h.trans ((Nat.mul_le_mul_right _ (coarse (m+2))).trans _)
  rw [←pow_add];apply Nat.pow_le_pow_right (by decide)
  dsimp [D];nlinarith

end A379525Walk

namespace A379525Walk
open Finset OMA.S_oeis_a379525
open scoped Classical

theorem earlier {t x : ℕ} (hx : x ∈ build t) : ∃ i ≤ t, seq i = x := by
  induction t with
  | zero =>
    have : 1 = x := by simpa [build,eq_comm] using hx
    exact ⟨0,by omega,this⟩
  | succ t ih =>
    rw [extend_build,List.mem_cons] at hx
    rcases hx with h | h
    · exact ⟨t+1,le_rfl,h.symm⟩
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩

theorem prefix_bound {t G : ℕ} (hG : 0 < G)
    (he : ∀ i < t, seq (i+1) ≤ G*seq i) :
    ∀ x ∈ build t, x ≤ G^(build t).toFinset.card := by
  induction t with
  | zero =>
    intro x hx
    have : x = 1 := by simpa [build] using hx
    subst x;simpa [build] using (show 1 ≤ G by omega)
  | succ t ih =>
    have prev := ih (fun i hi => he i (by omega))
    have hhead : seq t ∈ build t := by
      cases h : build t with
      | nil => exact False.elim (nonempty_build t h)
      | cons a l => simp [seq,h]
    rw [extend_build,List.toFinset_cons]
    intro x hx
    by_cases h : seq (t+1) ∈ (build t).toFinset
    · rw [insert_eq_of_mem h]
      rcases List.mem_cons.mp hx with h' | h'
      · exact prev _ (h' ▸ List.mem_toFinset.mp h)
      · exact prev _ h'
    · rw [card_insert_of_notMem h,pow_succ']
      rcases List.mem_cons.mp hx with rfl | h'
      · exact (he t (by omega)).trans (Nat.mul_le_mul_left _ (prev _ hhead))
      · exact (prev _ h').trans (Nat.le_mul_of_pos_left _ hG)

theorem excursion (hf : ∀ x, (visits x).Finite) (N G : ℕ) (hG : 0 < G)
    (hd : ∀ x < N, ds x ≤ G) (hF : ∀ x < N, freq x ≤ G) :
    N ≤ G^((below N).card+1) := by
  have hreach : ∃ t, N ≤ seq t := by
    let i := (arrivals hf N).sup id + 1
    refine ⟨i,?_⟩
    by_contra! h
    have hm : i ∈ arrivals hf N := by
      refine mem_biUnion.mpr ⟨seq i,mem_filter.mpr ⟨mem_range.mpr h,⟨i,rfl⟩⟩,?_⟩
      exact (hf _).mem_toFinset.mpr rfl
    have hh := le_sup (f:=id) hm
    change (arrivals hf N).sup id + 1 ≤ (arrivals hf N).sup id at hh
    omega
  let t := Nat.find hreach
  have ht : N ≤ seq t := Nat.find_spec hreach
  have hprev (i : ℕ) (hi : i < t) : seq i < N := Nat.lt_of_not_ge (Nat.find_min hreach hi)
  have hstep (i : ℕ) (hi : i < t) : seq (i+1) ≤ G*seq i := by
    have hi' := hprev i hi
    rw [transition];split
    · exact (hd _ hi').trans (Nat.le_mul_of_pos_right _ (seq_pos i))
    · apply Nat.mul_le_mul_right
      apply le_trans _ (hF _ hi')
      rw [count_build,freq,Set.ncard_eq_toFinset_card _ (hf _)]
      exact card_le_card (fun j hj => (hf _).mem_toFinset.mpr (mem_filter.mp hj).2)
  have hhead : seq t ∈ build t := by
    cases h : build t with
    | nil => exact False.elim (nonempty_build t h)
    | cons a l => simp [seq,h]
  apply ht.trans ((prefix_bound hG hstep _ hhead).trans _)
  apply Nat.pow_le_pow_right hG
  apply le_trans _ (card_insert_le (seq t) (below N))
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,rfl⟩ := earlier (List.mem_toFinset.mp hx)
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (hprev i hi),⟨i,rfl⟩⟩)

end A379525Walk

namespace A379525Walk
open Finset OMA.S_oeis_a379525
open scoped Classical

theorem recurrence : ∃ x, (visits x).Infinite := by
  by_contra! hf
  obtain ⟨D,hD,hfreq,hsize⟩ := block_estimates hf
  let m := 4*(D+2)
  let G := 10^(D*(10^m+1))
  let N := block (10^m)
  have hd (x : ℕ) (hx : x < N) : ds x ≤ G := by
    apply (digit_bound hx).trans
    calc 81*10^(10^m) ≤ 10^2*10^(10^m) := Nat.mul_le_mul_right _ (by decide)
         _ ≤ _ := by
           rw [←pow_add];apply Nat.pow_le_pow_right (by decide)
           apply le_trans _ (Nat.mul_le_mul_right ((10:ℕ)^m+1) hD)
           generalize (10:ℕ)^m = u
           omega
  have hbound := excursion hf N G (by dsimp [G];positivity) hd (hfreq (10^m))
  have hcard : (below N).card+1 ≤ 10^(D*(m+1)+1) := by
    have := hsize m
    rw [pow_succ]
    have hp := pow_pos (by decide : 0 < 10) (D*(m+1))
    dsimp [N];omega
  have hcoeff : D*(10^m+1) ≤ 10^(D+m+1) := by
    have hd' : D ≤ 10^D := (Nat.lt_pow_self (by decide : 1 < 10)).le
    have hp := pow_pos (by decide : 0 < 10) m
    rw [pow_succ,pow_add]
    have hh : 10^m+1 ≤ 10^m*10 := by omega
    simpa [Nat.mul_assoc] using Nat.mul_le_mul hd' hh
  have hsquare (n : ℕ) : n^2 < 10^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ (10:ℕ) n]
      have hlt : n < 10^n := Nat.lt_pow_self (by decide : 1 < 10)
      nlinarith
  have hsmall : D+m+1+(D*(m+1)+1) < 10^m := by
    apply lt_of_le_of_lt _ (hsquare m)
    dsimp [m];nlinarith
  have he : D*(10^m+1)*((below N).card+1) < 10^(10^m) := by
    apply (Nat.mul_le_mul hcoeff hcard).trans_lt
    rw [←pow_add]
    exact Nat.pow_lt_pow_right (by decide) hsmall
  have contra : G^((below N).card+1) < N := by
    dsimp [G,N,block];rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) he
  omega

end A379525Walk

namespace A379525Walk
open OMA.S_oeis_a379525

private def reaches : ℕ → ℕ → Bool
  | 0, x => x == 1 || x == 4
  | j+1, x => x == 1 || x == 4 || reaches j (ds x)

private theorem reaches_sound {n x : ℕ} (h : reaches n x = true) :
    ∃ j, ds^[j] x = 1 ∨ ds^[j] x = 4 := by
  induction n generalizing x with
  | zero =>
    simp [reaches] at h
    exact ⟨0,h⟩
  | succ n ih =>
    simp only [reaches,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0,h⟩
    · obtain ⟨j,hj⟩ := ih h
      exact ⟨j+1, by simpa only [Function.iterate_succ_apply] using hj⟩

private theorem decimal_table : ∀ x : Fin 244, 0 < x.val → reaches 25 x.val = true := by
  decide +kernel

theorem small_sink {x : ℕ} (hx : 0 < x) (h : x ≤ 243) :
    ∃ j, ds^[j] x = 1 ∨ ds^[j] x = 4 :=
  reaches_sound (decimal_table ⟨x,by omega⟩ hx)

theorem digit_lt {x : ℕ} (hx : 243 < x) : ds x < x := by
  by_cases h : x < 1000
  · exact (digit_bound (t:=3) h).trans_lt hx
  let t := Nat.log 10 x
  have ht : 3 ≤ t := Nat.le_log_of_pow_le (by decide) (show 10^3 ≤ x by omega)
  have hp (r : ℕ) : 81*(r+3+1) < 10^(r+3) := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [show r+1+3 = (r+3)+1 by omega,pow_succ]
      omega
  have hd := digit_bound (Nat.lt_pow_succ_log_self (by decide : 1 < 10) x)
  have hlarge := hp (t-3)
  rw [Nat.sub_add_cancel ht] at hlarge
  exact hd.trans_lt (hlarge.trans_le (Nat.pow_log_le_self 10 (by omega)))

end A379525Walk

namespace A379525Walk
open Finset OMA.S_oeis_a379525

theorem recurrent_digit_multiple {x : ℕ} (hx : (visits x).Infinite) (a : ℕ) (ha : 0 < a) :
    (visits (ds (a*x))).Infinite := by
  classical
  have hpos : 0 < x := by
    obtain ⟨i,hi⟩ := hx.nonempty
    change seq i = x at hi
    exact hi ▸ seq_pos i
  intro hf
  let S := hf.toFinset.image (fun i => seq (i-1))
  let k := S.sup id + 1
  have hk : 2 ≤ 10^k := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ k by dsimp [k];omega)
    norm_num at h;omega
  have hv : Seen (10^k*(a*x)) := by
    rw [←Nat.mul_assoc]
    exact multiple_seen (hk.trans (Nat.le_mul_of_pos_right _ ha)) (Or.inl hx)
  obtain ⟨i,hi,hi'⟩ := first_transition hv
  rw [digit_shift] at hi'
  have hm : 10^k*(a*x) ∈ S := by
    refine mem_image.mpr ⟨i+1,hf.mem_toFinset.mpr hi',by simpa using hi⟩
  have huv : 10^k*(a*x) ≤ S.sup id := le_sup (f:=id) hm
  have hbig := (show k < 10^k from Nat.lt_pow_self (by decide : 1 < 10)).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos ha hpos))
  exact (Nat.not_succ_le_self _) (hbig.trans_le huv).le

theorem recurrent_digit {x : ℕ} (hx : (visits x).Infinite) : (visits (ds x)).Infinite := by
  simpa using recurrent_digit_multiple hx 1 (by decide)

theorem one_recurrent : (visits 1).Infinite := by
  classical
  let r := Nat.find recurrence
  have hr : (visits r).Infinite := Nat.find_spec recurrence
  have hrpos : 0 < r := by
    obtain ⟨i,hi⟩ := hr.nonempty
    change seq i = r at hi
    exact hi ▸ seq_pos i
  have hsmall : r ≤ 243 := by
    by_contra! h
    exact (digit_lt h).not_ge (Nat.find_min' recurrence (recurrent_digit hr))
  have allrec (j : ℕ) : (visits (ds^[j] r)).Infinite := by
    induction j with
    | zero => exact hr
    | succ j ih => simpa only [Function.iterate_succ_apply'] using recurrent_digit ih
  obtain ⟨j,h | h⟩ := small_sink hrpos hsmall
  · simpa [h] using allrec j
  · have hr4 : (visits 4).Infinite := by simpa [h] using allrec j
    have hh := recurrent_digit_multiple hr4 25 (by decide)
    have he : ds (25*4) = 1 := by decide +kernel
    rwa [he] at hh

end A379525Walk

open A379525Walk OMA.S_oeis_a379525 in
theorem OMA.solution : type_of% @OMA.S_oeis_a379525.main := by
  intro m hm
  by_cases h : m=1
  · exact ⟨1,by decide,by subst m;rfl⟩
  obtain ⟨i,hi⟩ := multiple_seen (x:=1) (j:=m) (by omega) (Or.inl one_recurrent)
  exact ⟨i+1,by omega,by simpa [a,seq] using hi⟩
