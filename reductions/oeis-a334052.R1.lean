import OMAStatements.S_oeis_a334052

/-!
The greedy partial-sum sequence of OEIS A334052 can be proved to continue forever
by checking finitely many of its actual terms. The last 12189 terms of the prefixes
ending at 13056 and 155724 agree. Each offset in the intervening block is at most
12188, so its validity and the failure of every smaller offset depend only on the
shared window. Translating the prefix-sum witnesses across the period preserves
the least offset at every future step.
-/

-- Credit: @DanielZagaynov

/-! Transfer a zero-based recurrence certificate for A334052 to the original
list-based sequence, including the least-valid-offset condition. -/

namespace A334052Certificate
open OMA.S_oeis_a334052

private def ValidOffset (f p : ℕ → ℕ) (j i : ℕ) : Prop :=
  ∃ e : ℕ, j-i < e ∧ e ≤ j ∧ p e = p (j-i) + f j

private def pref (f : ℕ → ℕ) (n : ℕ) := (List.range n).map f

private theorem pref_len (f : ℕ → ℕ) (n : ℕ) : (pref f n).length=n := by simp [pref]

private theorem pref_succ (f : ℕ → ℕ) (n : ℕ) : pref f (n+1)=pref f n++[f n] := by
  simp [pref,List.range_succ]

private theorem block_sum (f : ℕ → ℕ) (b k : ℕ) :
    ((List.range' b k).map f).sum = ∑ t ∈ Finset.range k, f (b+t) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range'_1_concat,Finset.sum_range_succ,ih]

private theorem prefix_diff (f p : ℕ → ℕ) (hs : ∀ n, p (n+1)=p n+f n) (b k : ℕ) :
    p (b+k) = p b + ∑ t ∈ Finset.range k, f (b+t) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc,hs,ih,Finset.sum_range_succ,Nat.add_assoc]

private theorem block_pref (f : ℕ → ℕ) (j i k : ℕ) (hi : i≤j) (hk : k < i) :
    (((pref f (j+1)).drop (j-i)).take (k+1)).sum =
      ∑ t ∈ Finset.range (k+1), f ((j-i)+t) := by
  simp only [pref,List.range_eq_range',←List.map_drop,←List.map_take,List.drop_range',
    Nat.mul_one,Nat.zero_add]
  rw [List.take_range'_of_length_ge (by omega),block_sum]

private theorem ok_iff (f p : ℕ → ℕ) (hs : ∀ n, p (n+1)=p n+f n) (j i : ℕ) (hi : i≤j) :
    ok (pref f (j+1)) i ↔ ValidOffset f p j i := by
  unfold ok ValidOffset
  rw [pref_len,Nat.add_sub_cancel]
  have last : (pref f (j+1)).getLastD 0=f j := by rw [pref_succ,List.getLastD_concat]
  rw [last]
  constructor
  · rintro ⟨k,hk,h⟩
    rw [block_pref f j i k hi hk] at h
    exact ⟨(j-i)+(k+1),by omega,by omega,(prefix_diff f p hs _ _).trans (by rw [h])⟩
  · rintro ⟨e,hl,hr,he⟩
    let k := e-(j-i)-1
    have hk : k < i := by dsimp [k]; omega
    have hb : j-i+(k+1) = e := by dsimp [k]; omega
    refine ⟨k,hk,?_⟩
    rw [block_pref f j i k hi hk]
    have h := prefix_diff f p hs (j-i) (k+1)
    rw [hb,he] at h
    omega

private theorem next_pref (f p : ℕ → ℕ) (hs : ∀ n, p (n+1)=p n+f n) (j : ℕ)
    (hq : 0 < f (j+1)) (hle : f (j+1) ≤ j) (hok : ValidOffset f p j (f (j+1)))
    (hmin : ∀ i, 0 < i → i < f (j+1) → ¬ValidOffset f p j i) :
    next (pref f (j+1))=f (j+1) := by
  let L := pref f (j+1)
  change next L=_
  have len : L.length=j+1 := pref_len _ _
  let test := fun i : ℕ => decide (0 < i) && decide (ok L i)
  have ht : test (f (j+1))=true := by
    have h := (ok_iff f p hs j _ hle).2 hok
    simp [test,L,h,hq]
  have hfound : (List.range L.length).find? test = some (f (j+1)) := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨ht,f (j+1),by simp only [List.length_range,len]; omega,by simp,?_⟩
    intro i hi
    rw [List.getElem_range]
    by_cases hpos : 0 < i
    · have no := (ok_iff f p hs j i (by omega)).not.mpr (hmin i hpos hi)
      simp [test,L,no]
    · simp [test,hpos]
  unfold next
  change ((List.range L.length).find? test).getD 0=_
  rw [hfound]
  rfl

/-- A certificate for the greedy recurrence makes the registered sequence
well-defined and supplies the offsets in its formal statement. -/
theorem solution_of_certificate (f p : ℕ → ℕ)
    (h0 : f 0=1) (h1 : f 1=0) (h2 : f 2=1)
    (hsum : ∀ n, p (n+1)=p n+f n)
    (hnext : ∀ j, 2≤j → 0 < f (j+1) ∧ f (j+1)≤j ∧ ValidOffset f p j (f (j+1)) ∧
      ∀ i, 0 < i → i < f (j+1) → ¬ValidOffset f p j i) :
    type_of% @OMA.S_oeis_a334052.main := by
  have lists (n : ℕ) : build n=pref f (n+3) := by
    induction n with
    | zero => simp [build,pref,h0,h1,h2,List.range_succ]
    | succ n ih =>
      obtain ⟨hp,hl,hg,hm⟩ := hnext (n+2) (by omega)
      have h := next_pref f p hsum (n+2) hp hl hg hm
      rw [build,ih,show n+1+3=(n+3)+1 by omega,pref_succ f (n+3),h]
  have val_a (n : ℕ) : a n=f (n-1) := by
    rw [a,lists,List.getD_eq_getElem _ 0 (by rw [pref_len]; omega)]
    simp [pref]
  intro n hn
  let j := n-2
  have hj : 2≤j := by dsimp [j]; omega
  obtain ⟨hp,hl,hv,_⟩ := hnext j hj
  obtain ⟨e,low,high,hep⟩ := hv
  let i := f (j+1)
  let k := e-(j-i)-1
  change 0 < i at hp
  change i≤j at hl
  change j-i < e at low
  change p e=p (j-i)+f j at hep
  have hk : k < i := by dsimp [k]; omega
  have endpt : j-i+(k+1)=e := by dsimp [k]; omega
  have sum := prefix_diff f p hsum (j-i) (k+1)
  rw [endpt,hep] at sum
  refine ⟨i,hp,hl,k,hk,?_⟩
  rw [val_a,show n-1-1=j by dsimp [j]; omega]
  calc
    _ = ∑ t ∈ Finset.range (k+1), f ((j-i)+t) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [val_a]
      congr 1
      dsimp [j] at *
      omega
    _ = _ := by omega

end A334052Certificate


namespace A334052Certificate

private def wrapped (raw : ℕ → ℕ) (n : ℕ) :=
  if n < 867 then raw n else raw (867 + (n - 867) % 142668)

private theorem wrapped_add (raw : ℕ → ℕ) {n : ℕ} (hn : 867 ≤ n) :
    wrapped raw (n + 142668) = wrapped raw n := by
  rw [wrapped, if_neg (by omega), wrapped, if_neg (by omega)]
  rw [show n + 142668 - 867 = (n - 867) + 142668 by omega, Nat.add_mod_right]

private theorem wrapped_prefix {raw : ℕ → ℕ}
    (cycle : ∀ i, 867 ≤ i → i < 13056 → raw i = raw (i + 142668))
    {n : ℕ} (hn : n < 155724) : wrapped raw n = raw n := by
  unfold wrapped
  split
  · rfl
  next h =>
    by_cases hlast : n < 143535
    · rw [Nat.mod_eq_of_lt (by omega : n-867 < 142668)]
      exact congrArg raw (by omega)
    · have hs := cycle (n - 142668) (by omega) (by omega)
      rw [show n-867=(n-142668-867)+142668 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : n-142668-867 < 142668)]
      rw [show 867+(n-142668-867)=n-142668 by omega,hs]
      exact congrArg raw (by omega)

private def total (f : ℕ → ℕ) (base : ℕ) : ℕ → ℕ
  | 0 => base
  | n + 1 => total f base n + f n

private theorem prefix_delta {f p : ℕ → ℕ} (hp : ∀ n, p (n+1) = p n + f n)
    (period : ∀ n, 867 ≤ n → f (n + 142668) = f n) {n : ℕ} (hn : 867 ≤ n) :
    p (n+142668) + p 867 = p n + p (867+142668) := by
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n h ih =>
    rw [show n + 1 + 142668 = (n + 142668) + 1 by omega, hp (n+142668), hp n, period n h]
    omega

private theorem valid_add {f p : ℕ → ℕ} (hp : ∀ n, p (n+1) = p n + f n)
    (period : ∀ n, 867 ≤ n → f (n+142668) = f n) {j i : ℕ}
    (hij : i ≤ j) (hstart : 867 ≤ j - i) :
    ValidOffset f p (j+142668) i ↔ ValidOffset f p j i := by
  have hs := prefix_delta hp period hstart
  have htarget := period j (by omega)
  have heq : j+142668-i = (j-i)+142668 := by omega
  constructor
  · rintro ⟨e,he,hle,h⟩
    have hidx : e-142668+142668=e := by omega
    have hdelta := prefix_delta hp period (n := e-142668) (by omega)
    rw [hidx] at hdelta
    rw [heq,htarget] at h
    exact ⟨e-142668,by omega,by omega,by omega⟩
  · rintro ⟨e,he,hle,h⟩
    have hdelta := prefix_delta hp period (n := e) (by omega)
    exact ⟨e+142668,by omega,by omega,by rw [heq,htarget]; omega⟩

/-- A finite period certificate with a matching window wider than every chosen offset
supplies the greedy recurrence at every later index. -/
theorem solution_of_cycle (raw pre : ℕ → ℕ)
    (h0 : raw 0 = 1) (h1 : raw 1 = 0) (h2 : raw 2 = 1)
    (hsum : ∀ n, n < 155724 → pre (n+1) = pre n + raw n)
    (hperiod : ∀ i, 867 ≤ i → i < 13056 → raw i = raw (i+142668))
    (hbound : ∀ i, 13056 ≤ i → i < 155724 → raw i ≤ 12188)
    (hnext : ∀ j, 2 ≤ j → j < 155723 → 0 < raw (j+1) ∧ raw (j+1) ≤ j ∧
      ValidOffset raw pre j (raw (j+1)) ∧
      ∀ i, 0 < i → i < raw (j+1) → ¬ ValidOffset raw pre j i) :
    type_of% @OMA.S_oeis_a334052.main := by
  let f := wrapped raw
  let p := total f (pre 0)
  have step (n : ℕ) : p (n+1) = p n + f n := rfl
  have eqf {n : ℕ} (hn : n < 155724) : f n = raw n := wrapped_prefix hperiod hn
  have eqp {n : ℕ} (hn : n ≤ 155724) : p n = pre n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, ih (by omega), eqf (by omega), hsum n (by omega)]
  have eqv {j i : ℕ} (hj : j < 155723) : ValidOffset f p j i ↔ ValidOffset raw pre j i := by
    constructor <;> rintro ⟨e,he,hle,h⟩ <;> refine ⟨e,he,hle,?_⟩
    · rwa [eqp (n := e) (by omega), eqp (n := j-i) (by omega), eqf (n := j) (by omega)] at h
    · rwa [eqp (n := e) (by omega), eqp (n := j-i) (by omega), eqf (n := j) (by omega)]
  have periodic (n : ℕ) (hn : 867 ≤ n) : f (n+142668) = f n := wrapped_add raw hn
  have all (j : ℕ) (hj : 2 ≤ j) :
      (0 < f (j+1) ∧ f (j+1) ≤ j ∧ ValidOffset f p j (f (j+1)) ∧
        ∀ i, 0 < i → i < f (j+1) → ¬ ValidOffset f p j i) ∧
      (13055 ≤ j → f (j+1) ≤ 12188) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj' : j < 155723
      · rw [eqf (n := j+1) (by omega)]
        obtain ⟨hpos,hle,hv,hmin⟩ := hnext j hj hj'
        exact ⟨⟨hpos,hle,(eqv hj').2 hv,fun i hi hi' hv' => hmin i hi hi' ((eqv hj').1 hv')⟩,
          fun h => hbound (j+1) (by omega) (by omega)⟩
      · let t := j-142668
        have hrepr : j=t+142668 := by dsimp [t]; omega
        have hold : 13055 ≤ t := by dsimp [t]; omega
        obtain ⟨⟨hpos,hle,hv,hmin⟩,hb⟩ := ih t (by omega) (by omega)
        have hb' := hb hold
        have hnext' : f (j+1) = f (t+1) := by
          rw [show j+1=(t+1)+142668 by omega]
          exact periodic _ (by omega)
        rw [hnext']
        have v (i : ℕ) (hi : i ≤ f (t+1)) : ValidOffset f p j i ↔ ValidOffset f p t i := by
          rw [hrepr]
          exact valid_add step periodic (by omega) (by omega)
        exact ⟨⟨hpos,by omega,(v _ le_rfl).2 hv,
          fun i hi hi' h => hmin i hi hi' ((v i hi'.le).1 h)⟩,fun _ => hb'⟩
  exact solution_of_certificate f p ((eqf (by decide)).trans h0) ((eqf (by decide)).trans h1)
    ((eqf (by decide)).trans h2) step (fun j hj => (all j hj).1)

end A334052Certificate
namespace A334052Certificate
open OMA.S_oeis_a334052

private def actual (i : ℕ) := a (i+1)
private def actualPre (n : ℕ) := ∑ i ∈ Finset.range n, actual i

private theorem actual_sum (n : ℕ) : actualPre (n+1) = actualPre n + actual n :=
  Finset.sum_range_succ _ _

private theorem build_len (n : ℕ) : (build n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

private theorem build_get {n m i : ℕ} (h : n ≤ m) (hi : i < n+3) :
    (build m).getD i 0 = (build n).getD i 0 := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [build, List.getD_append _ _ _ _ (by rw [build_len]; omega), ih]

private theorem term_in_build (n i : ℕ) (hi : i < n+3) : (build n).getD i 0 = actual i := by
  have h := build_get (m := n+i+1) (n := n) (by omega) hi
  have h' := build_get (m := n+i+1) (n := i+1) (i := i) (by omega) (by omega)
  simpa [actual, a] using h.symm.trans h'

private theorem build_actual (n : ℕ) : build n = pref actual (n+3) := by
  apply List.ext_getElem (by rw [build_len,pref_len])
  intro i hi hj
  simp only [pref, List.getElem_map, List.getElem_range]
  rw [← List.getD_eq_getElem _ 0 hi]
  exact term_in_build _ _ (build_len n ▸ hi)

private theorem actual_next (j : ℕ) (hj : 2 ≤ j) : next (pref actual (j+1)) = actual (j+1) := by
  let n := j-2
  have h := term_in_build (n+1) (n+3) (by omega)
  rw [build] at h
  have hh : (build n ++ [next (build n)]).getD (n+3) 0 = next (build n) := by
    simp [List.getD_eq_getElem?_getD, ← build_len n]
  rw [hh,build_actual] at h
  simpa [show n+3=j+1 by dsimp [n];omega] using h

private theorem actual_valid (j : ℕ) (hj : 2 ≤ j) (hd : 0 < actual (j+1)) :
    0 < actual (j+1) ∧ actual (j+1) ≤ j ∧ ValidOffset actual actualPre j (actual (j+1)) ∧
      ∀ i, 0 < i → i < actual (j+1) → ¬ ValidOffset actual actualPre j i := by
  let L := pref actual (j+1)
  let test (i : ℕ) := decide (0 < i) && decide (ok L i)
  have h := actual_next j hj
  change ((List.range L.length).find? test).getD 0 = actual (j+1) at h
  rw [show L.length = j+1 from pref_len _ _] at h
  cases hh : (List.range (j+1)).find? test with
  | none =>
    rw [hh] at h
    simp at h
    omega
  | some b =>
    rw [hh] at h
    change b = actual (j+1) at h
    subst b
    obtain ⟨ht,i,hi,he,hmin⟩ := List.find?_eq_some_iff_getElem.mp hh
    simp only [List.length_range] at hi
    rw [List.getElem_range] at he
    subst i
    have hok : ok L (actual (j+1)) := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
    refine ⟨hd, by omega, (ok_iff actual actualPre actual_sum _ _ (by omega)).1 hok,?_⟩
    intro d hpos hlt hvalid
    have hbad := hmin d hlt
    rw [List.getElem_range] at hbad
    have hok' := (ok_iff actual actualPre actual_sum j d (by omega)).2 hvalid
    simp [test,L,hpos,hok'] at hbad

end A334052Certificate
namespace OMA.R_oeis_a334052_R1
open OMA.S_oeis_a334052

/-- Every finite transition up to the last recorded position finds a positive offset. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 155724 → 0 < a n

/-- The two windows agree, and the intervening block only uses offsets shorter than the window. -/
def H2 : Prop :=
  (∀ n : ℕ, 868 ≤ n → n ≤ 13056 → a n = a (n+142668)) ∧
  (∀ n : ℕ, 13057 ≤ n → n ≤ 155724 → a n ≤ 12188)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334052.main := by
  intro h1 h2
  obtain ⟨hperiod,hbound⟩ := h2
  apply A334052Certificate.solution_of_cycle A334052Certificate.actual A334052Certificate.actualPre
  · decide
  · decide
  · decide
  · exact fun n _ => A334052Certificate.actual_sum n
  · intro i hi hi'
    simpa [A334052Certificate.actual,Nat.add_right_comm] using hperiod (i+1) (by omega) (by omega)
  · exact fun n hn hn' => hbound (n+1) (by omega) (by omega)
  · intro j hj hJ
    exact A334052Certificate.actual_valid j hj (h1 (j+1+1) (by omega) (by omega))

end OMA.R_oeis_a334052_R1