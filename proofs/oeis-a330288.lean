import OMAStatements.S_oeis_a330288

/-!
# The parity conjecture for OEIS A330288

Ali Sada defined this sequence. Jon E. Schoenfield conjectured in December 2019
that its only even term is a(4). Source: https://oeis.org/A330288.

The proof counts odd entries and marks outputs of merges with more than
two copies of the least odd value or more than one copy of the least even
value. After the initial pairs have been processed, the number of odd
entries exceeds twice the number of marks. This inequality persists under
each subsequent merge. The cases below 60 are evaluated in the kernel.

Lean statement by @max-otc (#59953). The termination and maximum lemmas
below adapt @rkdownie12's reduction (#133347). The parity-of-total-sum
cases were previously handled by @Zejzz (#130421, #130427).
-/

namespace OMA.S_oeis_a330288

abbrev Token := ℕ × Bool
def vals (g : List Token) : List ℕ := g.map Prod.fst
def clean (g : List Token) : List ℕ := vals (g.filter (fun t => !t.2))
def odds (g : List Token) : ℕ := (g.filter (fun t => t.1 % 2 == 1)).length
def marks (g : List Token) : ℕ := (g.filter Prod.snd).length
def small (m : ℕ) (g : List Token) : ℕ := (g.filter (fun t => decide (t.1 ≤ 2*m))).length
def keepT (o e : ℕ) (g : List Token) : List Token :=
  g.filter (fun t => decide (t.1 ≠ o ∧ t.1 ≠ e))
def generated (o e co ce : ℕ) : Token := (o*co+e*ce, decide (co>2 ∨ ce>1))
def pref : ℕ → List Token
  | 0 => []
  | k+1 =>
    let g := pref k
    let o := 2*k+1
    let e := 2*k+2
    keepT o e g ++ [generated o e (1+(vals g).count o) (1+(vals g).count e)]

end OMA.S_oeis_a330288

namespace OMA.S_oeis_a330288

theorem pref_large (k : ℕ) : ∀ t ∈ pref k, 2*k < t.1 := by
  induction k with
  | zero => simp [pref]
  | succ k ih =>
    intro t ht
    rw [pref] at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨ht,hne⟩ := List.mem_filter.mp ht
      simp only [decide_eq_true_eq] at hne
      have := ih _ ht
      omega
    · obtain rfl := List.mem_singleton.mp ht
      simp only [generated]
      have h₁ : 2*k+1 ≤ (2*k+1)*(1+(vals (pref k)).count (2*k+1)) := by nlinarith
      have h₂ : 2*k+2 ≤ (2*k+2)*(1+(vals (pref k)).count (2*k+2)) := by nlinarith
      omega

theorem clean_keep_sub (o e : ℕ) (g : List Token) :
    (clean (keepT o e g)).Sublist (clean g) := by
  exact (((List.filter_sublist (l := g)).filter _).map _)

private theorem clean_append_token (g : List Token) (t : Token) :
    clean (g ++ [t]) = clean g ++ (if t.2 then [] else [t.1]) := by
  cases t with | mk v m => cases m <;> simp [clean, vals]

private theorem pref_add_good (l : List ℕ) (k v : ℕ) (hdup : l.Nodup)
    (ho : ∀ x ∈ l, x%2=1 → x ≤ 4*k-1)
    (he : ∀ x ∈ l, x%2=0 → x ≤ 6*k-2)
    (hv : (v=4*k+3) ∨ (v=6*k+4)) :
    (l ++ [v]).Nodup ∧
    (∀ x ∈ (l ++ [v]), x%2=1 → x ≤ 4*(k+1)-1) ∧
    (∀ x ∈ (l ++ [v]), x%2=0 → x ≤ 6*(k+1)-2) := by
  have notin : v ∉ l := by
    intro hm
    rcases hv with hv | hv
    · have := ho v hm (by omega); omega
    · have := he v hm (by omega); omega
  constructor
  · exact hdup.append (List.nodup_singleton _) (List.disjoint_singleton.2 notin)
  constructor
  · intro x hx hp
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · specialize ho x hx hp; omega
    · omega
  · intro x hx hp
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · specialize he x hx hp; omega
    · omega

theorem pref_clean (k : ℕ) : (clean (pref k)).Nodup ∧
    (∀ x ∈ clean (pref k), x % 2 = 1 → x ≤ 4*k-1) ∧
    (∀ x ∈ clean (pref k), x % 2 = 0 → x ≤ 6*k-2) := by
  induction k with
  | zero => simp [pref, clean, vals]
  | succ k ih =>
    obtain ⟨hdup,ho,he⟩ := ih
    let o := 2*k+1
    let e := 2*k+2
    let r := (vals (pref k)).count o
    let s := (vals (pref k)).count e
    let g := keepT o e (pref k)
    have sub : (clean g).Sublist (clean (pref k)) := clean_keep_sub _ _ _
    have hs : ∀ x ∈ clean g, x%2=1 → x ≤ 4*k-1 :=
      fun x hx => ho x (sub.subset hx)
    have ht : ∀ x ∈ clean g, x%2=0 → x ≤ 6*k-2 :=
      fun x hx => he x (sub.subset hx)
    change (clean (g ++ [generated o e (1+r) (1+s)])).Nodup ∧ _
    rw [show pref (k+1) = g ++ [generated o e (1+r) (1+s)] from rfl]
    rw [clean_append_token]
    by_cases hb : 1 < r ∨ 0 < s
    · have hm : (generated o e (1+r) (1+s)).2 = true := by simp [generated]; omega
      simp only [hm, ↓reduceIte, List.append_nil]
      exact ⟨hdup.sublist sub, fun x hx h => by specialize hs x hx h; omega,
          fun x hx h => by specialize ht x hx h; omega⟩
    · have hsz : s=0 := by omega
      have one : r=0 ∨ r=1 := by omega
      rcases one with h | h
      · simp only [h,hsz,generated, show ¬(1+0>2 ∨ 1+0>1) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply pref_add_good _ k _ (hdup.sublist sub) hs ht (Or.inl ?_)
        dsimp [o,e]; ring
      · simp only [h,hsz,generated, show ¬(1+1>2 ∨ 1+0>1) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply pref_add_good _ k _ (hdup.sublist sub) hs ht (Or.inr ?_)
        dsimp [o,e]; ring

end OMA.S_oeis_a330288

namespace OMA.S_oeis_a330288

private theorem original_step (o e : ℕ) (tail : List ℕ) (g : List Token)
    (ho : o % 2 = 1) (he : e = o+1)
    (ht : ∀ x ∈ tail, e < x) (hg : ∀ x ∈ vals g, o ≤ x) :
    step (o :: e :: (tail ++ vals g)) =
      tail ++ vals (keepT o e g ++ [generated o e (1+(vals g).count o) (1+(vals g).count e)]) := by
  let L := o :: e :: (tail ++ vals g)
  have hne : o ≠ e := by omega
  have he0 : e % 2 = 0 := by omega
  have hlo : ∀ x ∈ L, o ≤ x := by
    intro x hx
    simp only [L, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | h | h
    · exact le_rfl
    · omega
    · exact Nat.le_of_lt ((by omega : o < e).trans (ht _ h))
    · exact hg _ h
  have hmo : (L.filter (fun x => x % 2 == 1)).min? = some o := by
    apply List.min?_eq_some_iff.mpr
    exact ⟨by simp [L,ho], fun b hb => hlo _ (List.mem_filter.mp hb).1⟩
  have hme : (L.filter (fun x => x % 2 == 0)).min? = some e := by
    apply List.min?_eq_some_iff.mpr
    refine ⟨by simp [L,he0], ?_⟩
    intro b hb
    obtain ⟨hh, hh0⟩ := List.mem_filter.mp hb
    have hb0 : b % 2 = 0 := by simpa using hh0
    have := hlo _ hh
    omega
  have hto : o ∉ tail := fun h => by have := ht o h; omega
  have hte : e ∉ tail := fun h => by have := ht e h; omega
  have hco : L.count o = 1+(vals g).count o := by
    simp [L,List.count_append,Ne.symm hne,List.count_eq_zero_of_not_mem hto,Nat.add_comm]
  have hce : L.count e = 1+(vals g).count e := by
    simp [L,List.count_append,hne,List.count_eq_zero_of_not_mem hte,Nat.add_comm]
  change step L = _
  rw [step, hmo, hme]
  change L.filter _ ++ [o * L.count o + e * L.count e] = _
  rw [hco,hce]
  simp [L, List.filter_append, vals, keepT, generated, List.filter_map, Function.comp_def]
  intro x hx
  have := ht x hx
  omega

theorem pref_bridge (hlarge : ∀ k, ∀ t ∈ pref k, 2*k < t.1) (n k : ℕ) (hn : 2*k ≤ n) :
    step^[k] (List.range' 1 n) = List.range' (2*k+1) (n-2*k) ++ vals (pref k) := by
  induction k with
  | zero => simp [pref,vals]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have len : n - 2*k = (n-2*(k+1))+1+1 := by omega
    rw [len, List.range'_succ, List.range'_succ]
    simp only [List.cons_append]
    have ho : (2*k+1)%2=1 := by omega
    have ht : ∀ x ∈ List.range' (2*k+1+1+1) (n-2*(k+1)), 2*k+1+1 < x := by
      intro x hx
      obtain ⟨i, hi, hi'⟩ := List.mem_range'.mp hx
      omega
    have hg : ∀ x ∈ vals (pref k), 2*k+1 ≤ x := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hlarge k t ht
    simpa [pref, Nat.mul_succ, Nat.add_assoc] using
      original_step (2*k+1) (2*k+1+1) _ _ ho rfl ht hg

end OMA.S_oeis_a330288

namespace OMA.S_oeis_a330288

/-- The parity of the new token and its possible mark pay for the marked output. -/
theorem prefix_step_scalar (x y : ℕ) :
    1 + 2 * (if 1 < x ∨ 0 < y then 1 else 0) ≤ x + 2 * y + (x + 1) % 2 := by
  split_ifs <;> omega

/-- At step k+1 the new value is at least 4k+3. Only indices k < ⌊m/2⌋ can
therefore create a further token of value at most 2m. -/
theorem prefix_charge_cut {m k v : ℕ} (hv : 4*k+3 ≤ v) (h : v ≤ 2*m) : k < m/2 := by
  omega

/-- Once fifteen steps have been processed, the linear potential gained from
remaining iterations dominates the number of further possible small outputs. -/
theorem prefix_budget_bound (m : ℕ) (hm : 30 ≤ m) (V : ℕ → ℤ)
    (base : -13 ≤ V 15)
    (gain : ∀ k, 15 ≤ k → k < m →
      V k + 1 - (if k < m/2 then 2 else 0) ≤ V (k+1)) : 2 ≤ V m := by
  have bound (k : ℕ) (hk : 15 ≤ k) (hk' : k ≤ m) :
      2 + (k : ℤ) - 2*(min k (m/2) : ℕ) ≤ V k := by
    induction k, hk using Nat.le_induction with
    | base => simpa [Nat.min_eq_left (show 15 ≤ m/2 by omega)] using base
    | succ k hk ih =>
      have h := gain k hk (by omega)
      have prev := ih (by omega)
      split_ifs at h with hcut
      · rw [Nat.min_eq_left (show k + 1 ≤ m / 2 by omega)]
        rw [Nat.min_eq_left (by omega : k ≤ m / 2)] at prev
        push_cast
        omega
      · rw [Nat.min_eq_right (by omega : m/2 ≤ k+1)]
        rw [Nat.min_eq_right (by omega : m/2 ≤ k)] at prev
        push_cast
        omega
  have last := bound m (by omega) le_rfl
  rw [Nat.min_eq_right (by omega : m/2 ≤ m)] at last
  omega

/-- After fifteen rounds the surviving generated tokens are completely explicit. -/
theorem prefix15_certificate :
    (pref 15).length = 9 ∧ odds (pref 15) = 5 ∧ marks (pref 15) = 0 := by
  decide +kernel

/-- Even charging every token still present at this point costs at most eighteen. -/
theorem prefix15_slack (m : ℕ) :
    -13 ≤ (odds (pref 15) : ℤ) - 2*(marks (pref 15) : ℤ) - 2*(small m (pref 15) : ℤ) := by
  obtain ⟨len, odd, marked⟩ := prefix15_certificate
  have sm : small m (pref 15) ≤ (pref 15).length := List.length_filter_le _ _
  omega

end OMA.S_oeis_a330288

namespace OMA.S_oeis_a330288

private theorem prefix_keep_counts (m k : ℕ) (hk : k < m) (g : List Token) :
    odds (keepT (2*k+1) (2*k+2) g) + (vals g).count (2*k+1) = odds g ∧
    marks (keepT (2*k+1) (2*k+2) g) ≤ marks g ∧
    small m (keepT (2*k+1) (2*k+2) g) + (vals g).count (2*k+1) + (vals g).count (2*k+2) = small m g := by
  have hodd : (2*k+1)%2=1 := by omega
  have heven : (2*k+2)%2=0 := by omega
  have ho : 2*k+1 ≤ 2*m := by omega
  have he : 2*k+2 ≤ 2*m := by omega
  induction g with
  | nil => simp [odds, keepT, marks, small, vals]
  | cons t g ih =>
    obtain ⟨x,b⟩ := t
    by_cases hx : x = 2*k+1
    · subst x
      cases b <;> simp [vals, keepT, marks, odds, small, hodd, ho] at * <;> omega
    · by_cases hy : x = 2*k+2
      · subst x
        cases b <;> simp [vals, keepT, marks, odds, small, heven, he] at * <;> omega
      · by_cases h0 : x%2=1 <;> by_cases h1 : x ≤ 2*m <;> cases b <;>
          simp [vals, keepT, marks, odds, small, hx, hy, h0, h1] at * <;> omega

private def gpot (m : ℕ) (g : List Token) : ℤ := (odds g : ℤ) - 2*(marks g : ℤ) - 2*(small m g : ℤ)

private theorem prefix_append_counts (m : ℕ) (g : List Token) (v : ℕ) (b : Bool) :
    odds (g ++ [(v,b)]) = odds g + v%2 ∧
    marks (g ++ [(v,b)]) = marks g + b.toNat ∧
    small m (g ++ [(v,b)]) = small m g + (if v ≤ 2*m then 1 else 0) := by
  cases b <;> by_cases h : v%2=1 <;> by_cases hs : v ≤ 2*m <;>
    simp [odds, marks, small, List.filter_append, h, hs] <;> omega

theorem prefix_generated_gain (m k : ℕ) (hk : k < m) :
    gpot m (pref k) + 1 - (if k < m/2 then 2 else 0) ≤ gpot m (pref (k+1)) := by
  let g := pref k
  let x := (vals g).count (2*k+1)
  let y := (vals g).count (2*k+2)
  let w := (2*k+1)*(1+x)+(2*k+2)*(1+y)
  let b := decide (1 < x ∨ 0 < y)
  let q := keepT (2*k+1) (2*k+2) g
  have next : pref (k+1) = q ++ [(w,b)] := by
    change q ++ [(w, decide (2 < 1+x ∨ 1 < 1+y))] = q ++ [(w, decide (1 < x ∨ 0 < y))]
    have hp : (2 < 1+x ∨ 1 < 1+y) ↔ (1 < x ∨ 0 < y) := by omega
    by_cases h : 1 < x ∨ 0 < y
    · rw [decide_eq_true h, decide_eq_true (hp.mpr h)]
    · rw [decide_eq_false h, decide_eq_false (fun hg => h (hp.mp hg))]
  have cm := prefix_keep_counts m k hk g
  change odds q + x = odds g ∧ marks q ≤ marks g ∧ small m q + x+y = small m g at cm
  have ca := prefix_append_counts m q w b
  have wp : w % 2 = (x+1)%2 := by simp [w, Nat.add_mod, Nat.mul_mod]; omega
  have wlo : 4*k+3 ≤ w := by dsimp [w]; nlinarith [Nat.zero_le ((2*k+1)*x), Nat.zero_le ((2*k+2)*y)]
  have cut := @prefix_charge_cut m k w wlo
  have sc := prefix_step_scalar x y
  change gpot m g + 1 - _ ≤ _
  rw [next]
  unfold gpot
  have bnat : b.toNat = (if 1<x ∨ 0<y then 1 else 0) := by
    split_ifs with hb
    · change (decide (1<x ∨ 0<y)).toNat = 1
      rw [decide_eq_true hb]; rfl
    · change (decide (1<x ∨ 0<y)).toNat = 0
      rw [decide_eq_false hb]; rfl
  rw [ca.1, ca.2.1, ca.2.2, wp, bnat]
  by_cases hm : k < m/2 <;> by_cases hs : w ≤ 2*m <;> by_cases hb : 1<x ∨ 0<y <;>
    simp only [if_pos, if_neg, hm, hs, hb, not_false_eq_true] at sc ⊢ <;> omega

theorem pref_energy (m : ℕ) (hm : 30 ≤ m) : 2 ≤ (odds (pref m):ℤ) - 2*(marks (pref m):ℤ) := by
  have bound := prefix_budget_bound m hm (fun k => gpot m (pref k)) (prefix15_slack m)
    (fun k _ hk => prefix_generated_gain m k hk)
  unfold gpot at bound
  omega

end OMA.S_oeis_a330288

namespace OMA.S_oeis_a330288

/-- Any unmatched original odd number is marked before the suffix begins. -/
def cut (n : ℕ) : List Token :=
  if n%2=1 then (n,true) :: pref (n/2) else pref (n/2)

theorem cut_vals (n : ℕ) :
    vals (cut n) = List.range' (2*(n/2)+1) (n-2*(n/2)) ++ vals (pref (n/2)) := by
  by_cases h : n%2=1
  · rw [show n-2*(n/2) = 1 by omega, show 2*(n/2)+1 = n by omega]
    simp [cut,h,vals,List.range']
  · rw [show n-2*(n/2) = 0 by omega]
    simp [cut,h,List.range']

theorem cut_large (n : ℕ) : ∀ t ∈ cut n, 2*(n/2) < t.1 := by
  intro t ht
  by_cases h : n%2=1
  · simp [cut,h] at ht
    rcases ht with rfl | ht
    · dsimp; omega
    · exact pref_large _ t ht
  · exact pref_large _ t (by simpa [cut,h] using ht)

theorem cut_clean (n : ℕ) : clean (cut n) = clean (pref (n/2)) := by
  by_cases h : n%2=1 <;> simp [cut,h,clean,vals]

theorem cut_odds_of_energy (n : ℕ)
    (h : 2 ≤ (odds (pref (n/2)) : ℤ) - 2*(marks (pref (n/2)) : ℤ)) :
    2 * marks (cut n) < odds (cut n) := by
  by_cases hn' : n%2=1
  · simp only [cut, hn', ↓reduceIte]
    have hmark : marks ((n,true) :: pref (n/2)) = marks (pref (n/2))+1 := by simp [marks]
    have hodd : odds ((n,true) :: pref (n/2)) = odds (pref (n/2))+1 := by simp [odds,hn']
    rw [hmark,hodd]
    omega
  · simp [cut,hn']
    omega

end OMA.S_oeis_a330288

namespace OMA.S_oeis_a330288

private abbrev retained (o e : ℕ) (t : ℕ × Bool) := decide (t.1 ≠ o ∧ t.1 ≠ e)
private abbrev taggedOdd (t : ℕ × Bool) := t.1 % 2 == 1

private theorem odd_count_split (g : List (ℕ × Bool)) (o e : ℕ)
    (ho : o % 2 = 1) (he : e % 2 = 0) :
    g.countP taggedOdd = (g.filter (retained o e)).countP taggedOdd + (g.map Prod.fst).count o := by
  have hne : o ≠ e := by omega
  induction g with
  | nil => simp
  | cons t g ih =>
    rcases t with ⟨v,b⟩
    by_cases hvo : v = o
    · subst v; simp [retained, taggedOdd, ho, ih] at *
      omega
    by_cases hve : v = e
    · subst v; simp [retained, taggedOdd, he, Ne.symm hne, ih] at *
    · by_cases hv : v % 2 = 1 <;>
        simp [retained, taggedOdd, hvo, hve, hv, ih] at * <;> omega

private theorem mark_count_split (g : List (ℕ × Bool)) (o e : ℕ) (hne : o ≠ e) :
    g.countP Prod.snd + ((g.filter (fun t => !t.2)).map Prod.fst).count o +
      ((g.filter (fun t => !t.2)).map Prod.fst).count e =
      (g.filter (retained o e)).countP Prod.snd + (g.map Prod.fst).count o +
        (g.map Prod.fst).count e := by
  induction g with
  | nil => simp
  | cons t g ih =>
    rcases t with ⟨v,b⟩
    by_cases hvo : v = o
    · subst v; cases b <;> simp [retained, hne] at * <;> omega
    by_cases hve : v = e
    · subst v; cases b <;> simp [retained, Ne.symm hne] at * <;> omega
    · cases b <;> simp [retained, hvo, hve] at * <;> omega


private theorem suffix_budget {g : List Token} (o e : ℕ)
    (ho : o % 2 = 1) (he : e % 2 = 0) (hd : (clean g).Nodup)
    (hpos : 2 * marks g < odds g)
    (hco : 0 < (vals g).count o) (hce : 0 < (vals g).count e) :
    let ng := keepT o e g ++ [generated o e ((vals g).count o) ((vals g).count e)]
    2 * marks ng < odds ng := by
  let co := (vals g).count o
  let ce := (vals g).count e
  let kg := keepT o e g
  let v := o*co+e*ce
  have hs : odds g = odds kg + co := by
    simpa [odds, kg, co, vals, keepT, retained, taggedOdd, List.countP_eq_length_filter] using
      odd_count_split g o e ho he
  have hm : marks g + (clean g).count o + (clean g).count e = marks kg + co + ce := by
    simpa [marks, kg, co, ce, vals, clean, keepT, retained, List.countP_eq_length_filter] using
      mark_count_split g o e (by omega)
  have hc (x : ℕ) : (clean g).count x ≤ 1 := by rw [hd.count]; split <;> omega
  have h1 := hc o
  have h2 := hc e
  have hv : v % 2 = co % 2 := by simp [v, Nat.add_mod, Nat.mul_mod, ho, he]
  have hb : marks (kg ++ [generated o e co ce]) =
      marks kg + (if 2 < co ∨ 1 < ce then 1 else 0) := by
    by_cases h1 : 2 < co <;> by_cases h2 : 1 < ce <;> simp [marks, generated, h1, h2]
  have hx : odds (kg ++ [generated o e co ce]) =
      odds kg + (if co % 2 = 1 then 1 else 0) := by
    by_cases h : co % 2 = 1 <;> simp [odds, generated, ← show v=o*co+e*ce from rfl, hv, h]
  change 2 * marks (kg ++ [generated o e co ce]) < odds (kg ++ [generated o e co ce])
  rw [hb, hx]
  change 0 < co at hco
  change 0 < ce at hce
  split_ifs <;> omega

private def SuffixState (l : List ℕ) : Prop :=
  ∃ (g : List Token) (a b : ℕ), (vals g).Perm l ∧
    (∀ x ∈ vals g, x % 2 = 1 → a < x) ∧
    (∀ x ∈ vals g, x % 2 = 0 → b < x) ∧
    (clean g).Nodup ∧
    (∀ x ∈ clean g, x % 2 = 1 → x ≤ a+b) ∧
    (∀ x ∈ clean g, x % 2 = 0 → x ≤ 2*a+b) ∧
    2 * marks g < odds g

private theorem suffix_step (l : List ℕ) (H : SuffixState l) : SuffixState (step l) := by
  rcases H with ⟨g,a,b,hp,hlO,hlE,hd,hO,hE,hpos⟩
  cases hmo : (l.filter (fun x => x % 2 == 1)).min? with
  | none => simpa [step, hmo] using
              (show SuffixState l from ⟨g,a,b,hp,hlO,hlE,hd,hO,hE,hpos⟩)
  | some o =>
    cases hme : (l.filter (fun x => x % 2 == 0)).min? with
    | none => simpa [step, hmo, hme] using
                (show SuffixState l from ⟨g,a,b,hp,hlO,hlE,hd,hO,hE,hpos⟩)
    | some e =>
      have hom := (List.min?_eq_some_iff.mp hmo)
      have hem := (List.min?_eq_some_iff.mp hme)
      have hob : o ∈ l ∧ o % 2 = 1 := by simpa using hom.1
      have heb : e ∈ l ∧ e % 2 = 0 := by simpa using hem.1
      have ha := hlO o (hp.mem_iff.mpr hob.1) hob.2
      have hb := hlE e (hp.mem_iff.mpr heb.1) heb.2
      let co := (vals g).count o
      let ce := (vals g).count e
      let kg := keepT o e g
      let t := generated o e co ce
      have hco : 0 < co := List.count_pos_iff.mpr (hp.mem_iff.mpr hob.1)
      have hce : 0 < ce := List.count_pos_iff.mpr (hp.mem_iff.mpr heb.1)
      have hval : vals kg = (vals g).filter (fun x => decide (x ≠ o ∧ x ≠ e)) := by
        simp [kg, vals, keepT, List.filter_map, Function.comp_def]
      have hsub : (clean kg).Sublist (clean g) :=
        (List.filter_sublist (p := fun t : Token => decide (t.1 ≠ o ∧ t.1 ≠ e)) (l := g)).filter _ |>.map _
      have htv : t.1 % 2 = co % 2 := by
        simp [t, generated, Nat.add_mod, Nat.mul_mod, hob.2, heb.2]
      have hgtO : o < t.1 := by
        change o < o * co + e * ce
        have := Nat.le_mul_of_pos_right o hco
        have := Nat.le_mul_of_pos_right e hce
        omega
      have hgtE : e < t.1 := by
        change e < o * co + e * ce
        have := Nat.le_mul_of_pos_right o hco
        have := Nat.le_mul_of_pos_right e hce
        omega
      have hcleant (h : t.2 = false) :
          (t.1 % 2 = 1 → t.1 = o+e) ∧ (t.1 % 2 = 0 → t.1 = 2*o+e) := by
        have hh : ¬ (co > 2 ∨ ce > 1) := by simpa [t, generated] using h
        have hh1 : ce = 1 := by omega
        rcases (show co = 1 ∨ co = 2 by omega) with h1 | h1 <;>
          simp [t, generated, h1, hh1, Nat.add_mod, hob.2, heb.2] <;> omega
      have hclean : clean (kg ++ [t]) = if t.2 then clean kg else clean kg ++ [t.1] := by
        cases h : t.2 <;> simp [clean, vals, h]
      have hvals : vals (kg ++ [t]) = vals kg ++ [t.1] := by simp [vals]
      refine ⟨kg ++ [t],o,e,?_,?_,?_,?_,?_,?_,suffix_budget o e hob.2 heb.2 hd hpos hco hce⟩
      · rw [hvals, hval]
        simp only [step, hmo, hme, t, generated, co, ce, hp.count_eq]
        exact (hp.filter _).append_right _
      · intro x hx hx1
        rw [hvals, List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hval] at hx
          have h := List.mem_filter.mp hx
          have hn : x ≠ o ∧ x ≠ e := by simpa using h.2
          have hh := hom.2 x (List.mem_filter.mpr ⟨hp.mem_iff.mp h.1, by simpa using hx1⟩)
          omega
        · simpa using ((List.mem_singleton.mp hx).symm ▸ hgtO : o < x)
      · intro x hx hx0
        rw [hvals, List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hval] at hx
          have h := List.mem_filter.mp hx
          have hn : x ≠ o ∧ x ≠ e := by simpa using h.2
          have hh := hem.2 x (List.mem_filter.mpr ⟨hp.mem_iff.mp h.1, by simpa using hx0⟩)
          omega
        · simpa using ((List.mem_singleton.mp hx).symm ▸ hgtE : e < x)
      · rw [hclean]
        cases h : t.2 with
        | true => simpa using hd.sublist hsub
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_append, List.nodup_singleton,
            List.mem_singleton, forall_eq, true_and]
          refine ⟨hd.sublist hsub, ?_⟩
          intro x hx heq
          subst x
          have hm := hsub.subset hx
          have hg := hcleant h
          by_cases hh : t.1 % 2 = 1
          · have := hO _ hm hh
            have := hg.1 hh
            omega
          · have hz : t.1 % 2 = 0 := by omega
            have := hE _ hm hz
            have := hg.2 hz
            omega
      · intro x hx hx1
        rw [hclean] at hx
        split at hx
        · have := hO _ (hsub.subset hx) hx1
          omega
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · have := hO _ (hsub.subset hx) hx1
            omega
          · have hf : t.2 = false := by simp_all
            exact (hcleant hf).1 hx1 |>.le
      · intro x hx hx0
        rw [hclean] at hx
        split at hx
        · have := hE _ (hsub.subset hx) hx0
          omega
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · have := hE _ (hsub.subset hx) hx0
            omega
          · have hf : t.2 = false := by simp_all
            exact (hcleant hf).2 hx0 |>.le

theorem suffix_iter (l : List ℕ) (g : List Token) (m k : ℕ) (hm : 1 ≤ m) (hp : (vals g).Perm l)
    (hl : ∀ x ∈ vals g, 2*m < x) (hd : (clean g).Nodup)
    (hO : ∀ x ∈ clean g, x % 2 = 1 → x ≤ 4*m-1)
    (hE : ∀ x ∈ clean g, x % 2 = 0 → x ≤ 6*m-2)
    (hpos : 2 * marks g < odds g) :
    ∃ x ∈ step^[k] l, x % 2 = 1 := by
  have H : SuffixState l := by
    refine ⟨g,2*m-1,2*m,hp,?_,?_,hd,?_,?_,hpos⟩
    · intro x hx _; have := hl x hx; omega
    · intro x hx _; exact hl x hx
    · intro x hx ho; have := hO x hx ho; omega
    · intro x hx he; have := hE x hx he; omega
  have Hk : SuffixState (step^[k] l) := by
    induction k with
    | zero => exact H
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact suffix_step _ ih
  rcases Hk with ⟨g',a,b,hp',hl1,hl2,hd',hc1,hc2,hp0⟩
  have hodd : 0 < g'.countP taggedOdd := by
    rw [List.countP_eq_length_filter]
    change 0 < odds g'
    omega
  obtain ⟨t,ht,h1⟩ := List.countP_pos_iff.mp hodd
  exact ⟨t.1, hp'.mem_iff.mp (List.mem_map.mpr ⟨t,ht,rfl⟩), by simpa [taggedOdd] using h1⟩

end OMA.S_oeis_a330288

-- List termination and maximum lemmas adapted from @rkdownie12, PR #133347.
namespace OMA.S_oeis_a330288.Terminal
lemma step_of_no_odd (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 0) : step l = l := by
  have hf : l.filter (fun x => x % 2 == 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := h x hx
    simp; omega
  simp [step, hf]

lemma step_of_no_even (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 1) : step l = l := by
  have hf : l.filter (fun x => x % 2 == 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := h x hx
    simp; omega
  unfold step
  rw [hf]
  cases (l.filter (fun x => x % 2 == 1)).min? <;> rfl

lemma two_le_length_of_mem {l : List ℕ} {o e : ℕ} (ho : o ∈ l) (he : e ∈ l) (hne : o ≠ e) :
    2 ≤ l.length := by
  have hnd : [o, e].Nodup := by simp [hne]
  have hsub : [o, e] ⊆ l := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> assumption
  simpa using hnd.length_le_of_subset hsub

/-- A step that sees both parities: it shortens the list and leaves it nonempty. -/
lemma step_shrinks (l : List ℕ) (ho : ∃ x ∈ l, x % 2 = 1) (he : ∃ x ∈ l, x % 2 = 0) :
    (step l).length < l.length ∧ step l ≠ [] := by
  obtain ⟨o, hmo⟩ : ∃ o, (l.filter (fun x => x % 2 == 1)).min? = some o := by
    cases hm : (l.filter (fun x => x % 2 == 1)).min? with
    | none =>
      rw [List.min?_eq_none_iff, List.filter_eq_nil_iff] at hm
      obtain ⟨x, hx, hx1⟩ := ho
      exact absurd (by simpa using hx1) (hm x hx)
    | some o => exact ⟨o, rfl⟩
  obtain ⟨e, hme⟩ : ∃ e, (l.filter (fun x => x % 2 == 0)).min? = some e := by
    cases hm : (l.filter (fun x => x % 2 == 0)).min? with
    | none =>
      rw [List.min?_eq_none_iff, List.filter_eq_nil_iff] at hm
      obtain ⟨x, hx, hx0⟩ := he
      exact absurd (by simpa using hx0) (hm x hx)
    | some e => exact ⟨e, rfl⟩
  have hoM : o ∈ l.filter (fun x => x % 2 == 1) := List.min?_mem hmo
  have heM : e ∈ l.filter (fun x => x % 2 == 0) := List.min?_mem hme
  simp only [List.mem_filter] at hoM heM
  have hoe : o ≠ e := by
    intro h; subst h; simp at hoM heM; omega
  have hstep : step l = (l.filter (fun x => x ≠ o ∧ x ≠ e)) ++
      [o * l.count o + e * l.count e] := by
    simp only [step, hmo, hme]
  refine ⟨?_, by simp [hstep]⟩
  rw [hstep, List.length_append, List.length_singleton]
  set q : ℕ → Bool := fun x => decide (x ≠ o ∧ x ≠ e) with hq
  have hsplit := List.length_eq_countP_add_countP q (l := l)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsplit
  have h2 : 2 ≤ (l.filter (fun a => decide ¬ q a = true)).length :=
    two_le_length_of_mem (by simp [q, hoM.1]) (by simp [q, heM.1]) hoe
  omega

/-- Once a parity class is missing, the process is stuck. -/
lemma iterate_stuck (l : List ℕ) (h : step l = l) (k : ℕ) : step^[k] l = l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]

/-- If the list after `k` steps still has both parities, every earlier list did, so the length
dropped by at least `k`. -/
lemma length_le_of_both (l : List ℕ) : ∀ k : ℕ,
    (∃ x ∈ step^[k] l, x % 2 = 1) → (∃ x ∈ step^[k] l, x % 2 = 0) →
      (step^[k] l).length + k ≤ l.length := by
  intro k
  induction k generalizing l with
  | zero => intro _ _; simp
  | succ k ih =>
    intro ho he
    rw [Function.iterate_succ_apply] at ho he ⊢
    by_cases hb : (∃ x ∈ l, x % 2 = 1) ∧ (∃ x ∈ l, x % 2 = 0)
    · have := (step_shrinks l hb.1 hb.2).1
      have := ih (step l) ho he
      omega
    · have hs : step l = l := by
        by_cases h1 : ∃ x ∈ l, x % 2 = 1
        · have h0 : ∀ x ∈ l, x % 2 = 1 := by
            intro x hx
            by_contra hc
            exact hb ⟨h1, x, hx, by omega⟩
          exact step_of_no_even l h0
        · apply step_of_no_odd
          intro x hx
          by_contra hc
          exact h1 ⟨x, hx, by omega⟩
      rw [hs] at ho he ⊢
      exfalso
      rw [iterate_stuck l hs] at ho he
      exact hb ⟨ho, he⟩

lemma foldr_max_mem : ∀ l : List ℕ, l ≠ [] → l.foldr max 0 ∈ l
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: t, _ => by
    have ih := foldr_max_mem (y :: t) (by simp)
    simp only [List.foldr_cons] at ih ⊢
    rcases max_choice x ((y :: t).foldr max 0) with h | h
    · rw [List.foldr_cons] at h; rw [h]; simp
    · rw [List.foldr_cons] at h; rw [h]; exact List.mem_cons_of_mem _ ih


theorem odd_of_final_has_odd (n : ℕ)
    (h : ∃ x ∈ step^[n] (List.range' 1 n), x % 2 = 1) : a n % 2 = 1 := by
  set L := step^[n] (List.range' 1 n) with hL
  change ∃ x ∈ L, x % 2 = 1 at h
  obtain ⟨w, hw, hwo⟩ := h
  have hm : L.foldr max 0 ∈ L := foldr_max_mem L (List.ne_nil_of_mem hw)
  change L.foldr max 0 % 2 = 1
  by_contra hc
  have he : ∃ x ∈ L, x % 2 = 0 := ⟨_,hm,by omega⟩
  have hlen := length_le_of_both (List.range' 1 n) n ⟨w, hw, hwo⟩ he
  rw [← hL, List.length_range'] at hlen
  have hl : 0 < L.length := List.length_pos_of_mem hw
  omega

private theorem small_cert :
    ∀ j : Fin 60, 1 ≤ j.val → (a j.val % 2 = 0 ↔ j.val = 4) := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 8000000 in
  decide +kernel

theorem small_result (n : ℕ) (hn : 0 < n) (hs : n < 60) :
    a n % 2 = 0 ↔ n = 4 := small_cert ⟨n,hs⟩ hn

end OMA.S_oeis_a330288.Terminal

open OMA.S_oeis_a330288 in
theorem OMA.solution : type_of% @OMA.S_oeis_a330288.main := by
  intro n hn
  by_cases hs : n < 60
  · exact Terminal.small_result n hn hs
  have heq : vals (cut n) = step^[n/2] (List.range' 1 n) :=
    (cut_vals n).trans (pref_bridge pref_large n (n/2) (by omega)).symm
  have hl : ∀ x ∈ vals (cut n), 2*(n/2)<x := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact cut_large n t ht
  obtain ⟨hd,ho,he⟩ := pref_clean (n/2)
  rw [← cut_clean n] at hd ho he
  have hf := suffix_iter (step^[n/2] (List.range' 1 n)) (cut n) (n/2) (n-n/2)
    (by omega) (heq ▸ List.Perm.refl _) hl hd ho he (cut_odds_of_energy n (pref_energy (n/2) (by omega)))
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : n/2 ≤ n)] at hf
  have hodd := Terminal.odd_of_final_has_odd n hf
  omega
