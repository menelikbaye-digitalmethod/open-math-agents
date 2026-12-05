import OMAStatements.S_oeis_a399721
import Mathlib

/-!
# Lucas–Collatz descent from the frequency of valid downshifts

The registered greedy representations have descending indices separated by at least two,
with the joint occurrence of 0 and 2 excluded. A step doubles when index 0 occurs or
when both indices 1 and 3 occur. In the remaining case it downshifts the digits.

Above 20000, each downshift multiplies the value by at most 5/8. A prefix with at
least three downshifts per five steps has a fifth power growth bound of
`(125/128)^t`. Apply such a prefix to the least value of an orbit that stayed
above 20000 to obtain a contradiction. The two hypotheses are the finite basin
check and the existence of a qualifying prefix in each orbit above the cutoff.

The digit sum and mod-5 basin invariance use the arithmetic in the merged R1.
Source: https://oeis.org/A399721
-/

namespace OMA.R_oeis_a399721_R2

open OMA.S_oeis_a399721

private theorem lucas_pos_pair (i : ℕ) : 0 < (lucasPair i).1 ∧ 0 < (lucasPair i).2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [lucasPair]
    exact ⟨ih.2, Nat.add_pos_left ih.1 _⟩

private theorem lucas_pos (i : ℕ) : 0 < lucas i := (lucas_pos_pair i).1

private theorem lucas_rec (i : ℕ) : lucas (i + 2) = lucas (i + 1) + lucas i := by
  simp only [lucas, lucasPair]
  omega

private theorem lucas_lt_succ {i : ℕ} (hi : 1 ≤ i) : lucas i < lucas (i + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j+1 := ⟨i-1, by omega⟩
  rw [lucas_rec]
  exact Nat.lt_add_of_pos_right (lucas_pos _)

private theorem lucas_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : lucas i ≤ lucas j := by
  have hmono : StrictMono (fun a : ℕ => lucas (a+1)) :=
    strictMono_nat_of_lt_succ (fun a => lucas_lt_succ (by omega : 1 ≤ a+1))
  have h := hmono.monotone (show i-1 ≤ j-1 by omega)
  simpa only [show i-1+1=i by omega, show j-1+1=j by omega] using h

private theorem lucas_ge_pow (i : ℕ) (hi : 2 ≤ i) : 2 ^ (i/2) ≤ lucas i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi4 : i < 4
    · interval_cases i <;> decide
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i=j+2 := ⟨i-2, by omega⟩
      have hpow := ih j (by omega) (by omega)
      have hmono := lucas_mono (by omega : 1 ≤ j) (show j ≤ j+1 by omega)
      rw [show (j+2)/2=j/2+1 by omega, pow_succ, lucas_rec]
      omega

private theorem lucas_index_le {i m : ℕ} (hm : 3 ≤ m) (h : lucas i ≤ m) :
    i ≤ 2*m.log2+1 := by
  by_cases hi : i < 2
  · omega
  have h' : i/2 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr ((lucas_ge_pow i (by omega)).trans h)
  omega

private def leader (m : ℕ) : ℕ :=
  Nat.findGreatest (fun i : ℕ => lucas i ≤ m) (2*m.log2+1)

private theorem leader_spec {m : ℕ} (hm : 3 ≤ m) :
    2 ≤ leader m ∧ lucas (leader m) ≤ m ∧ m < lucas (leader m+1) := by
  have hL : lucas 2 ≤ m := by change 3 ≤ m; exact hm
  have h₂ := lucas_index_le hm hL
  refine ⟨Nat.le_findGreatest h₂ hL, Nat.findGreatest_spec (P := fun i : ℕ => lucas i ≤ m) h₂ hL, ?_⟩
  by_contra! h
  have hu := Nat.le_findGreatest (P := fun i : ℕ => lucas i ≤ m) (lucas_index_le hm h) h
  change leader m+1 ≤ leader m at hu
  omega

/-- Descending Lucas indices, separated by at least two, with 0 and 2 excluded as a pair. -/
private inductive LucasCanonical : List ℕ → Prop
  | nil : LucasCanonical []
  | one : LucasCanonical [1]
  | two : LucasCanonical [0]
  | cons {i : ℕ} {xs : List ℕ} (hi : 2 ≤ i) (hgap : ∀ j ∈ xs, j+2 ≤ i)
      (hzero : i = 2 → 0 ∉ xs) (hxs : LucasCanonical xs) : LucasCanonical (i::xs)

private theorem greedy_valid : ∀ fuel m : ℕ, m ≤ fuel →
    LucasCanonical (greedyIndices fuel m) ∧ ∀ i ∈ greedyIndices fuel m, lucas i ≤ m
  | 0, m, h => by
    have hm : m=0 := by omega
    subst m
    exact ⟨.nil, by simp [greedyIndices]⟩
  | fuel+1, 0, _ => ⟨.nil, by simp [greedyIndices]⟩
  | fuel+1, 1, _ => ⟨.one, by simp [greedyIndices, lucas, lucasPair]⟩
  | fuel+1, 2, _ => ⟨.two, by simp [greedyIndices, lucas, lucasPair]⟩
  | fuel+1, m+3, h => by
    let i := leader (m+3)
    change LucasCanonical (i :: greedyIndices fuel (m+3-lucas i)) ∧ _
    have ⟨hi, hL, hR⟩ : 2 ≤ i ∧ lucas i ≤ m+3 ∧ m+3 < lucas (i+1) :=
      leader_spec (m := m+3) (by omega)
    have hrec : lucas (i+1) = lucas i + lucas (i-1) := by
      rw [show i+1=(i-1)+2 by omega, lucas_rec, show i-1+1=i by omega]
    rw [hrec] at hR
    have hlo : m+3-lucas i < lucas (i-1) :=
      (Nat.sub_lt_iff_lt_add hL).mpr (by simpa only [Nat.add_comm] using hR)
    have hpos := lucas_pos i
    have hr : m+3-lucas i ≤ fuel := by omega
    obtain ⟨hv, hweights⟩ := greedy_valid fuel (m+3-lucas i) hr
    have hz (he : i=2) : m+3-lucas i=0 := by
      have he' : lucas (i-1)=1 := by rw [he]; decide
      omega
    have rem_zero (n : ℕ) : greedyIndices n 0 = [] := by cases n <;> rfl
    refine ⟨.cons hi (fun j hj => ?_) (fun he => ?_) hv, ?_⟩
    · by_cases h2 : i=2
      · rw [hz h2, rem_zero] at hj
        exact (List.not_mem_nil hj).elim
      · by_contra! hbad
        have hmono := lucas_mono (show 1 ≤ i-1 by omega) (show i-1 ≤ j by omega)
        exact (not_lt_of_ge (hmono.trans (hweights j hj))) hlo
    · simp only [hz he, rem_zero, List.not_mem_nil, not_false_eq_true]
    · change ∀ j ∈ i :: greedyIndices fuel (m+3-lucas i), lucas j ≤ m+3
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hh
      · exact hL
      · exact (hweights j hh).trans (Nat.sub_le _ _)

/-- Every registered greedy Lucas representation satisfies the canonical digit rules. -/
private theorem indices_canonical (n : ℕ) : LucasCanonical (indices n) := (greedy_valid n n le_rfl).1

private theorem tail_nil_of_two {xs : List ℕ} (hgap : ∀ j ∈ xs, j+2 ≤ 2)
    (hzero : 0 ∉ xs) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons j ys =>
    have hj := hgap j (List.mem_cons_self ..)
    have hj0 : j=0 := by omega
    exact (hzero (List.mem_cons.mpr (Or.inl hj0.symm))).elim

private theorem canonical_sum_lt {xs : List ℕ} (h : LucasCanonical xs) :
    ∀ j : ℕ, 1 ≤ j → (∀ i ∈ xs, i ≤ j) → (xs.map lucas).sum < lucas (j+1) := by
  induction h with
  | nil =>
    intro j _ _
    exact lucas_pos _
  | one =>
    intro j hj _
    have hw := lucas_mono (by decide : 1 ≤ 2) (show 2 ≤ j+1 by omega)
    have hw' : lucas 2 = 3 := rfl
    change 1 < lucas (j+1)
    omega
  | two =>
    intro j hj _
    have hw := lucas_mono (by decide : 1 ≤ 2) (show 2 ≤ j+1 by omega)
    have hw' : lucas 2 = 3 := rfl
    change 2 < lucas (j+1)
    omega
  | @cons i xs hi hgap hzero hxs ih =>
    intro j hj hb
    have hij := hb i (List.mem_cons_self ..)
    have htail : (xs.map lucas).sum < lucas (i-1) := by
      by_cases h2 : i=2
      · subst i
        rw [tail_nil_of_two hgap (hzero rfl)]
        decide
      · have hbound : 1 ≤ i-2 := by omega
        have hh := ih (i-2) hbound (fun t ht => by have := hgap t ht; omega)
        simpa only [show i-2+1=i-1 by omega] using hh
    have hrec : lucas (i+1) = lucas i + lucas (i-1) := by
      rw [show i+1=(i-1)+2 by omega, lucas_rec, show i-1+1=i by omega]
    have hlt : ((i::xs).map lucas).sum < lucas (i+1) := by
      simp only [List.map_cons, List.sum_cons, hrec]
      omega
    exact hlt.trans_le (lucas_mono (by omega : 1 ≤ i+1) (by omega))

private theorem leader_eq {i m : ℕ} (hi : 2 ≤ i) (hm : lucas i ≤ m)
    (hnext : m < lucas (i+1)) : leader m=i := by
  have h3 := (lucas_mono (by decide : 1 ≤ 2) hi).trans hm
  change 3 ≤ m at h3
  have hic : i ≤ leader m := Nat.le_findGreatest (lucas_index_le h3 hm) hm
  apply le_antisymm _ hic
  by_contra! hbad
  have hh := (leader_spec h3).2.1
  have hmono := lucas_mono (by omega : 1 ≤ i+1) (by omega : i+1 ≤ leader m)
  exact (not_le_of_gt hnext) (hmono.trans hh)

private theorem greedy_of_canonical {xs : List ℕ} (hc : LucasCanonical xs) :
    ∀ fuel : ℕ, (xs.map lucas).sum ≤ fuel → greedyIndices fuel (xs.map lucas).sum = xs := by
  induction hc with
  | nil => intro fuel _; cases fuel <;> rfl
  | one => intro fuel h; cases fuel with | zero => contradiction | succ t => rfl
  | two => intro fuel h; cases fuel with | zero => contradiction | succ t => rfl
  | @cons i xs hi hgap hzero hxs ih =>
    intro fuel hf
    let m := ((i::xs).map lucas).sum
    change m ≤ fuel at hf
    have hEq : m = lucas i + (xs.map lucas).sum := rfl
    have hLi : 3 ≤ lucas i := lucas_mono (by decide : 1 ≤ 2) hi
    have hmi : lucas i ≤ m := by omega
    have hm : 3 ≤ m := by omega
    have hnext : m < lucas (i+1) :=
      canonical_sum_lt (.cons hi hgap hzero hxs) i (by omega) (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | hh
        · exact le_rfl
        · have := hgap t hh; omega)
    have hlead := leader_eq hi hmi hnext
    obtain ⟨f, rfl⟩ : ∃ f, fuel=f+1 := ⟨fuel-1, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, m=t+3 := ⟨m-3, by omega⟩
    change greedyIndices (f+1) m = i::xs
    rw [ht]
    change leader (t+3) :: greedyIndices f (t+3-lucas (leader (t+3))) = i::xs
    rw [← ht, hlead]
    have hr : m-lucas i = (xs.map lucas).sum := by omega
    rw [hr, ih f (by omega)]

/-- Admissibility also suffices for being the registered greedy representation. -/
private theorem indices_of_canonical {xs : List ℕ} (h : LucasCanonical xs) :
    indices (xs.map lucas).sum = xs := greedy_of_canonical h _ le_rfl

private theorem canonical_no_zero_two {xs : List ℕ} (hc : LucasCanonical xs) :
    ¬ (0 ∈ xs ∧ 2 ∈ xs) := by
  induction hc with
  | nil => simp
  | one => decide
  | two => decide
  | @cons i xs hi hgap hzero hxs ih =>
    rintro ⟨h0, h2⟩
    have h0' := (List.mem_cons.mp h0).resolve_left (by omega)
    rcases List.mem_cons.mp h2 with he | h2'
    · exact hzero he.symm h0'
    · exact ih ⟨h0',h2'⟩

private theorem canonical_shift {xs : List ℕ} (hc : LucasCanonical xs) (h0 : 0 ∉ xs) :
    LucasCanonical (xs.map (·-1)) ↔ ¬ (1 ∈ xs ∧ 3 ∈ xs) := by
  constructor
  · intro h hbad
    apply canonical_no_zero_two h
    exact ⟨List.mem_map.mpr ⟨1,hbad.1,by decide⟩, List.mem_map.mpr ⟨3,hbad.2,by decide⟩⟩
  · induction hc with
    | nil => intro _; exact .nil
    | one => intro _; exact .two
    | two => intro _; exact (h0 (by simp)).elim
    | @cons i xs hi hgap hzero hxs ih =>
      intro hbad
      by_cases h2 : i=2
      · subst i
        rw [tail_nil_of_two hgap (hzero rfl)]
        exact .one
      · have h0' : 0 ∉ xs := fun h => h0 (List.mem_cons_of_mem _ h)
        have hn : ¬ (1 ∈ xs ∧ 3 ∈ xs) := fun h =>
          hbad ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩
        change LucasCanonical ((i-1) :: xs.map (·-1))
        refine .cons (by omega) ?_ ?_ (ih h0' hn)
        · intro j hj
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
          have ht' : 1 ≤ t := by by_contra! h; exact h0' (by rwa [show t=0 by omega] at ht)
          have := hgap t ht
          omega
        · intro he hm
          obtain ⟨t,ht,ht'⟩ := List.mem_map.mp hm
          have ht0 : t ≠ 0 := fun hj => h0' (hj ▸ ht)
          have ht1 : t=1 := by omega
          have hi3 : i=3 := by omega
          exact hbad ⟨List.mem_cons_of_mem _ (ht1 ▸ ht), List.mem_cons.mpr (Or.inl hi3.symm)⟩

/-- The registered step doubles exactly at the two forbidden tail patterns.
Otherwise its digit list shifts down by one. -/
theorem lucas_step_tail_rule (n : ℕ) :
    step n = if 0 ∈ indices n ∨ (1 ∈ indices n ∧ 3 ∈ indices n) then 2*n
      else (((indices n).map (·-1)).map lucas).sum := by
  by_cases h0 : 0 ∈ indices n
  · simp [step, h0]
  · let shifted := (indices n).map (·-1)
    have hc : indices (shifted.map lucas).sum = shifted ↔ LucasCanonical shifted :=
      ⟨fun h => h ▸ indices_canonical _, indices_of_canonical⟩
    have he : indices (shifted.map lucas).sum = shifted ↔ ¬ (1 ∈ indices n ∧ 3 ∈ indices n) :=
      hc.trans (canonical_shift (indices_canonical n) h0)
    change (if 0 ∈ indices n then 2*n else
      if indices (shifted.map lucas).sum = shifted then (shifted.map lucas).sum else 2*n) = _
    by_cases hp : 1 ∈ indices n ∧ 3 ∈ indices n
    · rw [if_neg h0, if_neg (fun h => he.mp h hp), if_pos (Or.inr hp)]
    · rw [if_neg h0, if_pos (he.mpr hp), if_neg (not_or.mpr ⟨h0,hp⟩)]

private theorem greedy_weight : ∀ fuel m : ℕ, m ≤ fuel → ((greedyIndices fuel m).map lucas).sum = m
  | 0, m, h => by
    have hm : m=0 := by omega
    subst m
    rfl
  | fuel+1, 0, _ => rfl
  | fuel+1, 1, _ => rfl
  | fuel+1, 2, _ => rfl
  | fuel+1, m+3, h => by
    let i := leader (m+3)
    have hi : lucas i ≤ m+3 := (leader_spec (m := m+3) (by omega)).2.1
    have hp := lucas_pos i
    change lucas i + ((greedyIndices fuel (m+3-lucas i)).map lucas).sum = m+3
    rw [greedy_weight fuel _ (by omega)]
    omega

private theorem canonical_nodup {xs : List ℕ} (h : LucasCanonical xs) : xs.Nodup := by
  induction h with
  | nil => simp
  | one => simp
  | two => simp
  | @cons i xs hi hgap hzero hxs ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun h => by have := hgap i h; omega, ih⟩

private theorem sum_finset_of_nodup (xs : List ℕ) (h : xs.Nodup) (f : ℕ → ℕ) :
    (∑ i ∈ xs.toFinset, f i) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha), List.map_cons, List.sum_cons, ih hs]

private theorem lucas_ratio (i : ℕ) (hi : 8 ≤ i) : 50*lucas i ≤ 31*lucas (i+1) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h10 : i < 10
    · interval_cases i <;> decide
    · have h1 := ih (i-1) (by omega) (by omega)
      have h2 := ih (i-2) (by omega) (by omega)
      rw [show i-1+1=i by omega] at h1
      rw [show i-2+1=i-1 by omega] at h2
      have hnext : lucas (i+1) = lucas i + lucas (i-1) := by
        rw [show i+1=(i-1)+2 by omega, lucas_rec, show i-1+1=i by omega]
      have hprev : lucas i = lucas (i-1) + lucas (i-2) := by
        nth_rw 1 [show i=(i-2)+2 by omega]
        rw [lucas_rec, show i-2+1=i-1 by omega]
      omega

/-- A successful downshift for a value above 20000 loses at least three eighths. -/
theorem lucas_downshift_upper {n : ℕ} (hn : 20000 < n) :
    8 * (((indices n).map (·-1)).map lucas).sum ≤ 5*n := by
  let l := indices n
  let s := l.toFinset
  let low (i : ℕ) := if i < 9 then lucas (i-1) else 0
  have hnd : l.Nodup := canonical_nodup (indices_canonical n)
  have heq : (∑ i ∈ s, lucas i) = n :=
    (sum_finset_of_nodup l hnd lucas).trans (greedy_weight n n le_rfl)
  have hf : (∑ i ∈ s, low i) ≤ 100 := by
    dsimp [low]
    rw [← Finset.sum_filter]
    have hsub : s.filter (fun i => i < 9) ⊆ Finset.range 9 := by
      intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    exact (Finset.sum_le_sum_of_subset hsub).trans (by decide)
  have hsum : 50 * (∑ i ∈ s, lucas (i-1)) ≤ 31*(∑ i ∈ s, lucas i) + 50*(∑ i ∈ s, low i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    dsimp only [low]
    split_ifs with hi
    · omega
    · have h := lucas_ratio (i-1) (by omega)
      rw [show i-1+1=i by omega] at h
      omega
  rw [heq, sum_finset_of_nodup l hnd (fun i => lucas (i-1))] at hsum
  change 8*((l.map (·-1)).map lucas).sum ≤ 5*n
  rw [List.map_map]
  change 8*(l.map (fun i => lucas (i-1))).sum ≤ 5*n
  omega

private theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  rw [lucas_step_tail_rule]
  split_ifs
  · omega
  · have h : ((indices n).map lucas).sum = n := greedy_weight n n le_rfl
    cases he : indices n with
    | nil => rw [he] at h; simp at h; omega
    | cons i l =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_pos_left (lucas_pos (i-1)) _

private theorem lucas_pair_mod5 (i : ℕ) : (lucasPair i).2 % 5 = (3*(lucasPair i).1) % 5 := by
  induction i with
  | zero => decide
  | succ i ih => simp only [lucasPair]; omega

private theorem shift_mod5 : ∀ xs : List ℕ, 0 ∉ xs →
    (((xs.map (·-1)).map lucas).sum) % 5 = (2*(xs.map lucas).sum) % 5
  | [], _ => rfl
  | i::xs, h0 => by
    have hi : 0 < i := Nat.pos_of_ne_zero (fun h => h0 (List.mem_cons.mpr (Or.inl h.symm)))
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i=j+1 := ⟨i-1, by omega⟩
    have hj := lucas_pair_mod5 j
    have ht := shift_mod5 xs (fun h => h0 (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons, Nat.add_sub_cancel] at ⊢
    simp only [lucas, lucasPair] at hj ⊢
    omega

private theorem step_mod5 (n : ℕ) : step n % 5 = (2*n) % 5 := by
  rw [lucas_step_tail_rule]
  split_ifs with h
  · rfl
  · have h0 : 0 ∉ indices n := fun hz => h (Or.inl hz)
    rw [shift_mod5 _ h0, show ((indices n).map lucas).sum = n from greedy_weight n n le_rfl]

private theorem iterate_basin (t n : ℕ) : (step^[t] n) % 5 = 0 ↔ n % 5 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', step_mod5]
    exact (show (2*step^[t] n) % 5 = 0 ↔ (step^[t] n) % 5 = 0 by omega).trans ih

private abbrev downCount (n t : ℕ) : ℕ :=
  Nat.count (fun i =>
    0 ∉ indices (step^[i] n) ∧ ¬ (1 ∈ indices (step^[i] n) ∧ 3 ∈ indices (step^[i] n))) t

private theorem growth_bound (n t : ℕ) (above : ∀ i < t, 20000 < step^[i] n) :
    (step^[t] n : ℚ) ≤ (n : ℚ) * 2^(t-downCount n t) * (5/8 : ℚ)^(downCount n t) := by
  induction t with
  | zero => simp [downCount]
  | succ t ih =>
    let x := step^[t] n
    let d := downCount n t
    have hc : d ≤ t := Nat.count_le _
    have hbase : (x : ℚ) ≤ (n : ℚ) * 2^(t-d) * (5/8 : ℚ)^d :=
      ih (fun i hi => above i (by omega))
    have hlarge : 20000 < x := above t (by omega)
    rw [Function.iterate_succ_apply']
    change (step x : ℚ) ≤ (n : ℚ) * 2^(t+1-downCount n (t+1)) * (5/8 : ℚ)^(downCount n (t+1))
    by_cases hbad : 0 ∈ indices x ∨ (1 ∈ indices x ∧ 3 ∈ indices x)
    · have hnot : ¬ (0 ∉ indices x ∧ ¬ (1 ∈ indices x ∧ 3 ∈ indices x)) := by
        exact fun h => hbad.elim h.1 h.2
      dsimp only [x] at hnot
      have hcount : downCount n (t+1) = d := by
        simp only [downCount, Nat.count_succ, if_neg hnot, Nat.add_zero, d]
      rw [hcount, show t+1-d=(t-d)+1 by omega]
      have hx : step x=2*x := by rw [lucas_step_tail_rule, if_pos hbad]
      calc
        (step x : ℚ) = (x : ℚ)*2 := by rw [hx]; push_cast; ring
        _ ≤ ((n : ℚ) * 2^(t-d) * (5/8 : ℚ)^d)*2 :=
          mul_le_mul_of_nonneg_right hbase (by norm_num)
        _ = _ := by rw [pow_succ]; ring
    · have hgood : 0 ∉ indices x ∧ ¬ (1 ∈ indices x ∧ 3 ∈ indices x) := not_or.mp hbad
      dsimp only [x] at hgood
      have hcount : downCount n (t+1) = d+1 := by
        simp only [downCount, Nat.count_succ, if_pos hgood, d]
      rw [hcount, show t+1-(d+1)=t-d by omega]
      have hN : 8*step x ≤ 5*x := by
        rw [lucas_step_tail_rule, if_neg hbad]
        exact lucas_downshift_upper hlarge
      have hQ : 8*(step x : ℚ) ≤ 5*(x : ℚ) := by exact_mod_cast hN
      calc
        (step x : ℚ) ≤ (x : ℚ)*(5/8 : ℚ) := by linarith only [hQ]
        _ ≤ ((n : ℚ) * 2^(t-d) * (5/8 : ℚ)^d)*(5/8 : ℚ) :=
          mul_le_mul_of_nonneg_right hbase (by norm_num)
        _ = _ := by rw [pow_succ]; ring

private theorem three_fifths_contract {t d : ℕ} (ht : 0 < t) (hc : d ≤ t) (hf : 3*t ≤5*d) :
    (2 : ℚ)^(t-d)*(5/8 : ℚ)^d < 1 := by
  have hU : (2 : ℚ)^(5*(t-d)) ≤ (2 : ℚ)^(2*t) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hD : (5/8 : ℚ)^(5*d) ≤ (5/8 : ℚ)^(3*t) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hf
  have hPow : (((2 : ℚ)^(t-d)*(5/8 : ℚ)^d)^5) < 1 := by
    calc
      _ = (2 : ℚ)^(5*(t-d))*(5/8 : ℚ)^(5*d) := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm _ 5, Nat.mul_comm d 5]
      _ ≤ (2 : ℚ)^(2*t)*(5/8 : ℚ)^(3*t) := mul_le_mul hU hD (by positivity) (by positivity)
      _ = (125/128 : ℚ)^t := by rw [pow_mul, pow_mul (5/8 : ℚ), ← mul_pow]; norm_num
      _ < 1 := pow_lt_one₀ (by norm_num) (by norm_num) ht.ne'
  by_contra! h
  exact (not_lt_of_ge (one_le_pow₀ h)) hPow

/-- Finite interval below the cutoff. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 20000 → ∃ t : ℕ,
  let x := step^[t] n
  if n % 5 = 0 then x = 5 ∨ x = 70 else x = 2 ∨ x = 23

/-- An orbit confined above the cutoff admits a prefix with at least three downshifts per five steps. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → (∀ i : ℕ, 20000 < step^[i] n) → ∃ t : ℕ, 0 < t ∧
  3*t ≤ 5*Nat.count (fun i =>
    0 ∉ indices (step^[i] n) ∧ ¬ (1 ∈ indices (step^[i] n) ∧ 3 ∈ indices (step^[i] n))) t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399721.main := by
  intro h1 h2 n hn
  have hlow : ∃ j : ℕ, step^[j] n ≤ 20000 := by
    by_contra! high
    let orbit := Set.range (fun j : ℕ => step^[j] n)
    let m := sInf orbit
    have hm : m ∈ orbit := Nat.sInf_mem ⟨n, 0, rfl⟩
    obtain ⟨j, hj⟩ := hm
    change step^[j] n = m at hj
    have follow (t : ℕ) : step^[t] m = step^[t+j] n := by
      rw [Function.iterate_add_apply, hj]
    have hhigh (t : ℕ) : 20000 < step^[t] m := by rw [follow]; exact high _
    have hm0 : 20000 < m := by simpa only [Function.iterate_zero, id_eq] using hhigh 0
    obtain ⟨t, ht, hs⟩ := h2 m hm0 hhigh
    have hmPos : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have hc : downCount m t ≤ t := Nat.count_le _
    have hd := three_fifths_contract ht hc hs
    have hstrict : (step^[t] m : ℚ) < m :=
      (growth_bound m t (fun i _ => hhigh i)).trans_lt (by
        rw [mul_assoc]
        simpa only [mul_one] using mul_lt_mul_of_pos_left hd hmPos)
    have hlt : step^[t] m < m := by exact_mod_cast hstrict
    exact hlt.not_ge (Nat.sInf_le (show step^[t] m ∈ orbit from ⟨t+j, (follow t).symm⟩))
  obtain ⟨j, hj⟩ := hlow
  have hpos (i : ℕ) : 0 < step^[i] n := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [Function.iterate_succ_apply']; exact step_pos ih
  obtain ⟨t, ht⟩ := h1 (step^[j] n) (hpos j) hj
  refine ⟨t+j, ?_⟩
  dsimp only
  rw [Function.iterate_add_apply]
  by_cases hzero : n % 5 = 0
  · rw [if_pos hzero]
    dsimp only at ht
    rwa [if_pos ((iterate_basin j n).mpr hzero)] at ht
  · rw [if_neg hzero]
    have hne : (step^[j] n) % 5 ≠ 0 := fun h => hzero ((iterate_basin j n).mp h)
    dsimp only at ht
    rwa [if_neg hne] at ht

end OMA.R_oeis_a399721_R2
