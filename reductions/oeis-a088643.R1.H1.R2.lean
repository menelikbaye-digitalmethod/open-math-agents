import OMAReductions.R_oeis_a088643_R1
import Mathlib.NumberTheory.Bertrand

/-!
# Contracting forced prime-sum pairs in a greedy row

Credit: @William7743
Source: https://oeis.org/A088643

For the largest prime p below twice the starting value m, the upper interval
[p-m,m] splits into reflection pairs. Whenever the walk first enters an intact
pair, its other endpoint is the largest possible next choice. Representatives
below p/2 therefore suffice to store the unused vertices at pair boundaries.
-/

namespace OMA.R_oeis_a088643_R1_H1_R2

open Finset OMA.S_oeis_a088643

/-- The complement of the row can be recovered from the unused representatives. -/
def H1 : Prop :=
  ∀ m p : ℕ, 2 ≤ m → m < p → p < 2*m → p.Prime →
    (∀ q, q.Prime → q < 2*m → q ≤ p) →
    let a := p-m
    let expand (C : Finset ℕ) := C ∪ (C.filter (fun z => a ≤ z)).image (fun z => p-z)
    let step (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
      let choices := (expand st.2).filter (fun y => (y + st.1).Prime)
      if h : choices.Nonempty then
        let y := choices.max' h
        (if a ≤ y then p-y else y, st.2.erase (min y (p-y)))
      else st
    let C := (Icc 1 (p/2)).erase a
    Icc 1 m \ (row m).toFinset = expand ((step^[p/2-1] (a,C)).2)

/-- Exhaustion of the contracted states in the even, composite predecessor case. -/
def H2 : Prop :=
  ∀ m p : ℕ, 2 ≤ m → Even m → ¬ (2*m-1).Prime → m < p → p < 2*m → p.Prime →
    (∀ q, q.Prime → q < 2*m → q ≤ p) →
    let a := p-m
    let expand (C : Finset ℕ) := C ∪ (C.filter (fun z => a ≤ z)).image (fun z => p-z)
    let step (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
      let choices := (expand st.2).filter (fun y => (y + st.1).Prime)
      if h : choices.Nonempty then
        let y := choices.max' h
        (if a ≤ y then p-y else y, st.2.erase (min y (p-y)))
      else st
    let C := (Icc 1 (p/2)).erase a
    (step^[p/2-1] (a,C)).2 = ∅

theorem a88_mem_expand {m p : ℕ} {C : Finset ℕ}
    (hmp : m < p) (hpm : p < 2*m)
    (hC : ∀ z ∈ C, 1 ≤ z ∧ z ≤ p/2) (y : ℕ) :
    y ∈ (fun C : Finset ℕ => C ∪ (C.filter (fun z => p-m ≤ z)).image (fun z => p-z)) C ↔
      (1 ≤ y ∧ y ≤ m) ∧ (min y (p-y)) ∈ C := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (hy | ⟨z, ⟨hz, ha⟩, rfl⟩)
    · obtain ⟨h1, h2⟩ := hC y hy
      have hm : min y (p-y) = y := min_eq_left (by omega)
      exact ⟨⟨h1, by omega⟩, by simpa [hm] using hy⟩
    · obtain ⟨h1, h2⟩ := hC z hz
      have hm : min (p-z) (p-(p-z)) = z := by
        rw [min_eq_right (by omega)]
        omega
      exact ⟨⟨by omega, by omega⟩, by simpa [hm] using hz⟩
  · rintro ⟨⟨hy1, hym⟩, hy⟩
    by_cases hh : y ≤ p-y
    · exact Or.inl (by simpa [min_eq_left hh] using hy)
    · exact Or.inr ⟨p-y, ⟨by simpa [min_eq_right (by omega : p-y ≤ y)] using hy,
        by omega⟩, by omega⟩

theorem a88_rep_eq {p x y : ℕ} (hx : x ≤ p) (hy : y ≤ p) :
    (min x (p-x)) = (min y (p-y)) ↔ x = y ∨ x = p-y := by
  by_cases h₁ : x ≤ p-x <;> by_cases h₂ : y ≤ p-y
  · rw [min_eq_left h₁, min_eq_left h₂]; omega
  · rw [min_eq_left h₁, min_eq_right (by omega : p-y ≤ y)]; omega
  · rw [min_eq_right (by omega : p-x ≤ x), min_eq_left h₂]; omega
  · rw [min_eq_right (by omega : p-x ≤ x), min_eq_right (by omega : p-y ≤ y)]; omega

theorem a88_expand_erase {m p : ℕ} {C : Finset ℕ} {y : ℕ}
    (hmp : m < p) (hpm : p < 2*m)
    (hC : ∀ z ∈ C, 1 ≤ z ∧ z ≤ p/2)
    (hy : y ∈ (fun C : Finset ℕ => C ∪ (C.filter (fun z => p-m ≤ z)).image (fun z => p-z)) C) :
    (fun C : Finset ℕ => C ∪ (C.filter (fun z => p-m ≤ z)).image (fun z => p-z)) (C.erase ((min y (p-y)))) =
      if p-m ≤ y then (((fun C : Finset ℕ => C ∪ (C.filter (fun z => p-m ≤ z)).image (fun z => p-z)) C).erase y).erase (p-y)
      else ((fun C : Finset ℕ => C ∪ (C.filter (fun z => p-m ≤ z)).image (fun z => p-z)) C).erase y := by
  have hC' : ∀ z ∈ C.erase ((min y (p-y))), 1 ≤ z ∧ z ≤ p/2 :=
    fun z hz => hC z (Finset.mem_of_mem_erase hz)
  have hym := ((a88_mem_expand hmp hpm hC y).mp hy).1.2
  ext x
  rw [a88_mem_expand hmp hpm hC' x, Finset.mem_erase]
  by_cases ha : p-m ≤ y
  · rw [if_pos ha, Finset.mem_erase, Finset.mem_erase, a88_mem_expand hmp hpm hC x]
    constructor
    · rintro ⟨hx, hne, hxC⟩
      rw [ne_eq, a88_rep_eq (by omega : x ≤ p) (by omega : y ≤ p), not_or] at hne
      exact ⟨hne.2, hne.1, hx, hxC⟩
    · rintro ⟨hne', hne, hx, hxC⟩
      exact ⟨hx, fun h => ((a88_rep_eq (by omega : x ≤ p) (by omega : y ≤ p)).mp h).elim hne hne', hxC⟩
  · rw [if_neg ha, Finset.mem_erase, a88_mem_expand hmp hpm hC x]
    constructor
    · rintro ⟨hx, hne, hxC⟩
      rw [ne_eq, a88_rep_eq (by omega : x ≤ p) (by omega : y ≤ p), not_or] at hne
      exact ⟨hne.1, hx, hxC⟩
    · rintro ⟨hne, hx, hxC⟩
      exact ⟨hx, fun h => ((a88_rep_eq (by omega : x ≤ p) (by omega : y ≤ p)).mp h).elim hne (by omega), hxC⟩

theorem a88_reflect_mem {m p : ℕ} {C : Finset ℕ} {y : ℕ}
    (hmp : m < p) (hpm : p < 2*m) (hp : Odd p)
    (hC : ∀ z ∈ C, 1 ≤ z ∧ z ≤ p/2)
    (hy : y ∈ (fun C : Finset ℕ => C ∪ (C.filter (fun z => p-m ≤ z)).image (fun z => p-z)) C) (ha : p-m ≤ y) :
    p-y ∈ (fun C : Finset ℕ => C ∪ (C.filter (fun z => p-m ≤ z)).image (fun z => p-z)) C ∧ p-y ≠ y := by
  obtain ⟨⟨hy1, hym⟩, hyC⟩ := (a88_mem_expand hmp hpm hC y).mp hy
  have hrep := (a88_rep_eq (by omega : p-y ≤ p) (by omega : y ≤ p)).mpr (Or.inr rfl)
  refine ⟨(a88_mem_expand hmp hpm hC (p-y)).mpr ⟨⟨by omega, by omega⟩, hrep.symm ▸ hyC⟩, ?_⟩
  obtain ⟨k, hk⟩ := hp
  omega



private lemma head_reverse_range_filter (p : ℕ → Bool) (n y : ℕ) :
    ((List.range n).reverse.filter p).head? = some y ↔
      y < n ∧ p y = true ∧ ∀ z, z < n → p z = true → z ≤ y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.reverse_append]
    change (List.filter p (n :: (List.range n).reverse)).head? = some y ↔ _
    cases h : p n with
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false, ih]
      constructor
      · rintro ⟨hy, hp, hmax⟩
        refine ⟨by omega, hp, ?_⟩
        intro z hz hzp
        have hne : z ≠ n := by
          rintro rfl
          simp [h] at hzp
        exact hmax z (by omega) hzp
      · rintro ⟨hy, hp, hmax⟩
        have hne : y ≠ n := by
          rintro rfl
          simp [h] at hp
        exact ⟨by omega, hp, fun z hz hz' => hmax z (by omega) hz'⟩
    | true =>
      simp only [List.filter_cons, h, if_true, List.head?_cons, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega, h, fun z hz _ => by omega⟩
      · rintro ⟨hy, _, hmax⟩
        have := hmax n (by omega) h
        omega

lemma next_eq_some_iff_best {m y : ℕ} {r : List ℕ} (hm : m ∈ r) :
    next m r = some y ↔
      y ∈ Finset.Icc 1 m \ r.toFinset ∧ (y + r.getLast!).Prime ∧
      ∀ z ∈ Finset.Icc 1 m \ r.toFinset, (z + r.getLast!).Prime → z ≤ y := by
  unfold next
  rw [head_reverse_range_filter]
  simp only [decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset]
  have hb (z : ℕ) (hz : z ∉ r) : z ≤ m ↔ z < m := by
    have hne : z ≠ m := fun h => hz (h.symm ▸ hm)
    omega
  constructor
  · rintro ⟨hy, ⟨hy1, hnew, hp⟩, hmax⟩
    exact ⟨⟨⟨hy1, hy.le⟩, hnew⟩, hp,
      fun z ⟨⟨hz1, hz2⟩, hznew⟩ hzp => hmax z ((hb z hznew).mp hz2) ⟨hz1, hznew, hzp⟩⟩
  · rintro ⟨⟨⟨hy1, hy2⟩, hnew⟩, hp, hmax⟩
    exact ⟨(hb y hnew).mp hy2, ⟨hy1, hnew, hp⟩,
      fun z hz ⟨hz1, hznew, hzp⟩ => hmax z ⟨⟨hz1, hz.le⟩, hznew⟩ hzp⟩

lemma next_of_best {m y : ℕ} {r : List ℕ} {U : Finset ℕ}
    (hm : m ∈ r) (hU : U = Finset.Icc 1 m \ r.toFinset)
    (hy : y ∈ U) (hp : (y + r.getLast!).Prime)
    (hmax : ∀ z ∈ U, (z + r.getLast!).Prime → z ≤ y) :
    next m r = some y := by
  subst U
  exact (next_eq_some_iff_best hm).mpr ⟨hy, hp, hmax⟩

lemma next_some_bounds {n m : ℕ} {r : List ℕ} (h : next n r = some m) :
    1 ≤ m ∧ m < n ∧ m ∉ r ∧ (m + r.getLast!).Prime := by
  unfold next at h
  generalize he : (List.range n).reverse.filter (fun m => decide (1 ≤ m ∧ m ∉ r ∧ (m + r.getLast!).Prime)) = l at h
  have hm : m ∈ l := by
    cases l with
    | nil => simp at h
    | cons a l => simpa using Or.inl (Option.some.inj h).symm
  rw [← he] at hm
  simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq] at hm
  exact ⟨hm.2.1, hm.1, hm.2.2⟩

lemma next_none_iff {n : ℕ} {r : List ℕ} :
    next n r = none ↔ ∀ m, 1 ≤ m → m < n → m ∉ r → ¬ (m + r.getLast!).Prime := by
  unfold next
  rw [List.head?_eq_none_iff]
  constructor
  · intro h m hpos hlt hmiss hp
    have hm : m ∈ ((List.range n).reverse.filter fun m =>
        decide (1 ≤ m ∧ m ∉ r ∧ (m + r.getLast!).Prime)) := by
      simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]
      exact ⟨hlt, hpos, hmiss, hp⟩
    rw [h] at hm
    exact List.not_mem_nil hm
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro m hm
    simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq] at hm
    exact h m hm.2.1 hm.1 hm.2.2.1 hm.2.2.2

private lemma append_step {n m : ℕ} {r : List ℕ} (h : next n r = some m)
    (hd : r.Nodup) (hb : ∀ a ∈ r, 1 ≤ a ∧ a ≤ n) :
    (r ++ [m]).Nodup ∧ ∀ a ∈ r ++ [m], 1 ≤ a ∧ a ≤ n := by
  obtain ⟨hpos, hlt, hmiss, _⟩ := next_some_bounds h
  refine ⟨?_, ?_⟩
  · simp only [List.nodup_append, hd, List.nodup_singleton, true_and,
      List.mem_singleton]
    rintro a ha b rfl hab
    exact hmiss (hab ▸ ha)
  · intro a ha
    rw [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hb a ha
    · exact ⟨hpos, hlt.le⟩

private lemma build_invariants (n fuel : ℕ) (r : List ℕ)
    (hd : r.Nodup) (hb : ∀ a ∈ r, 1 ≤ a ∧ a ≤ n)
    (hstart : n ∈ r) (hf : n + 1 ≤ r.length + fuel) :
    (build n fuel r).Nodup ∧
      (∀ m ∈ build n fuel r, 1 ≤ m ∧ m ≤ n) ∧
      n ∈ build n fuel r ∧ next n (build n fuel r) = none := by
  induction fuel generalizing r with
  | zero =>
    refine ⟨hd, hb, hstart, ?_⟩
    cases h : next n r with
    | none => exact h
    | some m =>
      obtain ⟨ha, hbnd⟩ := append_step h hd hb
      have hsub : (r ++ [m]).toFinset ⊆ Finset.Icc 1 n := by
        intro a hmem
        exact Finset.mem_Icc.mpr (hbnd a (List.mem_toFinset.mp hmem))
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup ha, Nat.card_Icc] at hc
      simp only [List.length_append, List.length_singleton] at hc
      omega
  | succ fuel ih =>
    cases h : next n r with
    | none => simpa [build, h] using And.intro hd (And.intro hb (And.intro hstart h))
    | some m =>
      obtain ⟨hd', hb'⟩ := append_step h hd hb
      simpa [build, h] using ih (r ++ [m]) hd' hb' (by simp [hstart]) (by simp; omega)

theorem row_terminal_facts {n : ℕ} (hn : 1 ≤ n) :
    (row n).Nodup ∧ (∀ m ∈ row n, 1 ≤ m ∧ m ≤ n) ∧
      n ∈ row n ∧ next n (row n) = none := by
  exact build_invariants n n [n] (by simp) (by simpa using hn) (by simp) (by simp)

theorem initial_reflection_mem {m p : ℕ} (hm : m < p) (hp : p < 2 * m) :
    p - m ∈ Finset.Icc 1 (p / 2) := by
  rw [Finset.mem_Icc]
  omega

theorem initial_reflection_card {m p : ℕ} (hm : m < p) (hp : p < 2 * m) :
    ((Finset.Icc 1 (p / 2)).erase (p - m)).card = p / 2 - 1 := by
  rw [Finset.card_erase_of_mem (initial_reflection_mem hm hp), Nat.card_Icc]
  omega

theorem initial_reflection_expand {m p : ℕ} (hm : m < p) (hp : p < 2 * m)
    (hOdd : Odd p) :
    let a := p - m
    let C := (Finset.Icc 1 (p / 2)).erase a
    C ∪ (C.filter (fun z => a ≤ z)).image (fun z => p - z) =
      Finset.Icc 1 m \ ({m, a} : Finset ℕ) := by
  have hParity : p % 2 = 1 := Nat.odd_iff.mp hOdd
  dsimp only
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨ha, hLo, hHi⟩ | ⟨z, ⟨⟨ha, hLo, hHi⟩, hz⟩, hEq⟩)
    · exact ⟨⟨hLo, by omega⟩, fun hx => hx.elim (by omega) ha⟩
    · have hzStrict : p - m < z := lt_of_le_of_ne hz (Ne.symm ha)
      have hxUpper : x < m := by omega
      have hxLower : p / 2 < x := by omega
      have haUpper : p - m ≤ p / 2 := by omega
      exact ⟨⟨by omega, hxUpper.le⟩, fun hx => hx.elim (by omega) (by omega)⟩
  · rintro ⟨⟨hLo, hHi⟩, hExceptions⟩
    by_cases hx : x ≤ p / 2
    · left
      exact ⟨by omega, hLo, hx⟩
    · right
      refine ⟨p - x, ⟨⟨by omega, by omega, by omega⟩, by omega⟩, by omega⟩

theorem exists_largest_bertrand_prime {m : ℕ} (hm : 2 ≤ m) :
    ∃ p, p.Prime ∧ m < p ∧ p < 2 * m ∧ Odd p ∧
      ∀ q, q.Prime → q < 2 * m → q ≤ p := by
  obtain ⟨r, hr, hmr, hrle⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hrlt : r < 2 * m := by
    rcases hr.eq_two_or_odd with h | h <;> omega
  let s := (Finset.range (2 * m)).filter Nat.Prime
  have hrs : r ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlt, hr⟩
  have hs : s.Nonempty := ⟨r, hrs⟩
  let p := s.max' hs
  have hp := Finset.mem_filter.mp (Finset.max'_mem s hs)
  have hrp : r ≤ p := Finset.le_max' s r hrs
  have hmp : m < p := by omega
  have hOdd : Odd p := by
    rw [Nat.odd_iff]
    rcases hp.2.eq_two_or_odd with h | h <;> omega
  exact ⟨p, hp.2, hmp, Finset.mem_range.mp hp.1, hOdd, fun q hq hqLt =>
    Finset.le_max' s q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqLt, hq⟩)⟩

private theorem build_of_stopped {m : ℕ} {r : List ℕ} (stop : next m r = none) (fuel : ℕ) :
    build m fuel r = r := by cases fuel <;> simp [build,stop]

private theorem unseen_snoc (m y : ℕ) (r : List ℕ) :
    Icc 1 m \ (r ++ [y]).toFinset = (Icc 1 m \ r.toFinset).erase y := by
  ext z; simp only [mem_sdiff,mem_erase,List.mem_toFinset,List.mem_append,List.mem_singleton]; tauto

/-- At a pair boundary each successful contracted step consumes exactly one representative. -/
theorem contracted_row : H1 := by
  intro m p hm hmp hpm hp top
  let a := p-m
  let expand (C : Finset ℕ) := C ∪ (C.filter (fun z => a ≤ z)).image (fun z => p-z)
  let step (st : ℕ × Finset ℕ) : ℕ × Finset ℕ :=
    let choices := (expand st.2).filter (fun y => (y + st.1).Prime)
    if h : choices.Nonempty then
      let y := choices.max' h
      (if a ≤ y then p-y else y, st.2.erase (min y (p-y)))
    else st
  let C₀ := (Icc 1 (p/2)).erase a
  have hodd := hp.odd_of_ne_two (by omega)
  have go (k : ℕ) (C : Finset ℕ) (r : List ℕ) (fuel : ℕ)
      (rounds : C.card ≤ k) (enough : (expand C).card ≤ fuel)
      (bounds : ∀ z ∈ C, 1 ≤ z ∧ z ≤ p/2)
      (seen : m ∈ r) (unseen : expand C = Icc 1 m \ r.toFinset) :
      Icc 1 m \ (build m fuel r).toFinset = expand ((step^[k] (r.getLast!,C)).2) := by
    induction k generalizing C r fuel with
    | zero =>
      have ce : C = ∅ := card_eq_zero.mp (by omega)
      have ue : expand C = ∅ := by simp [ce,expand]
      have stop : next m r = none := by
        cases h : next m r with
        | none => rfl
        | some y =>
          have mem := ((next_eq_some_iff_best seen).mp h).1
          rw [← unseen,ue] at mem
          exact (notMem_empty _ mem).elim
      simpa only [Function.iterate_zero_apply,build_of_stopped stop] using unseen.symm
    | succ k ih =>
      let choices := (expand C).filter (fun y => (y+r.getLast!).Prime)
      by_cases hc : choices.Nonempty
      · let y := choices.max' hc
        obtain ⟨hy,prime⟩ := mem_filter.mp (max'_mem choices hc)
        have repmem := ((a88_mem_expand hmp hpm bounds y).mp hy).2
        let D := C.erase (min y (p-y))
        have smaller : D.card ≤ k := by
          dsimp [D]; rw [card_erase_of_mem repmem]; omega
        have dbounds z (hz : z ∈ D) := bounds z (mem_of_mem_erase hz)
        have first : next m r = some y := next_of_best seen unseen hy prime
          (fun z hz hzpr => le_max' choices z (mem_filter.mpr ⟨hz,hzpr⟩))
        have update := a88_expand_erase hmp hpm bounds hy
        change expand D = (if a ≤ y then ((expand C).erase y).erase (p-y) else (expand C).erase y) at update
        have stepval : step (r.getLast!,C) = (if a ≤ y then p-y else y,D) := by
          dsimp only [step]
          rw [dif_pos hc]
        have hyU := (a88_mem_expand hmp hpm bounds y).mp hy
        have hym : y < m := by
          have hne : y ≠ m := by
            have h := hy; rw [unseen] at h
            have hnot : y ∉ r := fun hy' => (mem_sdiff.mp h).2 (List.mem_toFinset.mpr hy')
            intro e
            exact hnot (by rwa [e])
          omega
        have card1 : ((expand C).erase y).card = (expand C).card - 1 := card_erase_of_mem hy
        have posC : 0 < (expand C).card := card_pos.mpr ⟨y,hy⟩
        cases fuel with
        | zero =>
          have hpos := card_pos.mpr (show (expand C).Nonempty from ⟨y,hy⟩)
          omega
        | succ fuel =>
          rw [build,first,Function.iterate_succ_apply,stepval]
          change Icc 1 m \ (build m fuel (r++[y])).toFinset = expand ((step^[k] (if a ≤ y then p-y else y,D)).2)
          by_cases paired : a ≤ y
          · rw [if_pos paired] at update ⊢
            obtain ⟨hmem,hne⟩ := a88_reflect_mem hmp hpm hodd bounds hy paired
            have hpair : p-y ∈ (expand C).erase y := mem_erase.mpr ⟨hne,hmem⟩
            have second : next m (r++[y]) = some (p-y) := by
              apply next_of_best (by simp [seen]) (by rw [unseen_snoc,← unseen]) hpair
              · rw [show (r++[y]).getLast! = y by simp]
                rwa [Nat.sub_add_cancel (by omega : y ≤ p)]
              · intro z hz hprime
                have hz' := mem_of_mem_erase hz
                have bound := ((a88_mem_expand hmp hpm bounds z).mp hz').1.2
                have hp' : (z+y).Prime := by simpa using hprime
                have := top (z+y) hp' (by omega)
                omega
            have card2 : (((expand C).erase y).erase (p-y)).card = ((expand C).erase y).card-1 := card_erase_of_mem hpair
            cases fuel with
            | zero =>
              have hpos := card_pos.mpr (show ((expand C).erase y).Nonempty from ⟨p-y,hpair⟩)
              omega
            | succ f =>
              rw [build,second]
              have u : expand D = Icc 1 m \ ((r++[y])++[p-y]).toFinset := by
                rw [unseen_snoc,unseen_snoc,← unseen,update]
              have len : (expand D).card ≤ f := by rw [update]; omega
              simpa using ih D ((r++[y])++[p-y]) f smaller len dbounds (by simp [seen]) u
          · rw [if_neg paired] at update ⊢
            have u : expand D = Icc 1 m \ (r++[y]).toFinset := by rw [unseen_snoc,← unseen,update]
            have len : (expand D).card ≤ fuel := by rw [update]; omega
            simpa using ih D (r++[y]) fuel smaller len dbounds (by simp [seen]) u
      · have stop : next m r = none := by
          cases h : next m r with
          | none => rfl
          | some y =>
            have h := (next_eq_some_iff_best seen).mp h
            exact (hc ⟨y,mem_filter.mpr ⟨unseen.symm ▸ h.1,h.2.1⟩⟩).elim
        have ss : step (r.getLast!,C) = (r.getLast!,C) := by dsimp only [step]; rw [dif_neg hc]
        rw [build_of_stopped stop, Function.iterate_fixed ss]
        exact unseen.symm
  have init := initial_reflection_expand hmp hpm hodd
  change expand C₀ = Icc 1 m \ ({m,a}:Finset ℕ) at init
  have first : next m [m] = some a := by
    apply (next_eq_some_iff_best (by simp : m ∈ [m])).mpr
    have am : a < m := by dsimp [a]; omega
    refine ⟨by simp [a,mem_Icc]; omega,?_,?_⟩
    · simpa [a,Nat.sub_add_cancel hmp.le] using hp
    · intro z hz hzpr
      have hz' := (mem_Icc.mp (mem_sdiff.mp hz).1).2
      have hne : z ≠ m := by simpa using (mem_sdiff.mp hz).2
      have := top (z+m) (by simpa using hzpr) (by omega)
      dsimp [a]; omega
  have len : (expand C₀).card ≤ m-1 := by
    rw [init]
    have sub : (Icc 1 m \ ({m,a}:Finset ℕ)) ⊆ (Icc 1 m).erase m := by
      intro z hz
      exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hz).2 (by simp [h]),(mem_sdiff.mp hz).1⟩
    have := card_le_card sub
    rwa [card_erase_of_mem (mem_Icc.mpr ⟨by omega,le_rfl⟩),Nat.card_Icc] at this
  have result := go (p/2-1) C₀ [m,a] (m-1) (by rw [initial_reflection_card hmp hpm]) len
    (fun z hz => mem_Icc.mp (mem_of_mem_erase hz)) (by simp) (by simpa using init)
  change Icc 1 m \ (build m m [m]).toFinset = expand ((step^[p/2-1] (a,C₀)).2)
  have unfoldFirst : build m m [m] = build m (m-1) [m,a] := by
    nth_rw 2 [show m = (m-1)+1 by omega]
    rw [build,first]
    rfl
  rw [unfoldFirst]
  exact result

/-- A row cannot leave just one endpoint of a top reflection pair unused. -/
theorem upper_pair_mem_iff {m p : ℕ} (hm : 2 ≤ m) (hmp : m < p) (hpm : p < 2*m)
    (hp : p.Prime) (top : ∀ q, q.Prime → q < 2*m → q ≤ p)
    {y : ℕ} (hy : p-m ≤ y) (hym : y ≤ m) :
    y ∈ row m ↔ p-y ∈ row m := by
  have recover := contracted_row m p hm hmp hpm hp top
  let a := p-m
  let expand (C : Finset ℕ) := C ∪ (C.filter (fun z => a ≤ z)).image (fun z => p-z)
  have symm (C : Finset ℕ) (x : ℕ) (hx : a ≤ x) (hxm : x ≤ m) (hc : x ∈ expand C) :
      p-x ∈ expand C := by
    rcases mem_union.mp hc with h | h
    · exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨h,hx⟩,rfl⟩)
    · obtain ⟨z,hz,ez⟩ := mem_image.mp h
      have xpos : 0 < x := by dsimp [a] at hx; omega
      have zeq : p-x = z := by omega
      exact mem_union_left _ (zeq ▸ (mem_filter.mp hz).1)
  have transfer (x : ℕ) (hx : a ≤ x) (hxm : x ≤ m) (hmiss : x ∉ row m) : p-x ∉ row m := by
    have hxpos : 1 ≤ x := by dsimp [a] at hx; omega
    have hu : x ∈ Icc 1 m \ (row m).toFinset := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hxpos,hxm⟩,by simpa using hmiss⟩
    rw [recover] at hu
    have hpair := symm _ x hx hxm hu
    have hpair' : p-x ∈ Icc 1 m \ (row m).toFinset := by rw [recover]; exact hpair
    simpa using (mem_sdiff.mp hpair').2
  constructor
  · intro h
    by_contra h'
    have := transfer (p-y) (by dsimp [a]; omega) (by omega) h'
    rw [show p-(p-y)=y by omega] at this
    exact this h
  · exact fun h => by_contra fun h' => transfer y hy hym h' h


theorem main : H1 → H2 → OMA.R_oeis_a088643_R1.H1 := by
  intro recover exhaust n hn hcomp he
  obtain ⟨p,hp,hmp,hpm,_,top⟩ := exists_largest_bertrand_prime (m:=n+1) (by omega)
  have h := recover (n+1) p (by omega) hmp hpm hp top
  have stop := exhaust (n+1) p (by omega) he (by rwa [show 2*(n+1)-1 = 2*n+1 by omega]) hmp hpm hp top
  dsimp only at h stop
  rw [stop] at h
  simp only [filter_empty,image_empty,union_empty] at h
  apply Subset.antisymm
  · intro y hy
    exact mem_Icc.mpr ((row_terminal_facts (n:=n+1) (by omega)).2.1 y (List.mem_toFinset.mp hy))
  · exact sdiff_eq_empty_iff_subset.mp h

/-- The reduced exhaustion condition also follows from the original row assertion. -/
theorem contracted_exhaustion_iff : OMA.R_oeis_a088643_R1.H1 ↔ H2 := by
  refine ⟨?_,main contracted_row⟩
  intro complete m p hm he hcomp hmp hpm hp top
  have hrow := complete (m-1) (by omega) (by rwa [show 2*(m-1)+1 = 2*m-1 by omega])
    (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using he)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hrow
  have h := contracted_row m p hm hmp hpm hp top
  rw [hrow,sdiff_self] at h
  dsimp only at h ⊢
  exact (union_eq_empty.mp h.symm).1

private theorem build_parity_balance (n fuel : ℕ) (r : List ℕ)
    (hLast : r.getLast! ∈ r) (hPos : 0 < r.getLast!)
    (hBalance : (r.toFinset.filter (fun x => x % 2 = 0)).card =
      (r.toFinset.filter (fun x => x % 2 = 1)).card +
        (if r.getLast! % 2 = 0 then 1 else 0)) :
    ((build n fuel r).toFinset.filter (fun x => x % 2 = 0)).card =
      ((build n fuel r).toFinset.filter (fun x => x % 2 = 1)).card +
        (if (build n fuel r).getLast! % 2 = 0 then 1 else 0) := by
  induction fuel generalizing r with
  | zero => exact hBalance
  | succ fuel ih =>
    rw [build]
    split
    next => exact hBalance
    next m hm =>
      obtain ⟨hmPos, _, hmFresh, hmPrime⟩ := next_some_bounds hm
      have hne : m ≠ r.getLast! := fun h => hmFresh (h ▸ hLast)
      have hsum : (m + r.getLast!) % 2 = 1 := by
        rcases hmPrime.eq_two_or_odd with htwo | hOdd
        · omega
        · exact hOdd
      have hLastAppend : (r ++ [m]).getLast! = m := by simp
      have hSet : (r ++ [m]).toFinset = insert m r.toFinset := by
        ext x
        simp
      have hFresh : ∀ k : ℕ, m ∉ r.toFinset.filter (fun x => x % 2 = k) := by
        intro k h
        exact hmFresh (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      apply ih (r ++ [m]) (by simp) (by rw [hLastAppend]; omega)
      rw [hSet, hLastAppend, Finset.filter_insert, Finset.filter_insert]
      rw [Nat.add_mod] at hsum
      by_cases he : m % 2 = 0
      · have ho : m % 2 ≠ 1 := by omega
        have hLastOdd : r.getLast! % 2 ≠ 0 := by omega
        rw [if_neg hLastOdd] at hBalance
        simp only [he, Nat.zero_ne_one, if_true, if_false, Finset.card_insert_of_notMem (hFresh _)]
        omega
      · have ho : m % 2 = 1 := by omega
        have hLastEven : r.getLast! % 2 = 0 := by omega
        rw [if_pos hLastEven] at hBalance
        simp only [ho, Nat.one_ne_zero, if_true, if_false, Finset.card_insert_of_notMem (hFresh _)]
        omega

theorem row_parity_balance {n : ℕ} (hn : 1 ≤ n) (he : n % 2 = 0) :
    ((row n).toFinset.filter (fun x => x % 2 = 0)).card =
      ((row n).toFinset.filter (fun x => x % 2 = 1)).card +
        (if (row n).getLast! % 2 = 0 then 1 else 0) := by
  unfold row
  apply build_parity_balance
  · simp
  · change 0 < n
    omega
  · simp [Finset.filter_singleton, he]

lemma zigzag_best_top {m p x y : ℕ}
    (hp : p.Prime) (hmax : ∀ s < 2*m, s.Prime → s ≤ p)
    (hx : x ≤ m) (hxy : x+y = p) :
    (y + x).Prime ∧ ∀ z, z < m → (z+x).Prime → z ≤ y := by
  constructor
  · rwa [Nat.add_comm, hxy]
  · intro z hz hzp
    have := hmax (z+x) (by omega) hzp
    omega

lemma zigzag_best_second {m p q x y : ℕ} {r : List ℕ}
    (hq : q.Prime) (hmax : ∀ s < 2*m, s.Prime → s ≤ p)
    (hsecond : ∀ s < p, s.Prime → s ≤ q)
    (hx : x ≤ m) (hxy : x+y = q) (hused : p-x ∈ r) :
    (y + x).Prime ∧ ∀ z, z < m → z ∉ r → (z+x).Prime → z ≤ y := by
  constructor
  · rwa [Nat.add_comm, hxy]
  · intro z hz hnew hzp
    have hle := hmax (z+x) (by omega) hzp
    have hlt : z+x < p := by
      by_contra h
      have he : z = p-x := by omega
      exact hnew (he.symm ▸ hused)
    have := hsecond (z+x) hlt hzp
    omega

lemma mem_zigzagPrefix {m a d k x : ℕ} :
    x ∈ ((List.range k).flatMap (fun i => [m-i*d, a+i*d])) ↔ ∃ i < k, x = m-i*d ∨ x = a+i*d := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]

lemma zigzag_pair_fresh {m a d k : ℕ}
    (hd : 0 < d) (he : m % 2 = 0) (ha : a % 2 = 1)
    (hdEven : d % 2 = 0) (hk : k*d < m) :
    m-k*d ∉ ((List.range k).flatMap (fun i => [m-i*d, a+i*d])) ∧
      a+k*d ∉ ((List.range k).flatMap (fun i => [m-i*d, a+i*d])) ++ [m-k*d] := by
  have hprod (i : ℕ) : (i*d) % 2 = 0 := by simp [Nat.mul_mod, hdEven]
  have hpar (i : ℕ) (hi : i ≤ k) :
      (m-i*d) % 2 = 0 ∧ (a+i*d) % 2 = 1 := by
    have hib := Nat.mul_le_mul_right d hi
    have := hprod i
    omega
  have hi_lt (i : ℕ) (hi : i < k) : i*d < k*d :=
    Nat.mul_lt_mul_of_pos_right hi hd
  have hpk := hpar k (by omega)
  constructor
  · intro hh
    obtain ⟨i, hi, hh⟩ := mem_zigzagPrefix.mp hh
    have := hi_lt i hi
    have := hpar i (by omega)
    rcases hh with hh | hh <;> omega
  · intro hh
    rw [List.mem_append] at hh
    rcases hh with hh | hh
    · obtain ⟨i, hi, hh⟩ := mem_zigzagPrefix.mp hh
      have := hi_lt i hi
      have := hpar i (by omega)
      rcases hh with hh | hh <;> omega
    · simp only [List.mem_singleton] at hh
      omega

lemma zigzag_steps {m p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q)
    (hmp : m < p) (hp2m : p < 2*m) (hqp : q < p)
    (he : m % 2 = 0)
    (hmax : ∀ s < 2*m, s.Prime → s ≤ p)
    (hsecond : ∀ s < p, s.Prime → s ≤ q) :
    let a := p-m
    let d := p-q
    let r := ((List.range k).flatMap (fun i => [m-i*d, a+i*d])) ++ [m-k*d]
    (k*d ≤ m-a → next m r = some (a+k*d)) ∧
    ((k+1)*d ≤ m-a →
      next m (((List.range (k+1)).flatMap (fun i => [m-i*d, a+i*d]))) = some (m-(k+1)*d)) := by
  dsimp only
  let a := p-m
  let d := p-q
  have hpOdd : p % 2 = 1 := by obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega); omega
  have hqOdd : q % 2 = 1 := by obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega); omega
  have ha : a % 2 = 1 := by dsimp [a]; omega
  have hdEven : d % 2 = 0 := by dsimp [d]; omega
  have haPos : 0 < a := by dsimp [a]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have hmStart : ∀ {i : ℕ}, 0 < i → m ∈ ((List.range i).flatMap (fun i => [m-i*d, a+i*d])) := by
    intro i hi
    exact mem_zigzagPrefix.mpr ⟨0, hi, Or.inl (by simp)⟩
  change (k*d ≤ m-a → next m (((List.range k).flatMap (fun i => [m-i*d, a+i*d])) ++ [m-k*d]) = some (a+k*d)) ∧
    ((k+1)*d ≤ m-a → next m (((List.range (k+1)).flatMap (fun i => [m-i*d, a+i*d]))) = some (m-(k+1)*d))
  constructor
  · intro hk
    have hpa : m+a = p := by dsimp [a]; omega
    have hm : m ∈ ((List.range k).flatMap (fun i => [m-i*d, a+i*d])) ++ [m-k*d] := by
      by_cases h : k = 0
      · simp [h]
      · exact List.mem_append_left _ (hmStart (by omega))
    have hf := (zigzag_pair_fresh hd he ha hdEven (k := k) (by omega)).2
    have hpaMod : (a+k*d) % 2 = 1 := by
      have : (k*d) % 2 = 0 := by simp [Nat.mul_mod, hdEven]
      omega
    have hbest := zigzag_best_top hp hmax
      (x := m-k*d) (y := a+k*d) (by omega) (by omega)
    apply next_of_best hm rfl
    · simpa only [Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset] using
        (show (1 ≤ a+k*d ∧ a+k*d ≤ m) ∧ a+k*d ∉ ((List.range k).flatMap (fun i => [m-i*d, a+i*d])) ++ [m-k*d] from
          ⟨⟨by omega, by omega⟩, hf⟩)
    · simpa using hbest.1
    · intro z hz hprime
      simp only [Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset] at hz
      have hne : z ≠ m := by rintro rfl; exact hz.2 hm
      exact hbest.2 z (by omega) (by simpa using hprime)
  · intro hk
    have hk' : (k+1)*d = k*d+d := by rw [Nat.add_mul, Nat.one_mul]
    have hpa : m+a = p := by dsimp [a]; omega
    have hdq : q+d = p := by dsimp [d]; omega
    have hm : m ∈ ((List.range (k+1)).flatMap (fun i => [m-i*d, a+i*d])) := hmStart (by omega)
    have hf := (zigzag_pair_fresh hd he ha hdEven (k := k+1) (by omega)).1
    have hused : p-(a+k*d) ∈ ((List.range (k+1)).flatMap (fun i => [m-i*d, a+i*d])) :=
      mem_zigzagPrefix.mpr ⟨k, by omega, Or.inl (by omega)⟩
    have hbest := zigzag_best_second hq hmax hsecond
      (x := a+k*d) (y := m-(k+1)*d) (by omega) (by omega) hused
    have hlast : (((List.range (k+1)).flatMap (fun i => [m-i*d, a+i*d]))).getLast! = a+k*d := by simp [List.range_succ]
    apply next_of_best hm rfl
    · simpa only [Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset] using
        (show (1 ≤ m-(k+1)*d ∧ m-(k+1)*d ≤ m) ∧ m-(k+1)*d ∉ ((List.range (k+1)).flatMap (fun i => [m-i*d, a+i*d])) from
          ⟨⟨by omega, by omega⟩, hf⟩)
    · rw [hlast]
      exact hbest.1
    · intro z hz hprime
      simp only [Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset] at hz
      have hne : z ≠ m := by rintro rfl; exact hz.2 hm
      exact hbest.2 z (by omega) hz.2 (hlast ▸ hprime)

lemma zigzag_survivors {m a d k x : ℕ} :
    x ∈ Finset.Icc 1 m \ (((List.range k).flatMap (fun i => [m-i*d, a+i*d]))).toFinset ↔
      1 ≤ x ∧ x ≤ m ∧ ∀ i < k, x ≠ m-i*d ∧ x ≠ a+i*d := by
  simp only [Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset, mem_zigzagPrefix]
  push Not
  tauto

lemma zigzag_build {m p q k fuel : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q)
    (hmp : m < p) (hp2m : p < 2*m) (hqp : q < p)
    (he : m % 2 = 0)
    (hmax : ∀ s < 2*m, s.Prime → s ≤ p)
    (hsecond : ∀ s < p, s.Prime → s ≤ q)
    (hk : k*(p-q) ≤ m-(p-m)) :
    build m (fuel+2*k+1) [m] =
      build m fuel (((List.range (k+1)).flatMap (fun i => [m-i*(p-q), (p-m)+i*(p-q)]))) := by
  let a := p-m
  let d := p-q
  have hs (j : ℕ) := zigzag_steps (k := j) hp hq hq2 hmp hp2m hqp he hmax hsecond
  induction k generalizing fuel with
  | zero =>
    have h := (hs 0).1 (by simp)
    simp only [zero_mul, Nat.sub_zero, Nat.add_zero, List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h ⊢
    rw [build, h]
    rfl
  | succ k ih =>
    have hmul : (k+1)*d = k*d+d := by rw [Nat.add_mul, Nat.one_mul]
    have hk' : k*d ≤ m-a := by change (k+1)*d ≤ m-a at hk; omega
    have hf : fuel+2*(k+1)+1 = (fuel+2)+2*k+1 := by omega
    rw [hf, ih hk']
    rw [show fuel+2 = (fuel+1)+1 by omega, build, (hs k).2 hk]
    change build m (fuel+1) (((List.range (k+1)).flatMap (fun i => [m-i*d, a+i*d])) ++ [m-(k+1)*d]) = _
    have htop := (hs (k+1)).1 hk
    rw [build, htop]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.singleton_append, a, d]

/-- The two largest primes determine every pair of the initial arithmetic zigzag. -/
lemma row_zigzag {m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq2 : 2 < q)
    (hmp : m < p) (hp2m : p < 2*m) (hqp : q < p)
    (he : m % 2 = 0)
    (hmax : ∀ s < 2*m, s.Prime → s ≤ p)
    (hsecond : ∀ s < p, s.Prime → s ≤ q) :
    let a := p-m
    let d := p-q
    let k := (m-a)/d
    row m = build m (m-(2*k+1)) (((List.range (k+1)).flatMap (fun i => [m-i*d, a+i*d]))) := by
  intro a d k
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hqOdd := hq.odd_of_ne_two (by omega)
  obtain ⟨i, hi⟩ := hpOdd
  obtain ⟨j, hj⟩ := hqOdd
  have hd : 2 ≤ d := by dsimp [d]; omega
  have ha : 0 < a := by dsimp [a]; omega
  have hk : k*d ≤ m-a := Nat.div_mul_le_self _ _
  have hlow := Nat.mul_le_mul_left k hd
  have hbudget : m-(2*k+1)+2*k+1 = m := by omega
  unfold row
  calc
    build m m [m] = build m (m-(2*k+1)+2*k+1) [m] :=
      congrArg (fun n => build m n [m]) hbudget.symm
    _ = _ := zigzag_build hp hq hq2 hmp hp2m hqp he hmax hsecond hk

/-- The first exit from the top interval is forced, including the stopping case. -/
lemma zigzag_exit {m p q : ℕ}
    (hq : q.Prime) (hmp : m < p) (hp2m : p < 2*m) (hqp : q < p)
    (hmax : ∀ s < 2*m, s.Prime → s ≤ p)
    (hsecond : ∀ s < p, s.Prime → s ≤ q) :
    let a := p-m
    let d := p-q
    let k := (m-a)/d
    let x := a+k*d
    let r := (List.range (k+1)).flatMap (fun i => [m-i*d, a+i*d])
    q-x < a ∧ next m r = if x < q then some (q-x) else none := by
  intro a d k x r
  have ha : 0 < a := by dsimp [a]; omega
  have hpa : m+a = p := by dsimp [a]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have hpd : q+d = p := by dsimp [d]; omega
  have hk : k*d ≤ m-a := Nat.div_mul_le_self _ _
  have hrem : (m-a) % d < d := Nat.mod_lt _ hd
  have hsplit : (m-a) % d + k*d = m-a := by
    dsimp [k]
    simpa [Nat.mul_comm] using Nat.mod_add_div (m-a) d
  have hx : x = a+k*d := rfl
  have hxm : x ≤ m := by omega
  have hy : q-x < a := by omega
  have hm : m ∈ r := mem_zigzagPrefix.mpr ⟨0, Nat.zero_lt_succ _, Or.inl (by simp)⟩
  have hused : p-x ∈ r := mem_zigzagPrefix.mpr ⟨k, by omega, Or.inl (by omega)⟩
  have hlast : r.getLast! = x := by dsimp [r, x]; simp [List.range_succ]
  have hf : q-x ∉ r := by
    intro hmem
    obtain ⟨i, hi, hval⟩ := mem_zigzagPrefix.mp (show q-x ∈ ((List.range (k+1)).flatMap (fun i => [m-i*d, a+i*d])) from hmem)
    have hmul := Nat.mul_le_mul_right d (show i ≤ k by omega)
    rcases hval with hval | hval <;> omega
  refine ⟨hy, ?_⟩
  by_cases hxq : x < q
  · rw [if_pos hxq]
    have hb := zigzag_best_second hq hmax hsecond (x := x) (y := q-x)
      hxm (by omega) hused
    apply next_of_best hm rfl
    · simp only [Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset]
      exact ⟨⟨by omega, by omega⟩, hf⟩
    · rw [hlast]
      exact hb.1
    · intro z hz hzprime
      simp only [Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset] at hz
      have hne : z ≠ m := by rintro rfl; exact hz.2 hm
      exact hb.2 z (by omega) hz.2 (hlast ▸ hzprime)
  · rw [if_neg hxq]
    unfold next
    have hnil : ((List.range m).reverse.filter fun z =>
        decide (1 ≤ z ∧ z ∉ r ∧ (z + r.getLast!).Prime)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      simp only [List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq,
        hlast] at hz
      obtain ⟨hzlt, hzpos, hnew, hprime⟩ := hz
      have hle := hmax (z+x) (by omega) hprime
      have hlt : z+x < p := by
        by_contra h
        have he : z = p-x := by omega
        exact hnew (he.symm ▸ hused)
      have := hsecond (z+x) hlt hprime
      omega
    rw [hnil]
    rfl

end OMA.R_oeis_a088643_R1_H1_R2
