import OMAStatements.S_oeis_a214980

/-!
# Kimberling's cumulative Lucas and Fibonacci digit counts

Clark Kimberling asked whether the total number of Zeckendorf summands over 1
through n always equals or exceeds the number of greedy Lucas summands, and
whether equality occurs infinitely often. Both assertions hold. Equality
occurs at L(k)−1 for every k≥2.

Let F(j) now denote the word of Fibonacci digit counts for inputs strictly below
the j-th Fibonacci number. Write +w for the word formed by raising every
entry of w by one. The greedy rule gives F(j+2)=F(j+1) ++ (+F(j)).
Compare words of equal length and total by comparing every prefix sum.
Moving +w before a copy of w raises every prefix sum. Induction using
the word recurrence then shows that moving +F(j) before F(j+1) raises all
prefix sums, and so does moving F(j+1) before F(j).

The Fibonacci digit word below L(j+2) is Z(j)=F(j+3) ++ (+F(j+1)).
The Lucas digit word U(j) below the same bound satisfies
U(j+2)=U(j+1) ++ (+U(j)). The interchange inequalities show that
Z(j+2) dominates Z(j+1) ++ (+Z(j)). The first two blocks agree.
Induction yields domination on every Lucas block, with equality at its
end. The blocks have unbounded lengths, yielding both claims.

Sources: Clark Kimberling, Lucas Representations of Positive Integers,
Journal of Integer Sequences 23 (2020), article 20.9.5, section 6.
https://cs.uwaterloo.ca/journals/JIS/VOL23/Kimberling/kimber12.html
https://oeis.org/A214979 and https://oeis.org/A214980.
The A214979 registry translation was submitted by romechenko.
The A214980 translation credits Sudharsan Rajendiran.
-/

namespace KimberlingOrdered

/-- The Lucas numbers with their ordinary indices. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- Greedy summand count for a list of distinct weights in descending order. -/
def greedyCount (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest =>
    if a ≤ n then 1 + greedyCount (n - a) rest else greedyCount n rest

/-- A prefix of the Lucas numbers large enough to represent `n`, ordered
by decreasing value. The initial Lucas values 2 and 1 are in this order. -/
def lucasWeights (n : ℕ) : List ℕ :=
  ((List.range n).map (fun i => lucas (i + 2))).reverse ++ [2, 1]

def lucasTotal (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), greedyCount k (lucasWeights k)

def fibonacciTotal (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.zeckendorf k).length

end KimberlingOrdered

namespace Conjectures.KimberlingDigitTotals

open KimberlingOrdered

abbrev Word := List ℕ
def bump (a : Word) : Word := a.map (· + 1)

/-- Prefix domination with the same length and the same total. -/
structure Dominates (a b : Word) : Prop where
  len : a.length = b.length
  total : a.sum = b.sum
  pref : ∀ k, (b.take k).sum ≤ (a.take k).sum

theorem Dominates.refl (x : Word) : Dominates x x := ⟨rfl,rfl,fun _ => le_rfl⟩
theorem Dominates.trans {a b c : Word} (h : Dominates a b) (j : Dominates b c) :
    Dominates a c := ⟨h.len.trans j.len, h.total.trans j.total, fun k => (j.pref k).trans (h.pref k)⟩

theorem Dominates.append {a b c d : Word} (h : Dominates a b) (j : Dominates c d) :
    Dominates (a++c) (b++d) := by
  constructor
  · simp [h.len,j.len]
  · simp [h.total,j.total]
  · intro k
    simp only [List.take_append, List.sum_append, ← h.len]
    exact Nat.add_le_add (h.pref k) (j.pref _)

theorem bump_sum (a : Word) : (bump a).sum = a.sum + a.length := by
  induction a with
  | nil => rfl
  | cons a t ih =>
    change a+1+(bump t).sum = a+t.sum+(t.length+1)
    omega

theorem bump_append (a b : Word) : bump (a++b) = bump a ++ bump b := List.map_append
theorem bump_take (a : Word) (k : ℕ) : (bump a).take k = bump (a.take k) := by simp [bump, List.map_take]
theorem Dominates.bumped {a b : Word} (h : Dominates a b) : Dominates (bump a) (bump b) := by
  constructor
  · simpa [bump] using h.len
  · rw [bump_sum, bump_sum, h.total, h.len]
  · intro k
    rw [bump_take,bump_take,bump_sum,bump_sum]
    simp only [List.length_take, ← h.len]
    exact Nat.add_le_add_right (h.pref k) _

/-- Moving a common +1 from the second copy of a word to the first raises its prefix sums. -/
theorem swap_copy (a : Word) : Dominates (bump a ++ a) (a ++ bump a) := by
  constructor
  · simp [bump]
  · simp [bump_sum]; omega
  · intro k
    simp only [List.take_append, List.sum_append, bump_take, bump_sum, List.length_take]
    have hl : (bump a).length = a.length := by simp [bump]
    rw [hl]
    omega

def fibWord : ℕ → Word
  | 0 => []
  | 1 => [0]
  | k+2 => fibWord (k+1) ++ bump (fibWord k)

theorem rotations (j : ℕ) :
    Dominates (bump (fibWord j) ++ fibWord (j+1)) (fibWord (j+1) ++ bump (fibWord j)) ∧
    Dominates (fibWord (j+1) ++ fibWord j) (fibWord j ++ fibWord (j+1)) := by
  induction j with
  | zero => simpa [fibWord,bump] using And.intro (Dominates.refl [0]) (Dominates.refl [0])
  | succ j ih =>
    let a := fibWord (j+1)
    let b := bump (fibWord j)
    change Dominates (bump a ++ (a++b)) ((a++b) ++ bump a) ∧ Dominates ((a++b)++a) (a++(a++b))
    constructor
    · have h1 := (swap_copy a).append (Dominates.refl b)
      have h2 := (Dominates.refl a).append ih.2.bumped
      simp only [bump_append] at h2
      exact (by simpa only [List.append_assoc] using h1 : Dominates (bump a ++ (a++b)) (a++(bump a++b))).trans
        (by simpa only [List.append_assoc] using h2)
    · simpa only [List.append_assoc] using (Dominates.refl a).append ih.1

/-- The Zeckendorf digit-count word on an interval of Lucas length. -/
def zBlock (j : ℕ) : Word := fibWord (j+3) ++ bump (fibWord (j+1))

theorem zBlock_step (j : ℕ) :
    Dominates (zBlock (j+2)) (zBlock (j+1) ++ bump (zBlock j)) := by
  let a := fibWord (j+2)
  let b := bump (fibWord (j+1))
  have h1 := (rotations (j+1)).1.append (Dominates.refl b)
  have h2 : Dominates (b ++ (a++b)) ((a++b) ++ b) := by simpa [List.append_assoc,a,b] using h1
  have h3 := (Dominates.refl (zBlock (j+1))).append h2.bumped
  simpa only [zBlock, fibWord, bump_append, List.append_assoc, a,b] using h3

open KimberlingOrdered
def digitPrefix (d : ℕ → ℕ) (n : ℕ) : Word := (List.range n).map d
def zd (k : ℕ) : ℕ := k.zeckendorf.length
def ld (k : ℕ) : ℕ := greedyCount k (lucasWeights k)

theorem split_prefix (d : ℕ → ℕ) (a b : ℕ) (h : ∀ r < b, d (a+r) = d r+1) :
    digitPrefix d (a+b) = digitPrefix d a ++ bump (digitPrefix d b) := by
  simp only [digitPrefix, List.range_add, List.map_append, List.map_map, bump]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact h x (List.mem_range.mp hx)

theorem zd_shift (j r : ℕ) (hr : r < Nat.fib j) :
    zd (Nat.fib (j+1) + r) = zd r + 1 := by
  have hp := Nat.fib_pos.mpr (show 0 < j+1 by omega)
  have h₁ : j+1 ≤ Nat.greatestFib (Nat.fib (j+1) + r) :=
    Nat.le_greatestFib.mpr (by omega)
  have h₂ : Nat.greatestFib (Nat.fib (j+1) + r) < j+2 :=
    Nat.greatestFib_lt.mpr (by rw [Nat.fib_add_two]; omega)
  have hg : Nat.greatestFib (Nat.fib (j+1)+r) = j+1 := by omega
  unfold zd
  rw [Nat.zeckendorf_of_pos (by omega : 0 < Nat.fib (j+1)+r), hg, Nat.add_sub_cancel_left]
  rfl

theorem fib_prefix (j : ℕ) : digitPrefix zd (Nat.fib j) = fibWord j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [digitPrefix, zd, fibWord, List.range_succ]
  | more j h0 h1 =>
    rw [Nat.fib_add_two, Nat.add_comm (Nat.fib j), split_prefix _ _ _ (zd_shift j), h0,h1,fibWord]

theorem lucas_pos (j : ℕ) : 0 < lucas j := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j h0 h1 => rw [lucas]; omega

theorem lucas_lb (j : ℕ) : j+2 ≤ lucas (j+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    change j+1+2 ≤ lucas (j+2) + lucas (j+1)
    have := lucas_pos (j+1)
    omega

theorem lucas_mono : Monotone (fun j => lucas (j+1)) := by
  apply monotone_nat_of_le_succ
  intro j
  change lucas (j+1) ≤ lucas (j+1)+lucas j
  omega

theorem weights_succ (j : ℕ) : lucasWeights (j+1) = lucas (j+2) :: lucasWeights j := by
  simp [lucasWeights, List.range_succ]

theorem skip_weights (r a b : ℕ) (hab : a ≤ b) (hr : r < lucas (a+2)) :
    greedyCount r (lucasWeights b) = greedyCount r (lucasWeights a) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b h ih =>
    have h' : lucas (a+2) ≤ lucas (b+2) := lucas_mono (show a+1 ≤ b+1 by omega)
    rw [weights_succ, greedyCount, if_neg (by omega), ih]

theorem ld_cut (r j : ℕ) (hr : r < lucas (j+2)) :
    ld r = greedyCount r (lucasWeights j) := by
  by_cases h : j ≤ r
  · exact skip_weights r j r h hr
  · exact (skip_weights r r j (by omega) (by have := lucas_lb r; omega)).symm

theorem ld_shift (j r : ℕ) (hr : r < lucas (j+1)) :
    ld (lucas (j+2)+r) = ld r+1 := by
  have h₁ : lucas (j+2)+r < lucas (j+1+2) := by change _ < lucas (j+2)+lucas (j+1); omega
  have h₂ : r < lucas (j+2) := by change r < lucas (j+1) + lucas j; omega
  rw [ld_cut _ (j+1) h₁, weights_succ, greedyCount, if_pos (by omega),
    Nat.add_sub_cancel_left, ← ld_cut _ _ h₂, Nat.add_comm]

def lBlock (j : ℕ) := digitPrefix ld (lucas (j+2))

theorem lBlock_step (j : ℕ) : lBlock (j+2) = lBlock (j+1) ++ bump (lBlock j) := by
  exact split_prefix ld (lucas (j+3)) (lucas (j+2)) (ld_shift (j+1))

theorem lucas_fib (j : ℕ) : lucas (j+2) = Nat.fib (j+3) + Nat.fib (j+1) := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j h0 h1 =>
    change lucas (j+3)+lucas (j+2) = _
    rw [h0,h1]
    change Nat.fib (j+4)+Nat.fib (j+2)+(Nat.fib (j+3)+Nat.fib (j+1)) =
      Nat.fib (j+5) + Nat.fib (j+3)
    have h₃ : Nat.fib (j+5) = Nat.fib (j+3)+Nat.fib (j+4) := Nat.fib_add_two
    have h₄ : Nat.fib (j+3) = Nat.fib (j+1)+Nat.fib (j+2) := Nat.fib_add_two
    omega

theorem zBlock_eq (j : ℕ) : digitPrefix zd (lucas (j+2)) = zBlock j := by
  rw [lucas_fib]
  have h (r : ℕ) (hr : r < Nat.fib (j+1)) : zd (Nat.fib (j+3)+r) = zd r + 1 := by
    exact zd_shift (j+2) r (hr.trans_le (Nat.fib_mono (by omega)))
  rw [split_prefix _ _ _ h, fib_prefix, fib_prefix, zBlock]

open KimberlingOrdered

theorem block_dom (j : ℕ) : Dominates (zBlock j) (lBlock j) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    have hz : zBlock 0 = [0,1,1] := by decide
    have hl : lBlock 0 = [0,1,1] := by decide
    rw [hz,hl]; exact Dominates.refl _
  | one =>
    have hz : zBlock 1 = [0,1,1,1] := by decide
    have hl : lBlock 1 = [0,1,1,1] := by decide
    rw [hz,hl]; exact Dominates.refl _
  | more j h0 h1 =>
    rw [lBlock_step]
    exact (zBlock_step j).trans (h1.append h0.bumped)

theorem prefix_sum (d : ℕ → ℕ) (n : ℕ) :
    (digitPrefix d n).sum = ∑ i ∈ Finset.range n, d i := by
  induction n with
  | zero => simp [digitPrefix]
  | succ n ih => simpa [digitPrefix, List.range_succ, Finset.sum_range_succ] using ih


theorem tie_at_lucas (j : ℕ) :
    lucasTotal (lucas (j+2)-1) = fibonacciTotal (lucas (j+2)-1) := by
  have h := (block_dom j).total
  rw [← zBlock_eq, lBlock, prefix_sum, prefix_sum] at h
  have ht : lucas (j+2)-1+1 = lucas (j+2) := by have := lucas_pos (j+2); omega
  simpa only [lucasTotal,fibonacciTotal,ht,ld,zd] using h.symm


open KimberlingOrdered OMA.S_oeis_a214980

private theorem luc_eq (k : ℕ) : luc k = lucas k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k h0 h1 => rw [luc,lucas,h0,h1]

private theorem largest_block (j m : ℕ) (h₁ : lucas (j+2) ≤ m) (h₂ : m < lucas (j+3)) :
    largestLucas m = lucas (j+2) := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨h₁,fun _ => ⟨j+2,lucas_lb _, luc_eq _⟩,?_⟩
  intro x hgt hx hex
  obtain ⟨k,_,rfl⟩ := hex
  rw [luc_eq] at hgt hx
  cases k with
  | zero => have := lucas_lb j; change _ < 2 at hgt; omega
  | succ k =>
    have hm := lucas_mono (show j+2 ≤ k by
      by_contra! hh
      have := lucas_mono (show k ≤ j+1 by omega)
      change lucas (k+1) ≤ lucas (j+2) at this
      omega)
    change lucas (j+3) ≤ lucas (k+1) at hm
    omega

private theorem lucas_cover {m : ℕ} (h : 3 ≤ m) :
    ∃ j, lucas (j+2) ≤ m ∧ m < lucas (j+3) := by
  let j := Nat.findGreatest (fun k => lucas (k+2) ≤ m) m
  have h0 : lucas (0+2) ≤ m := h
  have ha : lucas (j+2) ≤ m := Nat.findGreatest_spec (P := fun k => lucas (k+2) ≤ m) (Nat.zero_le m) h0
  refine ⟨j, ha, ?_⟩
  by_contra! hn
  have hb : j+3 ≤ lucas (j+3) := lucas_lb (j+1)
  have hc : j+1 ≤ j := Nat.le_findGreatest (by omega : j+1 ≤ m) hn
  omega

theorem terms_eq (m fuel : ℕ) (hf : m ≤ fuel) : lucasTerms fuel m = ld m := by
  induction m using Nat.strong_induction_on generalizing fuel with
  | h m ih =>
    rcases fuel with _ | f
    · obtain rfl : m = 0 := by omega
      rfl
    · by_cases hz : m = 0
      · subst m; rfl
      · rw [lucasTerms, if_neg hz]
        by_cases hm : m < 3
        · rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
          · have hh : largestLucas 1 = 1 := by decide
            rw [hh, ih 0 (by decide) f (by omega : 0 ≤ f)]
            decide
          · have hh : largestLucas 2 = 2 := by decide
            rw [hh, ih 0 (by decide) f (by omega : 0 ≤ f)]
            decide
        · obtain ⟨j,hj,hj'⟩ := lucas_cover (by omega : 3 ≤ m)
          rw [largest_block _ _ hj hj']
          have hp := lucas_pos (j+2)
          rw [ih (m-lucas (j+2)) (by omega) f (by omega : m-lucas (j+2) ≤ f)]
          have hrest : m-lucas (j+2) < lucas (j+1) := by
            change m < lucas (j+2)+lucas (j+1) at hj'; omega
          have hld := ld_shift j (m-lucas (j+2)) hrest
          rw [Nat.add_sub_of_le hj] at hld
          omega

theorem sum_pos_range (d : ℕ → ℕ) (h0 : d 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, d k = ∑ k ∈ Finset.range (n+1), d k := by
  classical
  apply Finset.sum_subset_zero_on_sdiff
  · intro x hx
    have := (Finset.mem_Icc.mp hx).2
    exact Finset.mem_range.mpr (by omega)
  · intro k hk
    obtain ⟨hk,hn⟩ := Finset.mem_sdiff.mp hk
    have hle := Finset.mem_range.mp hk
    have he : k = 0 := by
      by_contra! hh
      exact hn (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    rwa [he]
  · simp

theorem tie_equiv_n (n : ℕ) : U n = lucasTotal n ∧ V n = fibonacciTotal n := by
  constructor
  · unfold U lucasTotal
    simp only [terms_eq _ _ (Nat.le_refl _)]
    exact sum_pos_range ld rfl n
  · exact sum_pos_range zd (by simp [zd]) n

theorem infinite_ties : Set.Infinite {n : ℕ | 1 ≤ n ∧ V n = U n} := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  let n := lucas (a+2)-1
  have hb := lucas_lb a
  have hu := (tie_equiv_n n).1
  have hv := (tie_equiv_n n).2
  exact ⟨n, ⟨by dsimp [n]; omega, hv.trans ((tie_at_lucas a).symm.trans hu.symm)⟩, by dsimp [n]; omega⟩

end Conjectures.KimberlingDigitTotals

theorem OMA.solution : type_of% @OMA.S_oeis_a214980.main := Conjectures.KimberlingDigitTotals.infinite_ties
