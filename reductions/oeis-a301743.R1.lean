import OMAStatements.S_oeis_a301743
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Lattice.Nat

/-!
# Admissible decimal streams and the least missing term in A301743

Credit: @qxy2003. Eric Angelini and Jean-Marc Falcoz conjectured that the
lexicographically first such sequence is a permutation of the positive integers.
The existence issue for the infimum definition was identified in the problem
discussion by @perturbedmuffin.

From any nonzero one-digit seed we construct a strictly increasing valid stream:
each adjacent sum consumes all but the last digit of the next term. Nonemptiness
and finite-prefix closure imply that the greedy stream is itself valid and begins
with 1. The remaining hypothesis asks for a future opportunity to insert a
missing value after all smaller positive integers have occurred.

Source: https://oeis.org/A301743
-/

namespace OMA.R_oeis_a301743_R1

open OMA.S_oeis_a301743

private theorem extension (x : ℕ) (hx : 0 < x % 10) : ∃ y : ℕ, (x < y ∧ 0 < y % 10 ∧ [x % 10] ++ (Nat.digits 10 y).reverse = (Nat.digits 10 (x+y)).reverse ++ [y % 10]) := by
  let r := x % 10
  let k := x+10
  let b := 10^k
  let t := 10*b*r-x-1
  let q := t/9
  let s := t%9+1
  have hr : 1 ≤ r ∧ r ≤ 9 := ⟨hx, by dsimp [r]; omega⟩
  have hb : x+10 < b := Nat.lt_pow_self (by decide : 1 < 10)
  have hl : 10*b ≤ 10*b*r := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (10*b) hr.1
  have hu : 10*b*r ≤ 10*b*9 := Nat.mul_le_mul_left _ hr.2
  have hts : 9*q+s+x = 10*b*r := by dsimp [q,s,t]; omega
  have hs : 0 < s ∧ s < 10 := by dsimp [s]; omega
  have hq : b ≤ q ∧ q < b*10 := by omega
  have hlq : (Nat.digits 10 q).length = k+1 := by
    have h1 := (Nat.lt_digits_length_iff (b:=10) (k:=k) (by decide) q).2 hq.1
    have h2 := (Nat.digits_length_le_iff (b:=10) (k:=k+1) (by decide) q).2
      (show q < 10^(k+1) by simpa only [pow_succ] using hq.2)
    omega
  let y := s+10*q
  have hymod : y%10=s := by dsimp [y]; omega
  have hxy : x+y=q+10^(Nat.digits 10 q).length*r := by
    rw [hlq,pow_succ]
    dsimp [y]
    change x+(s+10*q) = q+(b*10)*r
    rw [Nat.mul_comm b 10]
    omega
  have hcat := Nat.digits_append_digits (b:=10) (n:=q) (m:=r) (by decide)
  rw [←hxy, Nat.digits_of_lt 10 r (by omega) (by omega)] at hcat
  refine ⟨y, ?_, by simpa only [hymod] using hs.1, ?_⟩
  · dsimp [y]; omega
  · rw [hymod]
    change [r] ++ (Nat.digits 10 (s+10*q)).reverse =
      (Nat.digits 10 (x+y)).reverse ++ [s]
    rw [Nat.digits_add 10 (by decide) s q hs.2 (Or.inl (by omega)), ← hcat]
    simp

private theorem digitStr_succ (g : ℕ → ℕ) (n : ℕ) :
    digitStr g (n+1) = digitStr g n ++ (Nat.digits 10 (g n)).reverse := by
  simp [digitStr,List.range_succ]

private theorem digitStr_prefix (g : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) :
    digitStr g j <+: digitStr g k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction s with
  | zero => exact ⟨[], by simp⟩
  | succ s ih =>
    apply ih.trans
    exact ⟨_, (digitStr_succ g (j+s)).symm⟩

/-- Each nonzero one-digit seed starts a strictly increasing infinite sequence
whose decimal stream agrees with the stream of adjacent sums. -/
theorem exists_strictMono_valid_from_digit (d : ℕ) (hd : 0 < d) (hd10 : d < 10) :
    ∃ f : ℕ → ℕ, f 0 = d ∧ StrictMono f ∧ Valid f := by
  classical
  let next (x : {x : ℕ // 0 < x%10}) : {x : ℕ // 0 < x%10} :=
    ⟨(extension x.val x.property).choose, (extension x.val x.property).choose_spec.2.1⟩
  let seq (n : ℕ) : {x : ℕ // 0 < x%10} :=
    Nat.rec ⟨d, by simpa only [Nat.mod_eq_of_lt hd10] using hd⟩ (fun _ x => next x) n
  let f (n : ℕ) := (seq n).val
  let g (n : ℕ) := f n+f (n+1)
  have hstep (n : ℕ) : ((f n) < (f (n+1)) ∧ 0 < (f (n+1)) % 10 ∧ [(f n) % 10] ++ (Nat.digits 10 (f (n+1))).reverse = (Nat.digits 10 ((f n)+(f (n+1)))).reverse ++ [(f (n+1)) % 10]) :=
    (extension (seq n).val (seq n).property).choose_spec
  have hmono : StrictMono f := strictMono_nat_of_lt_succ (fun n => (hstep n).1)
  have hsync (n : ℕ) :
      digitStr f (n+1) = digitStr g n ++ [f n % 10] := by
    induction n with
    | zero =>
      rw [digitStr_succ]
      change [] ++ (Nat.digits 10 d).reverse = [] ++ [d % 10]
      simp [Nat.digits_of_lt 10 d hd.ne' hd10, Nat.mod_eq_of_lt hd10]
    | succ n ih =>
      rw [digitStr_succ f (n+1), ih, digitStr_succ g n]
      simpa only [List.append_assoc] using congrArg (fun w => digitStr g n ++ w) (hstep n).2.2
  refine ⟨f,rfl,hmono,?_,hmono.injective,?_⟩
  · intro i
    have hi := (seq i).property
    change 0 < (f i % 10) at hi
    have he := Nat.mod_le (f i) 10
    omega
  · intro N M
    have hA := digitStr_prefix f (Nat.le_max_left N (M+1))
    have hB : digitStr g M <+: digitStr f (M+1) := ⟨_,(hsync M).symm⟩
    exact List.prefix_or_prefix_of_prefix hA
      (hB.trans (digitStr_prefix f (Nat.le_max_right N (M+1))))


theorem prefix_extendible {a : ℕ → ℕ} (hex : ∃ f, Valid f) (ha : IsLexEarliest a)
    (n : ℕ) : ∃ f, Valid f ∧ ∀ i < n, f i = a i := by
  induction n with
  | zero =>
    obtain ⟨f, hf⟩ := hex
    exact ⟨f, hf, by omega⟩
  | succ n ih =>
    obtain ⟨g, hg, hag⟩ := ih
    let S : Set ℕ := {v | ∃ f, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}
    have hS : S.Nonempty := ⟨g n, g, hg, hag, rfl⟩
    obtain ⟨f, hf, haf, hlast⟩ := Nat.sInf_mem hS
    refine ⟨f, hf, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hj | rfl
    · exact haf i hj
    · exact hlast.trans (ha _).symm

theorem digitStr_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    digitStr f n = digitStr g n := by
  apply List.flatMap_congr
  intro i hi
  rw [h i (List.mem_range.mp hi)]

theorem valid_of_lex {a : ℕ → ℕ} (hex : ∃ f, Valid f) (ha : IsLexEarliest a) : Valid a := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨f, hf, ha'⟩ := prefix_extendible hex ha (i+1)
    rw [← ha' i (by omega)]
    exact hf.1 i
  · intro i j h
    obtain ⟨f, hf, ha'⟩ := prefix_extendible hex ha (max i j + 1)
    apply hf.2.1
    rwa [ha' i (by omega), ha' j (by omega)]
  · intro n m
    obtain ⟨f, hf, ha'⟩ := prefix_extendible hex ha (max n (m+1))
    have hn : digitStr f n = digitStr a n := digitStr_congr fun i hi => ha' i (by omega)
    have hm : digitStr (fun i => f i + f (i+1)) m =
        digitStr (fun i => a i + a (i+1)) m :=
      digitStr_congr fun i hi => by rw [ha' i (by omega), ha' (i+1) (by omega)]
    rw [← hn, ← hm]
    exact hf.2.2 n m


theorem valid_and_first_of_lex {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    Valid a ∧ a 0 = 1 := by
  obtain ⟨f, hfirst, _, hv⟩ := exists_strictMono_valid_from_digit 1 (by decide) (by decide)
  have hvalid := valid_of_lex ⟨f,hv⟩ ha
  have hlo := hvalid.1 0
  have hhi : a 0 ≤ 1 := by
    rw [ha 0]
    exact Nat.sInf_le ⟨f,hv,by intro i hi; omega,hfirst⟩
  exact ⟨hvalid,by omega⟩


/-- Existence prevents the infimum in the greedy rule from being taken over the empty set. -/
def H1 : Prop := ∃ f : ℕ → ℕ, Valid f

/-- Once smaller positive integers have appeared, some later greedy prefix
admits a valid continuation whose next term is the missing integer. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a → ∀ m N : ℕ, 0 < m →
    (∀ j, 0 < j → j < m → ∃ i < N, a i = j) →
    (∀ i < N, a i ≠ m) →
    ∃ n, N ≤ n ∧ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301743.main := by
  intro hex opportunity a ha
  have hv := valid_of_lex hex ha
  refine ⟨hv.2.1, hv.1, ?_⟩
  have covered (k : ℕ) : ∃ N, ∀ j, 0 < j → j ≤ k → ∃ i < N, a i = j := by
    induction k with
    | zero => exact ⟨0, by intro j hj0 hj; omega⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      have hsm (j : ℕ) (hj : 0 < j) (hjk : j < k+1) : ∃ i < N, a i = j :=
        hN j hj (by omega)
      have hnext : ∃ n, a n = k+1 := by
        by_cases found : ∃ i < N, a i = k+1
        · obtain ⟨i, _, hi⟩ := found
          exact ⟨i, hi⟩
        · have hmiss : ∀ i < N, a i ≠ k+1 := fun i hi he => found ⟨i, hi, he⟩
          obtain ⟨n, hn, f, hf, hpre, hlast⟩ :=
            opportunity a ha hv (k+1) N (by omega) hsm hmiss
          have hle : a n ≤ k+1 := by
            rw [ha n]
            exact Nat.sInf_le ⟨f, hf, hpre, hlast⟩
          refine ⟨n, ?_⟩
          by_contra hne
          obtain ⟨i, hi, he⟩ := hsm (a n) (hv.1 n) (by omega)
          have heq : i = n := hv.2.1 he
          omega
      obtain ⟨n, hn⟩ := hnext
      refine ⟨max N (n+1), ?_⟩
      intro j hj hjk
      by_cases he : j = k+1
      · exact ⟨n, lt_of_lt_of_le (by omega : n < n+1) (Nat.le_max_right _ _), hn.trans he.symm⟩
      · obtain ⟨i, hi, hij⟩ := hsm j hj (by omega)
        exact ⟨i, lt_of_lt_of_le hi (Nat.le_max_left _ _), hij⟩
  intro m hm
  obtain ⟨N, hN⟩ := covered m
  obtain ⟨i, _, hi⟩ := hN m hm (by omega)
  exact ⟨i, hi⟩

end OMA.R_oeis_a301743_R1
