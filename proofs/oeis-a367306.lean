import OMAStatements.S_oeis_a367306

/-!
Complete proof of the A367306 conjecture for every nonnegative integer.
Credit: 7fff-zip with Codex (gpt-6-astra).

Binary zero-balance numerals are ordered by a Fibonacci-weighted word rank.
Two integer registers track that rank. Their golden-ratio error gives exact
rounding bounds for every block length; these prove the source block parser
preserves the Stolarsky value. The proof identifies the sorted enumeration,
establishes both inverse permutations, and verifies Stolarsky's recurrences.

The elementary strip_encoded lemma is adapted from Cole Dexter's binary
container decoding argument in his separate A358654 proof:
https://github.com/cole-dexter/open-math-agents/blob/e9ed4504438380a58d7afd1da201d6aad260b588/proofs/oeis-a358654.lean
The weighted rank and block-rounding argument prove the distinct A367306 claim.
Independent finite checks are not premises of any theorem.
-/

noncomputable section

namespace FibonacciComplement

def lower (n : ℕ) : ℕ := ⌊Real.goldenRatio * (n : ℝ)⌋₊

def label : List Bool → ℕ
  | [] => 1
  | false :: w => lower (label w) + 1
  | true :: w => lower (label w) + label w + 1

def weight : List Bool → ℕ
  | [] => 0
  | false :: w => weight w + 1
  | true :: w => weight w + 2

theorem lower_bounds (n : ℕ) :
    (lower n : ℝ) ≤ Real.goldenRatio * n ∧
      Real.goldenRatio * n < lower n + 1 := by
  exact ⟨Nat.floor_le (mul_nonneg Real.goldenRatio_pos.le (Nat.cast_nonneg n)),
    Nat.lt_floor_add_one _⟩

theorem lower_lower_add_one (n : ℕ) : lower (lower n + 1) = lower n + n + 1 := by
  let p := Real.goldenRatio
  let a : ℝ := lower n
  let d := p * n - a
  have hp : 1 < p := Real.one_lt_goldenRatio
  have hp2 : p < 2 := Real.goldenRatio_lt_two
  have hd0 : 0 ≤ d := sub_nonneg.mpr (lower_bounds n).1
  have hd1 : d < 1 := by dsimp [d,a,p]; linarith [(lower_bounds n).2]
  have hsq : p^2 * (n : ℝ) = (p+1) * n := congrArg (· * (n : ℝ)) Real.goldenRatio_sq
  have he : p * (a+1) - (a+n+1) = (p-1)*(1-d) := by dsimp [d]; nlinarith [hsq]
  have hlo : 0 ≤ (p-1)*(1-d) := mul_nonneg (by linarith) (by linarith)
  have hhi : (p-1)*(1-d) < 1 := by
    have := mul_nonneg (show 0 ≤ p-1 by linarith) hd0
    nlinarith
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  change a+n+1 ≤ p*(a+1) ∧ p*(a+1) < a+n+1+1
  constructor <;> linarith

theorem lower_upper_add_one (n : ℕ) :
    lower (lower n + n + 1) = 2 * lower n + n + 1 := by
  let p := Real.goldenRatio
  let a : ℝ := lower n
  let d := p * n - a
  have hp : 1 < p := Real.one_lt_goldenRatio
  have hp2 : p < 2 := Real.goldenRatio_lt_two
  have hd0 : 0 ≤ d := sub_nonneg.mpr (lower_bounds n).1
  have hd1 : d < 1 := by dsimp [d,a,p]; linarith [(lower_bounds n).2]
  have hsq : p^2 * (n : ℝ) = (p+1) * n := congrArg (· * (n : ℝ)) Real.goldenRatio_sq
  have he : p * (a+n+1) - (2*a+n+1) = (p-1)+(2-p)*d := by dsimp [d]; nlinarith [hsq]
  have hlo : 0 ≤ (p-1)+(2-p)*d := by
    have := mul_nonneg (show 0 ≤ 2-p by linarith) hd0
    linarith
  have hhi : (p-1)+(2-p)*d < 1 := by
    have := mul_pos (show 0 < 2-p by linarith) (show 0 < 1-d by linarith)
    nlinarith
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  change 2*a+n+1 ≤ p*(a+n+1) ∧ p*(a+n+1) < 2*a+n+1+1
  constructor <;> linarith

theorem lower_one : lower 1 = 1 := by
  apply (Nat.floor_eq_iff (by positivity)).mpr
  norm_num only [Nat.cast_one, mul_one, one_add_one_eq_two]
  exact ⟨Real.one_lt_goldenRatio.le, Real.goldenRatio_lt_two⟩

theorem lower_two : lower 2 = 3 := by
  simpa [lower_one] using lower_lower_add_one 1

theorem lower_three : lower 3 = 4 := by
  simpa [lower_one] using lower_upper_add_one 1

theorem label_pos (w : List Bool) : 0 < label w := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [label]

theorem label_append_pair (w : List Bool) (b : Bool) :
    label (w ++ [b]) = label w + Nat.fib (weight w + if b then 3 else 2) ∧
      lower (label (w ++ [b])) + 1 = lower (label w) + 1 +
        Nat.fib (weight w + if b then 4 else 3) := by
  induction w with
  | nil => cases b <;> norm_num [label, weight, lower_one, lower_two, lower_three, Nat.fib]
  | cons c w ih =>
    have hf1 := Nat.fib_add_two (n := weight w + 2)
    have hf2 := Nat.fib_add_two (n := weight w + 3)
    have hf3 := Nat.fib_add_two (n := weight w + 4)
    cases c <;> cases b <;>
      simp only [List.cons_append, label, weight, Bool.false_eq_true, ↓reduceIte] at * <;>
      simp only [lower_lower_add_one, lower_upper_add_one] <;>
      norm_num only [Nat.add_assoc] at * <;>
      constructor <;> omega

theorem weight_append (w v : List Bool) : weight (w ++ v) = weight w + weight v := by
  induction w with
  | nil => simp [weight]
  | cons b w ih => cases b <;> simp [weight, ih] <;> omega

theorem label_bounds (w : List Bool) :
    Nat.fib (weight w + 2) ≤ label w ∧ label w < Nat.fib (weight w + 3) := by
  induction w using List.reverseRecOn with
  | nil => norm_num [weight, label, Nat.fib]
  | append_singleton w b ih =>
    have hf1 := Nat.fib_add_two (n := weight w + 1)
    have hf2 := Nat.fib_add_two (n := weight w + 2)
    have hf3 := Nat.fib_add_two (n := weight w + 3)
    have hm := Nat.fib_le_fib_succ (n := weight w + 1)
    rw [(label_append_pair w b).1, weight_append]
    cases b <;> simp [weight, Nat.add_assoc] at * <;>
      constructor <;> omega

def fibIndex (n : ℕ) : ℕ := Nat.findGreatest (fun k => Nat.fib (k+1) ≤ n) (n+2)

theorem fibIndex_of_bounds (n k : ℕ) (hk : 1 ≤ k)
    (hlo : Nat.fib (k+1) ≤ n) (hhi : n < Nat.fib (k+2)) : fibIndex n = k := by
  apply Nat.findGreatest_eq_iff.mpr
  have hbound := Nat.le_fib_add_one (k+1)
  refine ⟨by omega, fun _ => hlo, ?_⟩
  intro m hkm _ hmn
  have hm := Nat.fib_mono (show k+2 ≤ m+1 by omega)
  omega

theorem fibIndex_label (w : List Bool) : fibIndex (label w) = weight w + 1 := by
  apply fibIndex_of_bounds _ _ (by omega)
  · simpa [Nat.add_assoc] using (label_bounds w).1
  · simpa [Nat.add_assoc] using (label_bounds w).2

def code (n : ℕ) : ℕ :=
  if h : n ≤ 1 then n else
    let m := n - Nat.fib (fibIndex n)
    2 * code m + (fibIndex n - fibIndex m) % 2
termination_by n
decreasing_by
  have hi : 1 ≤ fibIndex n := by
    apply Nat.le_findGreatest (by omega)
    simpa using (show 1 ≤ n by omega)
  exact Nat.sub_lt (by omega) (Nat.fib_pos.mpr (by omega))

def pathCode (w : List Bool) : ℕ :=
  w.foldl (fun n b => 2*n + if b then 1 else 0) 1

theorem pathCode_append (w : List Bool) (b : Bool) :
    pathCode (w ++ [b]) = 2 * pathCode w + if b then 1 else 0 := by
  simp [pathCode, List.foldl_append]

theorem code_label (w : List Bool) : code (label w) = pathCode (w.map Bool.not) := by
  induction w using List.reverseRecOn with
  | nil => simp [label, code, pathCode]
  | append_singleton w b ih =>
    have hn : ¬ label (w ++ [b]) ≤ 1 := by
      have hp := label_pos w
      have hf : 0 < Nat.fib (weight w + if b then 3 else 2) := by
        rw [Nat.fib_pos]
        cases b <;> simp
      rw [(label_append_pair w b).1]
      omega
    have hindex := fibIndex_label (w ++ [b])
    rw [weight_append] at hindex
    have hrem : label (w ++ [b]) - Nat.fib (fibIndex (label (w ++ [b]))) = label w := by
      rw [hindex, (label_append_pair w b).1]
      cases b <;> simp [weight, Nat.add_assoc]
    rw [code, dif_neg hn, hrem]
    dsimp only
    rw [ih, hindex, fibIndex_label, List.map_append]
    simp only [List.map_cons, List.map_nil, pathCode_append, weight, Nat.add_assoc]
    cases b <;> norm_num [weight] <;> omega

theorem pathCode_pos (w : List Bool) : 0 < pathCode w := by
  induction w using List.reverseRecOn with
  | nil => simp [pathCode]
  | append_singleton w b ih => rw [pathCode_append]; omega

theorem pathCode_digits (w : List Bool) :
    Nat.digits 2 (pathCode w) = (w.map (fun b => if b then 1 else 0)).reverse ++ [1] := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    have hn : pathCode w ≠ 0 := Nat.ne_of_gt (pathCode_pos w)
    rw [pathCode_append, Nat.add_comm]
    rw [Nat.digits_add 2 (by decide) (if b then 1 else 0) (pathCode w)
      (by cases b <;> decide) (Or.inr hn), ih]
    cases b <;> simp

def pathWord (n : ℕ) : List Bool :=
  ((Nat.digits 2 n).reverse.drop 1).map (fun d => d == 1)

theorem pathWord_pathCode (w : List Bool) : pathWord (pathCode w) = w := by
  have hf : (fun b : Bool => ((if b then 1 else 0) : ℕ) == 1) = id := by
    funext b
    cases b <;> rfl
  simp only [pathWord, pathCode_digits, List.reverse_append, List.reverse_singleton,
    List.reverse_reverse, List.singleton_append, List.drop_succ_cons, List.drop_zero,
    List.map_map, Function.comp_def]
  rw [hf, List.map_id]

theorem pathCode_injective : Function.Injective pathCode := by
  intro w v h
  have := congrArg pathWord h
  simpa only [pathWord_pathCode] using this

theorem label_injective : Function.Injective label := by
  intro w v h
  have hc := congrArg code h
  rw [code_label, code_label] at hc
  have hm := pathCode_injective hc
  have hn := congrArg (List.map Bool.not) hm
  simpa only [List.map_map, Function.comp_def, Bool.not_not, List.map_id'] using hn

theorem fibIndex_bounds (n : ℕ) (hn : 0 < n) :
    1 ≤ fibIndex n ∧ Nat.fib (fibIndex n+1) ≤ n ∧ n < Nat.fib (fibIndex n+2) := by
  have h1 : 1 ≤ fibIndex n := by
    apply Nat.le_findGreatest (by omega)
    simpa using (show 1 ≤ n by omega)
  have hlo : Nat.fib (fibIndex n+1) ≤ n := by
    exact Nat.findGreatest_spec (P := fun k => Nat.fib (k+1) ≤ n) (m := 1)
      (by omega) (by simpa using (show 1 ≤ n by omega))
  have hk : fibIndex n ≤ n := by
    have := Nat.le_fib_add_one (fibIndex n+1)
    omega
  have hnot := (Nat.findGreatest_eq_iff.mp (rfl :
    Nat.findGreatest (fun k => Nat.fib (k+1) ≤ n) (n+2) = fibIndex n)).2.2
    (show fibIndex n < fibIndex n+1 by omega) (show fibIndex n+1 ≤ n+2 by omega)
  exact ⟨h1, hlo, by simpa only [Nat.add_assoc, Nat.reduceAdd, not_le] using hnot⟩

theorem label_surjective_pos (n : ℕ) (hn : 0 < n) : ∃ w : List Bool, label w = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hbase : n = 1
    · exact ⟨[], hbase.symm⟩
    obtain ⟨hk1,hlo,hhi⟩ := fibIndex_bounds n hn
    let k := fibIndex n
    have hk : 2 ≤ k := by
      by_contra! h
      have he : fibIndex n = 1 := by dsimp [k] at h; omega
      rw [he] at hhi
      norm_num [Nat.fib] at hhi
      omega
    have hf : Nat.fib (k+1) = Nat.fib (k-1) + Nat.fib k := by
      exact Nat.fib_add_one (n := k) (by omega)
    have hf2 := Nat.fib_add_two (n := k)
    have hkp : 0 < Nat.fib (k-1) := Nat.fib_pos.mpr (by omega)
    have hp : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
    let m := n - Nat.fib k
    have hm : 0 < m := by dsimp [m,k] at *; omega
    have hmn : m < n := Nat.sub_lt hn hp
    obtain ⟨w,hw⟩ := ih m hmn hm
    obtain ⟨hj,hjlo,hjhi⟩ := fibIndex_bounds m hm
    have hkm : fibIndex m < k := by
      by_contra! h
      have hh := Nat.fib_mono (Nat.add_le_add_right h 1)
      dsimp [m,k] at *
      omega
    have hmk : k ≤ fibIndex m + 2 := by
      by_contra! h
      have hh := Nat.fib_mono (show fibIndex m+2 ≤ k-1 by omega)
      dsimp [m,k] at *
      omega
    have hwk : fibIndex m = weight w + 1 := by rw [← hw, fibIndex_label]
    have hc : k = weight w + 2 ∨ k = weight w + 3 := by omega
    have hsum : m + Nat.fib k = n := by dsimp [m,k] at *; omega
    rcases hc with hc | hc
    · refine ⟨w ++ [false], ?_⟩
      rw [(label_append_pair w false).1, hw]
      simpa only [Bool.false_eq_true, ↓reduceIte, ← hc] using hsum
    · refine ⟨w ++ [true], ?_⟩
      rw [(label_append_pair w true).1, hw]
      simpa only [↓reduceIte, ← hc] using hsum

end FibonacciComplement

namespace StolarskyBlock

def err (s : ℕ × ℕ) : ℝ := s.2 - OMA.S_oeis_a367306.phi * s.1

def step (b : Bool) (s : ℕ × ℕ) : ℕ × ℕ :=
  if b then (s.2, s.1+s.2+1) else (s.1+s.2, s.1+2*s.2)

def zeros (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (step false)^[k] s

def Good (s : ℕ × ℕ) : Prop := 0 < s.1 ∧
  (OMA.S_oeis_a367306.phi-1)/2 < err s ∧ err s < OMA.S_oeis_a367306.phi/2

lemma phi_bounds : 3/2 < OMA.S_oeis_a367306.phi ∧ OMA.S_oeis_a367306.phi < 2 := by
  have h := Real.one_lt_goldenRatio
  have hs := Real.goldenRatio_sq
  refine ⟨?_, Real.goldenRatio_lt_two⟩
  dsimp [OMA.S_oeis_a367306.phi]
  nlinarith

lemma phi_sq : OMA.S_oeis_a367306.phi^2 = OMA.S_oeis_a367306.phi+1 := Real.goldenRatio_sq

lemma err_one (s : ℕ × ℕ) : err (step true s) = 1-(OMA.S_oeis_a367306.phi-1)*err s := by
  dsimp [step, err]
  push_cast
  have h := congrArg (fun z : ℝ => z * s.1) phi_sq
  nlinarith

lemma err_zero (s : ℕ × ℕ) : err (step false s) = (2-OMA.S_oeis_a367306.phi)*err s := by
  dsimp [step, err]
  push_cast
  have h := congrArg (fun z : ℝ => z * s.1) phi_sq
  nlinarith

lemma step_pos (b : Bool) (s : ℕ × ℕ) (hx : 0 < s.1) (he : 0 < err s) :
    0 < (step b s).1 := by
  have hp := phi_bounds
  have hy : 0 < s.2 := by
    dsimp [err] at he
    have : (0:ℝ) < s.1 := by exact_mod_cast hx
    have : 0 < (s.2 : ℝ) := by nlinarith
    exact_mod_cast this
  cases b <;> simp [step] <;> omega

lemma far_normal (s : ℕ × ℕ) (hx : 0 < s.1)
    (he0 : 0 < err s) (he1 : err s < OMA.S_oeis_a367306.phi/2) :
    OMA.S_oeis_a367306.far (s.1+1) = s.1+s.2+1 := by
  have hp := phi_bounds
  have hx' : (0:ℝ) < s.1 := by exact_mod_cast hx
  unfold OMA.S_oeis_a367306.far
  apply (Nat.floor_eq_iff (by push_cast; nlinarith)).mpr
  dsimp [err] at *
  push_cast
  constructor <;> nlinarith

lemma far_large (s : ℕ × ℕ) (hx : 0 < s.1)
    (he0 : OMA.S_oeis_a367306.phi/2 < err s) (he1 : err s < 1) :
    OMA.S_oeis_a367306.far (s.1+1) = s.1+s.2 := by
  have hp := phi_bounds
  have hx' : (0:ℝ) < s.1 := by exact_mod_cast hx
  unfold OMA.S_oeis_a367306.far
  apply (Nat.floor_eq_iff (by push_cast; nlinarith)).mpr
  dsimp [err] at *
  push_cast
  constructor <;> nlinarith

lemma near_normal (s : ℕ × ℕ)
    (he0 : OMA.S_oeis_a367306.phi-3/2 < err s) (he1 : err s < 1) :
    OMA.S_oeis_a367306.near (s.1+1) = s.2+1 := by
  have hp := phi_bounds
  unfold OMA.S_oeis_a367306.near
  apply (Nat.floor_eq_iff (by positivity [phi_bounds.1])).mpr
  dsimp [err] at *
  push_cast
  constructor <;> nlinarith

lemma near_small (s : ℕ × ℕ)
    (he0 : 0 < err s) (he1 : err s < OMA.S_oeis_a367306.phi-3/2) :
    OMA.S_oeis_a367306.near (s.1+1) = s.2+2 := by
  have hp := phi_bounds
  unfold OMA.S_oeis_a367306.near
  apply (Nat.floor_eq_iff (by positivity [phi_bounds.1])).mpr
  dsimp [err] at *
  push_cast
  constructor <;> nlinarith

lemma good_one (s : ℕ × ℕ) (h : Good s) : Good (step true s) := by
  have hp := phi_bounds
  have hs := phi_sq
  obtain ⟨hx,he0,he1⟩ := h
  have he : 0 < err s := by linarith
  refine ⟨step_pos true s hx he, ?_, ?_⟩ <;> rw [err_one] <;> nlinarith

lemma zeros_succ (k : ℕ) (s : ℕ × ℕ) :
    zeros (k+1) s = step false (zeros k s) := by
  exact Function.iterate_succ_apply' _ _ _

lemma zeros_range (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    0 < (zeros k s).1 ∧ 0 < err (zeros k s) ∧ err (zeros k s) < OMA.S_oeis_a367306.phi/2 := by
  have hp := phi_bounds
  induction k with
  | zero => simpa [zeros] using And.intro h.1 (And.intro (by linarith [h.2.1]) h.2.2)
  | succ k ih =>
    rw [zeros_succ]
    refine ⟨step_pos false _ ih.1 ih.2.1, ?_, ?_⟩ <;> rw [err_zero]
    · exact mul_pos (by linarith) ih.2.1
    · nlinarith [ih.2.2, mul_pos (show 0 < OMA.S_oeis_a367306.phi-1 by linarith) ih.2.1]

lemma zeros_one_bounds (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    0 < (step true (zeros (k+1) s)).1 ∧
    OMA.S_oeis_a367306.phi/2 < err (step true (zeros (k+1) s)) ∧
    err (step true (zeros (k+1) s)) < 1 := by
  have hp := phi_bounds
  have hs := phi_sq
  obtain ⟨hx,he0,he1⟩ := zeros_range k s h
  obtain ⟨hx',he0',he1'⟩ := zeros_range (k+1) s h
  refine ⟨step_pos true _ hx' he0', ?_, ?_⟩
  · rw [err_one, zeros_succ, err_zero]
    have hm : (OMA.S_oeis_a367306.phi-1)*(2-OMA.S_oeis_a367306.phi)*(OMA.S_oeis_a367306.phi/2-err (zeros k s)) > 0 := by
      apply mul_pos
      · exact mul_pos (by linarith) (by linarith)
      · linarith
    have hm2 := congrArg (fun z : ℝ => z * err (zeros k s)) hs
    nlinarith
  · rw [err_one]
    have := mul_pos (show 0 < OMA.S_oeis_a367306.phi-1 by linarith) he0'
    linarith

lemma zeros_lt_lower (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    err (zeros (k+1) s) < (OMA.S_oeis_a367306.phi-1)/2 := by
  have hp := phi_bounds
  have hs := phi_sq
  have he := (zeros_range k s h).2.2
  rw [zeros_succ, err_zero]
  have := mul_pos (show 0 < 2-OMA.S_oeis_a367306.phi by linarith) (show 0 < OMA.S_oeis_a367306.phi/2-err (zeros k s) by linarith)
  nlinarith

lemma zeros_small (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    err (zeros (k+2) s) < OMA.S_oeis_a367306.phi-3/2 := by
  have hp := phi_bounds
  have hs := phi_sq
  have he := zeros_lt_lower k s h
  rw [show k+2 = (k+1)+1 by omega, zeros_succ, err_zero]
  have := mul_pos (show 0 < 2-OMA.S_oeis_a367306.phi by linarith)
    (show 0 < (OMA.S_oeis_a367306.phi-1)/2-err (zeros (k+1) s) by linarith)
  nlinarith

lemma zero_above_small (s : ℕ × ℕ) (h : Good s) :
    OMA.S_oeis_a367306.phi-3/2 < err (zeros 1 s) := by
  have hp := phi_bounds
  have hs := phi_sq
  have he := h.2.1
  change OMA.S_oeis_a367306.phi-3/2 < err (step false s)
  rw [err_zero]
  have := mul_pos (show 0 < 2-OMA.S_oeis_a367306.phi by linarith)
    (show 0 < err s-(OMA.S_oeis_a367306.phi-1)/2 by linarith)
  nlinarith

lemma high_next_good (b : Bool) (s : ℕ × ℕ) (hx : 0 < s.1)
    (he0 : OMA.S_oeis_a367306.phi/2 < err s) (he1 : err s < 1) : Good (step b s) := by
  have hp := phi_bounds
  have hs := phi_sq
  have he : 0 < err s := by linarith
  refine ⟨step_pos b s hx he, ?_, ?_⟩
  · cases b
    · rw [err_zero]
      have := mul_pos (show 0 < 2-OMA.S_oeis_a367306.phi by linarith) (show 0 < err s-OMA.S_oeis_a367306.phi/2 by linarith)
      nlinarith
    · rw [err_one]
      have := mul_pos (show 0 < OMA.S_oeis_a367306.phi-1 by linarith) (show 0 < 1-err s by linarith)
      nlinarith
  · cases b
    · rw [err_zero]
      have := mul_pos (show 0 < 2-OMA.S_oeis_a367306.phi by linarith) (show 0 < 1-err s by linarith)
      nlinarith
    · rw [err_one]
      have := mul_pos (show 0 < OMA.S_oeis_a367306.phi-1 by linarith) (show 0 < err s-OMA.S_oeis_a367306.phi/2 by linarith)
      nlinarith

lemma far_iterate (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    OMA.S_oeis_a367306.far^[k] (s.1+1) = (zeros k s).1+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, zeros_succ]
    obtain ⟨hx,he0,he1⟩ := zeros_range k s h
    exact far_normal _ hx he0 he1

lemma move_one_across_zero (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    OMA.S_oeis_a367306.far ((step true (zeros (k+1) s)).1+1) =
      (step true (zeros (k+2) s)).1+1 := by
  obtain ⟨hx,he0,he1⟩ := zeros_one_bounds k s h
  rw [far_large _ hx he0 he1, show zeros (k+2) s = step false (zeros (k+1) s) from
    zeros_succ (k+1) s]
  simp [step]
  omega

lemma block_end_one (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    OMA.S_oeis_a367306.far^[k] (OMA.S_oeis_a367306.near (OMA.S_oeis_a367306.far (s.1+1))) = (step true (zeros (k+1) s)).1+1 := by
  induction k with
  | zero =>
    obtain ⟨hx,he0,he1⟩ := zeros_range 0 s h
    rw [Function.iterate_zero_apply, far_normal s h.1 he0 h.2.2]
    change OMA.S_oeis_a367306.near ((zeros 1 s).1+1) = (step true (zeros 1 s)).1+1
    have hh := (zeros_range 1 s h).2.2
    exact near_normal _ (zero_above_small s h) (by linarith [phi_bounds.2])
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact move_one_across_zero k s h

lemma block_end_zero (k : ℕ) (s : ℕ × ℕ) (h : Good s) :
    OMA.S_oeis_a367306.near (OMA.S_oeis_a367306.far^[k+2] (s.1+1)) =
      (step false (step true (zeros (k+1) s))).1+1 := by
  rw [far_iterate _ _ h]
  have he0 := (zeros_range (k+2) s h).2.1
  rw [near_small _ he0 (zeros_small k s h), show zeros (k+2) s = step false (zeros (k+1) s) from
    zeros_succ (k+1) s]
  simp [step]
  omega

def wEval (w : List Bool) (s : ℕ × ℕ) : ℕ × ℕ := w.foldl (fun s b => step b s) s

lemma sEval_cons (b : Bool) (w : List Bool) (n : ℕ) :
    OMA.S_oeis_a367306.sEval (b::w) n = OMA.S_oeis_a367306.sEval w (OMA.S_oeis_a367306.stolStep b n) := rfl

lemma sEval_append (w v : List Bool) (n : ℕ) :
    OMA.S_oeis_a367306.sEval (w++v) n = OMA.S_oeis_a367306.sEval v (OMA.S_oeis_a367306.sEval w n) := List.foldl_append

lemma sEval_zeros (k n : ℕ) : OMA.S_oeis_a367306.sEval (List.replicate k false) n = OMA.S_oeis_a367306.far^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, sEval_cons, ih]
    exact (Function.iterate_succ_apply _ _ _).symm

lemma wEval_cons (b : Bool) (w : List Bool) (s : ℕ × ℕ) :
    wEval (b::w) s = wEval w (step b s) := rfl

theorem parser_correct (w : List Bool) :
    (∀ s, Good s → OMA.S_oeis_a367306.sEval (OMA.S_oeis_a367306.moveAux 0 w) (s.1+1) = (wEval w s).1+1) ∧
    (∀ k s, Good s → OMA.S_oeis_a367306.sEval (OMA.S_oeis_a367306.moveAux (k+1) w) (s.1+1) =
      (wEval w (zeros (k+1) s)).1+1) := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    constructor
    · intro s hs
      cases w with
      | nil => simp [OMA.S_oeis_a367306.moveAux, OMA.S_oeis_a367306.sEval, wEval]
      | cons b w =>
        have hw := ih w (by exact Nat.lt_succ_self w.length)
        cases b
        · simpa only [OMA.S_oeis_a367306.moveAux, wEval_cons, zeros, Nat.zero_add, Function.iterate_one] using hw.2 0 s hs
        · rw [OMA.S_oeis_a367306.moveAux, sEval_cons]
          change OMA.S_oeis_a367306.sEval (OMA.S_oeis_a367306.moveAux 0 w) (OMA.S_oeis_a367306.near (s.1+1)) = (wEval w (step true s)).1+1
          have he0 : OMA.S_oeis_a367306.phi-3/2 < err s := by linarith [hs.2.1, phi_bounds.2]
          have he1 : err s < 1 := by linarith [hs.2.2, phi_bounds.2]
          rw [near_normal s he0 he1]
          exact hw.1 (step true s) (good_one s hs)
    · intro k s hs
      cases w with
      | nil => simpa only [OMA.S_oeis_a367306.moveAux, sEval_zeros, wEval, List.foldl_nil] using far_iterate (k+1) s hs
      | cons b w =>
        cases b
        · have hw := ih w (by exact Nat.lt_succ_self w.length)
          simpa only [OMA.S_oeis_a367306.moveAux, wEval_cons, zeros_succ] using hw.2 (k+1) s hs
        · cases w with
          | nil =>
            simpa only [OMA.S_oeis_a367306.moveAux, List.replicate_zero, List.append_nil,
              sEval_cons, sEval_zeros, OMA.S_oeis_a367306.stolStep, Bool.false_eq_true, ↓reduceIte,
              wEval, List.foldl_cons, List.foldl_nil]
              using block_end_one k s hs
          | cons c w =>
            have hw := ih w (by change w.length < w.length+2; omega)
            obtain ⟨hx,he0,he1⟩ := zeros_one_bounds k s hs
            cases c
            · simp only [OMA.S_oeis_a367306.moveAux, sEval_append, sEval_cons, sEval_zeros,
                OMA.S_oeis_a367306.stolStep, Bool.false_eq_true, ↓reduceIte, wEval_cons]
              rw [block_end_zero k s hs]
              exact hw.1 _ (high_next_good false _ hx he0 he1)
            · simp only [OMA.S_oeis_a367306.moveAux, sEval_append, sEval_cons, sEval_zeros,
                OMA.S_oeis_a367306.stolStep, Bool.false_eq_true, ↓reduceIte, wEval_cons]
              rw [block_end_one k s hs]
              have he : OMA.S_oeis_a367306.phi-3/2 < err (step true (zeros (k+1) s)) := by
                linarith [phi_bounds.2]
              rw [near_normal _ he he1]
              exact hw.1 _ (high_next_good true _ hx he0 he1)

lemma initial_good : Good (1,2) := by
  have hp := phi_bounds
  have hs := phi_sq
  refine ⟨by decide, ?_, ?_⟩ <;> norm_num [err] <;> nlinarith

lemma near_one : OMA.S_oeis_a367306.near 1 = 2 := by
  have hp := phi_bounds
  unfold OMA.S_oeis_a367306.near
  apply (Nat.floor_eq_iff (by positivity [phi_bounds.1])).mpr
  norm_num
  constructor <;> linarith

theorem word_identity (w : List Bool) :
    OMA.S_oeis_a367306.sEval (OMA.S_oeis_a367306.moveAux 0 (true::w)) 1 = (wEval w (1,2)).1+1 := by
  rw [OMA.S_oeis_a367306.moveAux, sEval_cons]
  change OMA.S_oeis_a367306.sEval (OMA.S_oeis_a367306.moveAux 0 w) (OMA.S_oeis_a367306.near 1) = _
  rw [near_one]
  exact (parser_correct w).1 (1,2) initial_good

end StolarskyBlock

namespace StolarskyRank

open FibonacciComplement

def cost (w : List Bool) : ℕ := w.length + w.count false
def rank (w : List Bool) : ℕ := label (w.reverse.map Bool.not)

lemma val_append (w v : List Bool) : OMA.S_oeis_a367306.val (w++v) = OMA.S_oeis_a367306.val w * 2^v.length + OMA.S_oeis_a367306.val v := by
  simp only [OMA.S_oeis_a367306.val, List.reverse_append, List.map_append, Nat.ofDigits_append,
    List.length_map, List.length_reverse]
  ring

lemma val_cons (b : Bool) (w : List Bool) :
    OMA.S_oeis_a367306.val (b::w) = b.toNat * 2^w.length + OMA.S_oeis_a367306.val w := by
  simpa [OMA.S_oeis_a367306.val, Nat.ofDigits] using val_append [b] w

lemma val_lt (w : List Bool) : OMA.S_oeis_a367306.val w < 2^w.length := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (l := w.reverse.map Bool.toNat)
    (by norm_num) (by intro d hd; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hd; cases b <;> decide)
  simpa [OMA.S_oeis_a367306.val] using h

lemma val_replicate (k : ℕ) : OMA.S_oeis_a367306.val (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, val_cons, ih]

lemma bits_val (w : List Bool) (hc : OMA.S_oeis_a367306.Canon w) : OMA.S_oeis_a367306.bits (OMA.S_oeis_a367306.val w) = w := by
  rcases hc with rfl | hc
  · simp [OMA.S_oeis_a367306.bits,OMA.S_oeis_a367306.val,Nat.ofDigits]
  · unfold OMA.S_oeis_a367306.bits OMA.S_oeis_a367306.val
    rw [Nat.digits_ofDigits 2 (by norm_num) _]
    · simp only [← List.map_reverse, List.reverse_reverse, List.map_map]
      convert List.map_id w using 1
      congr 1
      funext b
      cases b <;> rfl
    · intro d hd
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hd
      cases b <;> decide
    · intro hne
      cases w with
      | nil => simp at hc
      | cons b w =>
        simp only [List.head?_cons, Option.some.injEq] at hc
        subst b
        simp

lemma val_bits (n : ℕ) : OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.bits n) = n := by
  unfold OMA.S_oeis_a367306.val OMA.S_oeis_a367306.bits
  simp only [← List.map_reverse, List.reverse_reverse, List.map_map]
  rw [show (Nat.digits 2 n).map (Bool.toNat ∘ fun n => n == 1) = Nat.digits 2 n from ?_]
  · exact Nat.ofDigits_digits 2 n
  · trans (Nat.digits 2 n).map id
    · apply List.map_congr_left
      intro d hd
      have h := Nat.digits_lt_base (by norm_num : 1 < (2:ℕ)) hd
      have : d = 0 ∨ d = 1 := by omega
      rcases this with rfl | rfl <;> rfl
    · exact List.map_id _

lemma bits_canon (n : ℕ) : OMA.S_oeis_a367306.Canon (OMA.S_oeis_a367306.bits n) := by
  by_cases hn : n = 0
  · subst n; left; simp [OMA.S_oeis_a367306.bits]
  · right
    have hne : Nat.digits 2 n ≠ [] := by
      intro he
      have hh := Nat.ofDigits_digits 2 n
      rw [he] at hh
      exact hn hh.symm
    have hd := Nat.getLast_digit_ne_zero 2 hn
    have hb := Nat.digits_lt_base (b := 2) (m := n) (by norm_num) (List.getLast_mem hne)
    have he : (Nat.digits 2 n).getLast hne = 1 := by omega
    simp [OMA.S_oeis_a367306.bits, List.head?_reverse]
    exact (List.getLast?_eq_getLast hne).trans (congrArg some he)

lemma T_len (w : List Bool) : (OMA.S_oeis_a367306.T w).length = cost w+1 := by simp [OMA.S_oeis_a367306.T,cost]; omega
lemma T_cons (b : Bool) (w : List Bool) :
    OMA.S_oeis_a367306.T (b::w) = b :: (OMA.S_oeis_a367306.T w ++ List.replicate (if b then 0 else 1) false) := by
  cases b <;> simp [OMA.S_oeis_a367306.T, List.count_cons, List.replicate_add, List.append_assoc]

lemma val_T (w : List Bool) : OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T w) = (2*OMA.S_oeis_a367306.val w+1)*2^(w.count false) := by
  unfold OMA.S_oeis_a367306.T
  rw [val_append, val_append, val_replicate]
  simp only [List.length_replicate, List.length_singleton]
  have h1 : OMA.S_oeis_a367306.val [true] = 1 := by decide
  rw [h1]
  norm_num only [pow_one]
  ring

lemma cost_cons (b : Bool) (w : List Bool) : cost (b::w) = cost w + if b then 1 else 2 := by
  cases b <;> simp [cost, List.count_cons] <;> omega

lemma weight_reverse_not (w : List Bool) : weight (w.reverse.map Bool.not) = cost w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons, List.map_append, weight_append, ih, cost_cons]
    cases b <;> simp [weight]

lemma rank_cons (b : Bool) (w : List Bool) :
    rank (b::w) = rank w + Nat.fib (cost w + if b then 2 else 3) := by
  unfold rank
  rw [List.reverse_cons, List.map_append]
  have he := (label_append_pair (w.reverse.map Bool.not) (!b)).1
  rw [weight_reverse_not] at he
  cases b <;> simpa only [List.map_singleton, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] using he

lemma rank_bounds (w : List Bool) :
    Nat.fib (cost w+2) ≤ rank w ∧ rank w < Nat.fib (cost w+3) := by
  simpa only [rank, weight_reverse_not] using label_bounds (w.reverse.map Bool.not)

lemma rank_pos (w : List Bool) : 0 < rank w := label_pos _

lemma rank_injective : Function.Injective rank := by
  intro w v h
  have he := label_injective h
  have := congrArg (fun t : List Bool => (t.map Bool.not).reverse) he
  simpa only [List.map_map, Function.comp_def, Bool.not_not, List.map_id',
    List.reverse_reverse] using this

lemma rank_surjective (n : ℕ) (hn : 0 < n) : ∃ w, rank w = n := by
  obtain ⟨w,hw⟩ := label_surjective_pos n hn
  refine ⟨(w.map Bool.not).reverse, ?_⟩
  simpa only [rank, List.reverse_reverse, List.map_map, Function.comp_def,
    Bool.not_not, List.map_id'] using hw

lemma rank_pair (w : List Bool) :
    StolarskyBlock.wEval w (1,2) = (rank w, lower (rank w)+1) := by
  induction w using List.reverseRecOn with
  | nil => simp [StolarskyBlock.wEval,rank,label,lower_one]
  | append_singleton w b ih =>
    have he : rank (w++[b]) = label ((!b)::(w.reverse.map Bool.not)) := by
      simp [rank,List.reverse_append]
    simp only [StolarskyBlock.wEval,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
    rw [ih,he]
    cases b <;> simp only [StolarskyBlock.step, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, label, lower_lower_add_one,lower_upper_add_one,rank] <;>
      congr 1 <;> omega

lemma T_cross (w v : List Bool) (hc : cost w+2 = cost v+1) :
    OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T (false::w)) < OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T (true::v)) := by
  have hh := val_lt (OMA.S_oeis_a367306.T w ++ [false])
  have hlen : (OMA.S_oeis_a367306.T w ++ [false]).length = cost v+1 := by simp [T_len]; omega
  rw [hlen] at hh
  simpa only [T_cons, Bool.false_eq_true, ↓reduceIte, List.replicate_one,
    List.replicate_zero, List.append_nil, val_cons, Bool.toNat_false, Bool.toNat_true,
    zero_mul, zero_add, one_mul, T_len] using
    lt_of_lt_of_le hh (Nat.le_add_right _ (OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T v)))

lemma rank_cross (w v : List Bool) (hc : cost w+2 = cost v+1) :
    rank (false::w) < rank (true::v) := by
  have hw := (rank_bounds w).2
  have hv := (rank_bounds v).1
  have he : cost w+3 = cost v+2 := by omega
  rw [rank_cons,rank_cons]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [he] at hw ⊢
  omega

lemma order_same_cost (w v : List Bool) (hc : cost w = cost v) :
    OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T w) < OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T v) ↔ rank w < rank v := by
  induction w generalizing v with
  | nil =>
    have hv : v = [] := by
      have : v.length = 0 := by simp [cost] at hc; omega
      exact List.eq_nil_of_length_eq_zero this
    subst v
    simp
  | cons b w ih =>
    cases v with
    | nil => simp [cost] at hc
    | cons c v =>
      rw [cost_cons,cost_cons] at hc
      cases b <;> cases c
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc
        have he : cost w = cost v := by omega
        have hh := ih v he
        simpa only [T_cons, Bool.false_eq_true, ↓reduceIte, List.replicate_one,
          val_cons, Bool.toNat_false, zero_mul, zero_add, val_append,
          List.length_singleton, pow_one, show OMA.S_oeis_a367306.val [false] = 0 from rfl,
          Nat.add_zero, rank_cons, he, Nat.add_lt_add_iff_right,
          Nat.mul_lt_mul_right (by decide : 0 < (2:ℕ))] using hh
      · exact iff_of_true (T_cross w v (by simpa using hc)) (rank_cross w v (by simpa using hc))
      · have ht := T_cross v w (by simpa using hc.symm)
        have hr := rank_cross v w (by simpa using hc.symm)
        exact iff_of_false (not_lt_of_gt ht) (not_lt_of_gt hr)
      · simp only [↓reduceIte] at hc
        have he : cost w = cost v := by omega
        have hh := ih v he
        simpa only [T_cons, ↓reduceIte, List.replicate_zero, List.append_nil,
          val_cons, Bool.toNat_true, one_mul, T_len, he,
          Nat.add_lt_add_iff_left, rank_cons, Nat.add_lt_add_iff_right] using hh

lemma order_by_cost (w v : List Bool) (hc : cost w < cost v) :
    OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T (true::w)) < OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T (true::v)) ∧ rank w < rank v := by
  have hl := val_lt (OMA.S_oeis_a367306.T (true::w))
  have ht : OMA.S_oeis_a367306.T (true::v) = true::OMA.S_oeis_a367306.T v := by simp [T_cons]
  have he : (OMA.S_oeis_a367306.T (true::w)).length = cost w+2 := by simp [T_len,cost_cons]
  rw [he] at hl
  have hp := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show cost w+2 ≤ cost v+1 by omega)
  have hrw := (rank_bounds w).2
  have hrv := (rank_bounds v).1
  have hf := Nat.fib_mono (show cost w+3 ≤ cost v+2 by omega)
  refine ⟨?_, by omega⟩
  rw [ht,val_cons,T_len]
  simp only [Bool.toNat_true,one_mul]
  omega

lemma order_iff (w v : List Bool) :
    OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T (true::w)) < OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T (true::v)) ↔ rank w < rank v := by
  rcases lt_trichotomy (cost w) (cost v) with hc | hc | hc
  · exact iff_of_true (order_by_cost w v hc).1 (order_by_cost w v hc).2
  · simpa only [T_cons, ↓reduceIte, List.replicate_zero,List.append_nil,
      val_cons,Bool.toNat_true,one_mul,T_len,hc,Nat.add_lt_add_iff_left]
      using order_same_cost w v hc
  · exact iff_of_false (not_lt_of_gt (order_by_cost v w hc).1)
      (not_lt_of_gt (order_by_cost v w hc).2)

def rankNat (n : ℕ) : ℕ := match OMA.S_oeis_a367306.bits n with | [] => 0 | _::w => rank w
def atRank (n : ℕ) : List Bool := Function.invFun rank n
def g (n : ℕ) : ℕ := if n=0 then 1 else OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T (true::atRank n))

lemma atRank_eq (n : ℕ) (hn : 0 < n) : rank (atRank n) = n :=
  Function.invFun_eq (rank_surjective n hn)

lemma atRank_rank (w : List Bool) : atRank (rank w) = w :=
  Function.leftInverse_invFun rank_injective w

lemma T_gt_one (w : List Bool) : 1 < OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T (true::w)) := by
  rw [val_T, val_cons]
  simp only [Bool.toNat_true,one_mul]
  have hp : 0 < 2^w.length := by positivity
  have hq : 0 < 2^((true::w).count false) := by positivity
  nlinarith

lemma g_maps (n : ℕ) : OMA.S_oeis_a367306.balanced (g n) := by
  by_cases hn : n=0
  · subst n
    exact ⟨[],Or.inl rfl,rfl⟩
  · exact ⟨true::atRank n,Or.inr rfl,by simp [g,hn]⟩

lemma g_strictMono : StrictMono g := by
  intro n m hnm
  by_cases hn : n=0
  · subst n
    simpa [g,show m ≠ 0 by omega] using T_gt_one (atRank m)
  · have hm : m ≠ 0 := by omega
    simp only [g,hn,hm,if_false]
    apply (order_iff _ _).mpr
    rw [atRank_eq n (by omega),atRank_eq m (by omega)]
    exact hnm

lemma g_surjective {n : ℕ} (hn : OMA.S_oeis_a367306.balanced n) : ∃ k, g k = n := by
  obtain ⟨w,hc,he⟩ := hn
  rcases hc with rfl | hc
  · exact ⟨0,he⟩
  · cases w with
    | nil => simp at hc
    | cons b w =>
      simp only [List.head?_cons,Option.some.injEq] at hc
      subst b
      refine ⟨rank w,?_⟩
      simp only [g,ne_of_gt (rank_pos w),if_false,atRank_rank]
      exact he

lemma balanced_infinite : (Set.ofPred OMA.S_oeis_a367306.balanced).Infinite :=
  Set.infinite_of_injective_forall_mem g_strictMono.injective g_maps

lemma g_nth (n : ℕ) : g n = Nat.nth OMA.S_oeis_a367306.balanced n := by
  have hs : ∀m:ℕ, m ∈ {n:ℕ | ∀hf : (Set.ofPred OMA.S_oeis_a367306.balanced).Finite, n < hf.toFinset.card} :=
    fun m hf => absurd hf balanced_infinite
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn g _ _ _ (hs n)
  · intro x hx
    obtain ⟨k,hk⟩ := g_surjective hx
    exact ⟨k,hs k,hk⟩
  · intro k _
    exact g_maps k
  · intro a _ b _ hab
    exact g_strictMono hab

lemma strip_encoded (n k : ℕ) : OMA.S_oeis_a367306.strip ((2*n+1)*2^k-1) = n := by
  induction k with
  | zero => rw [OMA.S_oeis_a367306.strip]; simp
  | succ k ih =>
    have hp : 1 ≤ (2*n+1)*2^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have he : (2*n+1)*2^(k+1)-1 = 2*((2*n+1)*2^k-1)+1 := by
      have : (2*n+1)*2^(k+1) = 2*((2*n+1)*2^k) := by ring
      omega
    rw [he,OMA.S_oeis_a367306.strip,dif_neg (by omega)]
    rw [show (2*((2*n+1)*2^k-1)+1)/2 = (2*n+1)*2^k-1 by omega,ih]

lemma strip_T (w : List Bool) : OMA.S_oeis_a367306.strip (OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.T w)-1) = OMA.S_oeis_a367306.val w := by
  rw [val_T,strip_encoded]

lemma sourceA_zero : OMA.S_oeis_a367306.sourceA 0 = 0 := by
  unfold OMA.S_oeis_a367306.sourceA
  rw [← g_nth]
  change OMA.S_oeis_a367306.strip (1-1) = 0
  rw [OMA.S_oeis_a367306.strip]
  rfl

lemma sourceA_pos (n : ℕ) (hn : 0 < n) : OMA.S_oeis_a367306.sourceA n = OMA.S_oeis_a367306.val (true::atRank n) := by
  unfold OMA.S_oeis_a367306.sourceA
  rw [← g_nth]
  simp only [g,ne_of_gt hn,if_false]
  exact strip_T _

lemma sourceA_rankNat (n : ℕ) : OMA.S_oeis_a367306.sourceA (rankNat n) = n := by
  have hc := bits_canon n
  have hv := val_bits n
  cases he : OMA.S_oeis_a367306.bits n with
  | nil =>
    have hn : n=0 := by rw [he] at hv; exact hv.symm
    subst n
    simpa [rankNat,OMA.S_oeis_a367306.bits] using sourceA_zero
  | cons b w =>
    have hb : b=true := by
      rw [he] at hc
      rcases hc with hc | hc
      · contradiction
      · simpa using hc
    subst b
    simp only [rankNat,he]
    rw [sourceA_pos _ (rank_pos w),atRank_rank]
    simpa only [he] using hv

lemma rankNat_sourceA (n : ℕ) : rankNat (OMA.S_oeis_a367306.sourceA n) = n := by
  by_cases hn : n=0
  · subst n; rw [sourceA_zero]; simp [rankNat,OMA.S_oeis_a367306.bits]
  · rw [sourceA_pos n (by omega)]
    unfold rankNat
    rw [bits_val _ (Or.inr rfl)]
    exact atRank_eq n (by omega)

lemma sourceA_injective : Function.Injective OMA.S_oeis_a367306.sourceA :=
  Function.LeftInverse.injective rankNat_sourceA

lemma inverseA_eq (n : ℕ) : OMA.S_oeis_a367306.inverseA n = rankNat n := by
  have he := Function.leftInverse_invFun sourceA_injective (rankNat n)
  rw [sourceA_rankNat] at he
  exact he

end StolarskyRank

namespace StolarskyBlock

lemma near_bounds (n : ℕ) :
    (OMA.S_oeis_a367306.near n : ℝ) ≤ OMA.S_oeis_a367306.phi*n+1/2 ∧ OMA.S_oeis_a367306.phi*n+1/2 < OMA.S_oeis_a367306.near n+1 := by
  exact ⟨Nat.floor_le (by positivity [phi_bounds.1]), Nat.lt_floor_add_one _⟩

lemma far_bounds (n : ℕ) (hn : 0 < n) :
    (OMA.S_oeis_a367306.far n : ℝ) ≤ (OMA.S_oeis_a367306.phi+1)*n-OMA.S_oeis_a367306.phi/2 ∧ (OMA.S_oeis_a367306.phi+1)*n-OMA.S_oeis_a367306.phi/2 < OMA.S_oeis_a367306.far n+1 := by
  have hp := phi_bounds
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Nat.floor_le (by nlinarith), Nat.lt_floor_add_one _⟩

lemma near_injective : Function.Injective OMA.S_oeis_a367306.near := by
  suffices StrictMono OMA.S_oeis_a367306.near from this.injective
  intro n m hnm
  have h : (n:ℝ)+1 ≤ m := by exact_mod_cast hnm
  have hp := phi_bounds
  have h1 := (near_bounds n).1
  have h2 := (near_bounds m).2
  have : (OMA.S_oeis_a367306.near n:ℝ) < OMA.S_oeis_a367306.near m := by nlinarith
  exact_mod_cast this

lemma far_injective {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (he : OMA.S_oeis_a367306.far n = OMA.S_oeis_a367306.far m) : n = m := by
  have hp := phi_bounds
  obtain ⟨hn1,hn2⟩ := far_bounds n hn
  obtain ⟨hm1,hm2⟩ := far_bounds m hm
  rw [he] at hn1 hn2
  have hlt : ¬n < m := by
    intro h
    have : (n:ℝ)+1 ≤ m := by exact_mod_cast h
    nlinarith
  have hgt : ¬m < n := by
    intro h
    have : (m:ℝ)+1 ≤ n := by exact_mod_cast h
    nlinarith
  omega

lemma far_ne_near {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : OMA.S_oeis_a367306.far n ≠ OMA.S_oeis_a367306.near m := by
  intro he
  let k := OMA.S_oeis_a367306.near m
  let a : ℝ := OMA.S_oeis_a367306.phi*m+1/2-k
  let b : ℝ := (OMA.S_oeis_a367306.phi+1)*n-OMA.S_oeis_a367306.phi/2-k
  have hp := phi_bounds
  obtain ⟨ha0,ha1⟩ : 0 ≤ a ∧ a < 1 := by
    dsimp [a,k]
    constructor <;> linarith [(near_bounds m).1,(near_bounds m).2]
  obtain ⟨hb0,hb1⟩ : 0 ≤ b ∧ b < 1 := by
    have h := far_bounds n hn
    rw [he] at h
    dsimp [b,k]
    constructor <;> linarith [h.1,h.2]
  have hid : (OMA.S_oeis_a367306.phi-1)*a+(2-OMA.S_oeis_a367306.phi)*b = (m:ℝ)+n-k := by
    have hs1 := congrArg (fun z : ℝ => z*(n:ℝ)) phi_sq
    have hs2 := congrArg (fun z : ℝ => z*(m:ℝ)) phi_sq
    dsimp [a,b]
    nlinarith [phi_sq]
  have hlo : (k:ℝ) ≤ m+n := by
    have h1 := mul_nonneg (show 0 ≤ OMA.S_oeis_a367306.phi-1 by linarith) ha0
    have h2 := mul_nonneg (show 0 ≤ 2-OMA.S_oeis_a367306.phi by linarith) hb0
    linarith
  have hhi : (m:ℝ)+n < k+1 := by
    have h1 := mul_pos (show 0 < OMA.S_oeis_a367306.phi-1 by linarith) (show 0 < 1-a by linarith)
    have h2 := mul_pos (show 0 < 2-OMA.S_oeis_a367306.phi by linarith) (show 0 < 1-b by linarith)
    linarith
  have heq : m+n = k := by
    have hl : k ≤ m+n := by exact_mod_cast hlo
    have hh : m+n < k+1 := by exact_mod_cast hhi
    omega
  have heq' : (m:ℝ)+n = k := by exact_mod_cast heq
  have ha : a = 0 := by
    have hb := mul_nonneg (show 0 ≤ 2-OMA.S_oeis_a367306.phi by linarith) hb0
    nlinarith
  have hi : Irrational (OMA.S_oeis_a367306.phi*m+1/2) := by
    simpa [OMA.S_oeis_a367306.phi] using
      (Real.goldenRatio_irrational.mul_natCast (show m ≠ 0 by omega)).add_ratCast (q := 1/2)
  apply hi.ne_nat k
  dsimp [a] at ha
  linarith

lemma near_ge (n : ℕ) (hn : 0 < n) : n+1 ≤ OMA.S_oeis_a367306.near n := by
  have hp := phi_bounds
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := (near_bounds n).2
  have he : (n:ℝ) < OMA.S_oeis_a367306.near n := by nlinarith
  exact_mod_cast he

lemma far_ge (n : ℕ) (hn : 0 < n) : n ≤ OMA.S_oeis_a367306.far n := by
  have hp := phi_bounds
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := (far_bounds n hn).2
  have he : (n:ℝ) < OMA.S_oeis_a367306.far n+1 := by nlinarith
  have : n < OMA.S_oeis_a367306.far n+1 := by exact_mod_cast he
  omega

lemma sEval_ge (w : List Bool) (n : ℕ) (hn : 0 < n) : n ≤ OMA.S_oeis_a367306.sEval w n := by
  induction w generalizing n with
  | nil => rfl
  | cons b w ih =>
    have hh : n ≤ OMA.S_oeis_a367306.stolStep b n := by
      cases b
      · exact far_ge n hn
      · exact le_trans (by omega) (near_ge n hn)
    rw [sEval_cons]
    exact hh.trans (ih _ (by omega))

end StolarskyBlock

namespace StolarskyMain

open StolarskyBlock StolarskyRank

lemma bits_append (n : ℕ) (b : Bool) (h : 0 < n ∨ b=true) :
    OMA.S_oeis_a367306.bits (2*n+b.toNat) = OMA.S_oeis_a367306.bits n ++ [b] := by
  have hv : OMA.S_oeis_a367306.val (OMA.S_oeis_a367306.bits n++[b]) = 2*n+b.toNat := by
    rw [val_append,val_bits]
    have hb : OMA.S_oeis_a367306.val [b] = b.toNat := by cases b <;> rfl
    rw [hb]
    simp
    omega
  rw [← hv]
  apply bits_val
  have hc := bits_canon n
  rcases hc with he | he
  · have hn : n=0 := by have hh := val_bits n; rw [he] at hh; exact hh.symm
    have hb : b=true := by rcases h with h | h; omega; exact h
    simp [he,hb,OMA.S_oeis_a367306.Canon]
  · right
    cases hh : OMA.S_oeis_a367306.bits n with
    | nil => simp [hh] at he
    | cons a w => simpa [hh] using he

lemma decode_zero : OMA.S_oeis_a367306.decode 0 = 1 := by simp [OMA.S_oeis_a367306.decode,OMA.S_oeis_a367306.bits,OMA.S_oeis_a367306.sEval]

lemma decode_ge_two (n : ℕ) (hn : 0 < n) : 2 ≤ OMA.S_oeis_a367306.decode n := by
  have hc := bits_canon n
  rcases hc with he | he
  · have hh := val_bits n
    rw [he] at hh
    have : n=0 := hh.symm
    omega
  · cases hh : OMA.S_oeis_a367306.bits n with
    | nil => simp [hh] at he
    | cons b w =>
      have hb : b=true := by simpa [hh] using he
      subst b
      simp only [OMA.S_oeis_a367306.decode,hh,sEval_cons,OMA.S_oeis_a367306.stolStep,↓reduceIte,near_one]
      exact sEval_ge w 2 (by decide)

lemma decode_pos (n : ℕ) : 0 < OMA.S_oeis_a367306.decode n := by
  by_cases hn : n=0
  · subst n; rw [decode_zero]; decide
  · have := decode_ge_two n (by omega); omega

lemma decode_append (n : ℕ) (b : Bool) (h : 0 < n ∨ b=true) :
    OMA.S_oeis_a367306.decode (2*n+b.toNat) = OMA.S_oeis_a367306.stolStep b (OMA.S_oeis_a367306.decode n) := by
  simp [OMA.S_oeis_a367306.decode,bits_append n b h,OMA.S_oeis_a367306.sEval,List.foldl_append]

lemma decode_injective : Function.Injective OMA.S_oeis_a367306.decode := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m he
    by_cases hn : n=0
    · subst n
      rw [decode_zero] at he
      by_contra hm
      have hh := decode_ge_two m (by omega)
      omega
    by_cases hm : m=0
    · subst m
      rw [decode_zero] at he
      have hh := decode_ge_two n (by omega)
      omega
    let b : Bool := n%2 == 1
    let c : Bool := m%2 == 1
    have hb : b.toNat = n%2 := by
      have hh : n%2=0 ∨ n%2=1 := by omega
      rcases hh with hh | hh <;> simp [b,hh]
    have hc : c.toNat = m%2 := by
      have hh : m%2=0 ∨ m%2=1 := by omega
      rcases hh with hh | hh <;> simp [c,hh]
    have hen : n = 2*(n/2)+b.toNat := by omega
    have hem : m = 2*(m/2)+c.toNat := by omega
    have hbn : 0 < n/2 ∨ b=true := by
      by_cases hb : b=true
      · exact Or.inr hb
      · left; have hb' : b=false := Bool.eq_false_iff.mpr hb; rw [hb'] at hen; simp at hen; omega
    have hcm : 0 < m/2 ∨ c=true := by
      by_cases hc : c=true
      · exact Or.inr hc
      · left; have hc' : c=false := Bool.eq_false_iff.mpr hc; rw [hc'] at hem; simp at hem; omega
    have hdn : OMA.S_oeis_a367306.decode n = OMA.S_oeis_a367306.stolStep b (OMA.S_oeis_a367306.decode (n/2)) := by
      calc OMA.S_oeis_a367306.decode n = OMA.S_oeis_a367306.decode (2*(n/2)+b.toNat) := congrArg OMA.S_oeis_a367306.decode hen
           _ = _ := decode_append _ _ hbn
    have hdm : OMA.S_oeis_a367306.decode m = OMA.S_oeis_a367306.stolStep c (OMA.S_oeis_a367306.decode (m/2)) := by
      calc OMA.S_oeis_a367306.decode m = OMA.S_oeis_a367306.decode (2*(m/2)+c.toNat) := congrArg OMA.S_oeis_a367306.decode hem
           _ = _ := decode_append _ _ hcm
    rw [hdn,hdm] at he
    have haux : ∀ b c, OMA.S_oeis_a367306.stolStep b (OMA.S_oeis_a367306.decode (n/2)) = OMA.S_oeis_a367306.stolStep c (OMA.S_oeis_a367306.decode (m/2)) →
        b=c ∧ OMA.S_oeis_a367306.decode (n/2) = OMA.S_oeis_a367306.decode (m/2) := by
      intro b c he
      cases b <;> cases c
      · exact ⟨rfl,far_injective (decode_pos _) (decode_pos _) he⟩
      · exact False.elim (far_ne_near (decode_pos _) (decode_pos _) he)
      · exact False.elim (far_ne_near (decode_pos _) (decode_pos _) he.symm)
      · exact ⟨rfl,near_injective he⟩
    have hpair := haux b c he
    have hq := ih (n/2) (by omega) hpair.2
    have hr : n%2 = m%2 := by rw [← hb,← hc,hpair.1]
    omega

lemma moved_canon (n : ℕ) : OMA.S_oeis_a367306.Canon (OMA.S_oeis_a367306.moveAux 0 (OMA.S_oeis_a367306.bits n)) := by
  have hc := bits_canon n
  rcases hc with he | he
  · left; simp [he,OMA.S_oeis_a367306.moveAux]
  · right
    cases hh : OMA.S_oeis_a367306.bits n with
    | nil => simp [hh] at he
    | cons b w =>
      have hb : b=true := by simpa [hh] using he
      subst b
      simp [OMA.S_oeis_a367306.moveAux]

lemma decode_rearrange (n : ℕ) : OMA.S_oeis_a367306.decode (OMA.S_oeis_a367306.rearrange n) = OMA.S_oeis_a367306.inverseA n+1 := by
  unfold OMA.S_oeis_a367306.decode OMA.S_oeis_a367306.rearrange
  rw [bits_val _ (moved_canon n),inverseA_eq]
  have hc := bits_canon n
  rcases hc with he | he
  · simp [he,OMA.S_oeis_a367306.moveAux,OMA.S_oeis_a367306.sEval,rankNat]
  · cases hh : OMA.S_oeis_a367306.bits n with
    | nil => simp [hh] at he
    | cons b w =>
      have hb : b=true := by simpa [hh] using he
      subst b
      rw [word_identity,rank_pair]
      simp only [rankNat,hh]

theorem complete_solution (n : ℕ) : OMA.S_oeis_a367306.rearrange n = OMA.S_oeis_a367306.stolarsky (OMA.S_oeis_a367306.inverseA n+1) := by
  rw [← decode_rearrange]
  exact (Function.leftInverse_invFun decode_injective (OMA.S_oeis_a367306.rearrange n)).symm

lemma decode_surjective_pos (n : ℕ) (hn : 0 < n) : ∃ k, OMA.S_oeis_a367306.decode k = n := by
  refine ⟨OMA.S_oeis_a367306.rearrange (OMA.S_oeis_a367306.sourceA (n-1)),?_⟩
  rw [decode_rearrange,inverseA_eq,rankNat_sourceA]
  omega

lemma stolarsky_spec (n : ℕ) (hn : 0 < n) : OMA.S_oeis_a367306.decode (OMA.S_oeis_a367306.stolarsky n) = n :=
  Function.invFun_eq (decode_surjective_pos n hn)

lemma stolarsky_decode (n : ℕ) : OMA.S_oeis_a367306.stolarsky (OMA.S_oeis_a367306.decode n) = n :=
  Function.leftInverse_invFun decode_injective n

lemma stolarsky_one : OMA.S_oeis_a367306.stolarsky 1 = 0 := by
  rw [← decode_zero,stolarsky_decode]

lemma stolarsky_near (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a367306.stolarsky (OMA.S_oeis_a367306.near n) = 2*OMA.S_oeis_a367306.stolarsky n+1 := by
  have he := decode_append (OMA.S_oeis_a367306.stolarsky n) true (Or.inr rfl)
  rw [stolarsky_spec n hn] at he
  change OMA.S_oeis_a367306.decode (2*OMA.S_oeis_a367306.stolarsky n+1) = OMA.S_oeis_a367306.near n at he
  rw [← he,stolarsky_decode]

lemma stolarsky_far (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a367306.stolarsky (OMA.S_oeis_a367306.far n) = 2*OMA.S_oeis_a367306.stolarsky n := by
  by_cases he : OMA.S_oeis_a367306.stolarsky n = 0
  · have hh := stolarsky_spec n hn
    rw [he,decode_zero] at hh
    subst n
    have hf : OMA.S_oeis_a367306.far 1 = 1 := by
      have hp := phi_bounds
      unfold OMA.S_oeis_a367306.far
      apply (Nat.floor_eq_iff (by norm_num; linarith)).mpr
      norm_num
      constructor <;> linarith
    rw [hf,stolarsky_one]
  · have hh := decode_append (OMA.S_oeis_a367306.stolarsky n) false (Or.inl (by omega))
    rw [stolarsky_spec n hn] at hh
    change OMA.S_oeis_a367306.decode (2*OMA.S_oeis_a367306.stolarsky n+0) = OMA.S_oeis_a367306.far n at hh
    simp only [Nat.add_zero] at hh
    rw [← hh,stolarsky_decode]

end StolarskyMain

theorem OMA.solution : type_of% @OMA.S_oeis_a367306.main :=
  StolarskyMain.complete_solution
