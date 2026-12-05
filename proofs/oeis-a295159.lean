import OMAStatements.S_oeis_a295159

/-!
Peter Master with OpenAI Codex, November 2026.

Robert Israel conjectured that no integer has exactly 448 unordered representations by
five nonnegative squares. Each digit in our finite computation counts a single sum of
squares. Lagrange's theorem supplies all larger integers with 449 distinct representations.
-/

namespace FiveSquares

def squareSum {k : ℕ} (s : Sym ℕ k) : ℕ := ((s : Multiset ℕ).map (· ^ 2)).sum

def countSq (k R m : ℕ) : ℕ :=
  (((Finset.range R).sym k).filter (fun s => squareSum s = m)).card

end FiveSquares

namespace FiveSquares

open Finset

theorem sym_range_split (k R : ℕ) :
    (range (R+1)).sym (k+1) = (range R).sym (k+1) ∪
      ((range (R+1)).sym k).image (Sym.cons R) := by
  ext s
  rw [mem_union, mem_image]
  constructor
  · intro hs
    by_cases hm : R ∈ s
    · obtain ⟨t, rfl⟩ := Sym.exists_cons_of_mem hm
      exact Or.inr ⟨t, mem_sym_iff.mpr (fun a ha =>
        mem_sym_iff.mp hs a (Sym.mem_cons_of_mem ha)), rfl⟩
    · left
      apply mem_sym_iff.mpr
      intro a ha
      have hlt := mem_range.mp (mem_sym_iff.mp hs a ha)
      have hne : a ≠ R := fun e => hm (e ▸ ha)
      exact mem_range.mpr (by omega)
  · rintro (hs | ⟨t, ht, rfl⟩)
    · exact mem_sym_iff.mpr (fun a ha => mem_range.mpr (Nat.lt_succ_of_lt
        (mem_range.mp (mem_sym_iff.mp hs a ha))))
    · apply mem_sym_iff.mpr
      intro a ha
      rcases Sym.mem_cons.mp ha with rfl | ht'
      · exact mem_range.mpr (Nat.lt_succ_self _)
      · exact mem_sym_iff.mp ht a ht'

theorem sym_range_disjoint (k R : ℕ) :
    Disjoint ((range R).sym (k+1)) (((range (R+1)).sym k).image (Sym.cons R)) := by
  rw [Finset.disjoint_left]
  intro s hs hi
  obtain ⟨t, _, rfl⟩ := mem_image.mp hi
  exact (Nat.lt_irrefl R) (mem_range.mp (mem_sym_iff.mp hs R (Sym.mem_cons_self R t)))

theorem squareSum_cons (k a : ℕ) (s : Sym ℕ k) :
    squareSum (Sym.cons a s) = a^2 + squareSum s := by
  simp [squareSum, Sym.cons]

def spectrum (B k R : ℕ) : ℕ := ∑ s ∈ (range R).sym k, B ^ squareSum s

theorem spectrum_step (B k R : ℕ) : spectrum B (k+1) (R+1) =
    spectrum B (k+1) R + B ^ (R^2) * spectrum B k (R+1) := by
  unfold spectrum
  rw [sym_range_split, sum_union (sym_range_disjoint _ _), sum_image]
  · simp_rw [squareSum_cons, pow_add]
    rw [mul_sum]
  · intro a _ b _ hab
    exact (Sym.cons_inj_right _ _ _).mp hab

theorem spectrum_zero_size (B R : ℕ) : spectrum B 0 R = 1 := by
  simp only [spectrum, Finset.sym_zero, Finset.sum_singleton]
  change B ^ ((0 : Multiset ℕ).map (· ^ 2)).sum = 1
  simp

theorem spectrum_zero_range (B k : ℕ) : spectrum B (k+1) 0 = 0 := by
  simp only [spectrum, range_zero, sym_empty, sum_empty]

theorem spectrum_card (k R : ℕ) : spectrum 1 k R = ((range R).sym k).card := by
  simp [spectrum]

end FiveSquares

namespace FiveSquares

open Finset

theorem digit_of_sum {α : Type*} (S : Finset α) (f : α → ℕ) (B m : ℕ)
    (hB : S.card < B) :
    (∑ s ∈ S, B^f s) / B^m % B = (S.filter (fun s => f s = m)).card := by
  classical
  have hpos : 0 < B := by omega
  let lo := ∑ s ∈ S, if f s < m then B^f s else 0
  let t := (S.filter (fun s => f s = m)).card
  let hi := ∑ s ∈ S, if m < f s then B^(f s - (m+1)) else 0
  have hlo : lo < B^m := by
    cases m with
    | zero => simp [lo]
    | succ j =>
      have hbound : lo ≤ ∑ _s ∈ S, B^j := by
        apply sum_le_sum
        intro s _
        split
        · exact Nat.pow_le_pow_right hpos (by omega)
        · exact Nat.zero_le _
      have hlt := Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos hpos (n := j))
      simpa [lo, pow_succ, mul_comm, nsmul_eq_mul] using lt_of_le_of_lt hbound
        (by simpa [mul_comm, nsmul_eq_mul] using hlt : (∑ _s ∈ S, B^j) < B^j*B)
  have hmid : t = ∑ s ∈ S, if f s = m then 1 else 0 := by
    simp [t]
  have hsplit : (∑ s ∈ S, B^f s) = lo + B^m*(t+B*hi) := by
    rw [hmid]
    simp only [lo, hi, Nat.mul_add, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rcases lt_trichotomy (f s) m with h | h | h
    · simp [h, ne_of_lt h, Nat.not_lt.mpr h.le]
    · simp [h]
    · have e : f s = m + 1 + (f s - (m+1)) := by omega
      have hp : B^f s = B^m * (B*B^(f s - (m+1))) := by
        calc
          B^f s = B^(m+1+(f s-(m+1))) := congrArg (B^·) e
          _ = _ := by rw [pow_add, pow_succ, Nat.mul_assoc]
      simp [h, ne_of_gt h, Nat.not_lt.mpr h.le, hp]
  rw [hsplit, Nat.add_mul_div_left _ _ (Nat.pow_pos hpos), Nat.div_eq_of_lt hlo]
  have ht : t < B := lt_of_le_of_lt (card_filter_le _ _) hB
  change (0 + (t + B*hi)) % B = t
  simp [Nat.add_mod, Nat.mod_eq_of_lt ht]

end FiveSquares

namespace FiveSquares

structure Rows where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ
  five : ℕ

theorem rows_ext {a b : Rows} (h₁ : a.one = b.one) (h₂ : a.two = b.two)
    (h₃ : a.three = b.three) (h₄ : a.four = b.four) (h₅ : a.five = b.five) : a = b := by
  cases a
  cases b
  simp_all

def update (w x : ℕ) (v : Rows) : Rows :=
  let offset := w*x^2
  let p := v.one + (1 <<< offset)
  let q := v.two + (p <<< offset)
  let r := v.three + (q <<< offset)
  let s := v.four + (r <<< offset)
  ⟨p, q, r, s, v.five + (s <<< offset)⟩

def rows (w : ℕ) : ℕ → Rows
  | 0 => ⟨0,0,0,0,0⟩
  | R+1 => update w R (rows w R)

theorem rows_correct (w R : ℕ) :
    rows w R = ⟨spectrum (2^w) 1 R, spectrum (2^w) 2 R,
      spectrum (2^w) 3 R, spectrum (2^w) 4 R, spectrum (2^w) 5 R⟩ := by
  induction R with
  | zero => simp [rows, spectrum_zero_range]
  | succ R ih =>
    rw [rows, ih]
    unfold update
    simp only [Nat.shiftLeft_eq, pow_mul]
    apply rows_ext <;> simp only <;>
      simp [spectrum_step, spectrum_zero_size, mul_comm]

end FiveSquares

namespace FiveSquares

def checkDigits (B : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, z => test (z % B)
  | d+1, z =>
    let half := B ^ (2^d)
    checkDigits B test d (z % half) && checkDigits B test d (z / half)

theorem checkDigits_sound {B : ℕ} {test : ℕ → Bool} (d z : ℕ)
    (h : checkDigits B test d z = true) (i : ℕ) (hi : i < 2^d) :
    test ((z / B^i) % B) = true := by
  induction d generalizing z i with
  | zero =>
    have he : i = 0 := by simpa using hi
    simpa [checkDigits, he] using h
  | succ d ih =>
    rw [checkDigits, Bool.and_eq_true] at h
    by_cases hleft : i < 2^d
    · have hval := ih _ h.1 i hleft
      have hex : 2^d = i + (2^d-i) := by omega
      have hdvd : B ∣ B^(2^d-i) := by
        apply dvd_pow_self
        omega
      have hsame : z % B^(2^d) / B^i % B = z / B^i % B := by
        conv_lhs => lhs; lhs; rhs; rw [hex, Nat.pow_add]
        rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd]
      rwa [hsame] at hval
    · have hi' : i - 2^d < 2^d := by rw [Nat.pow_succ] at hi; omega
      have hval := ih _ h.2 (i-2^d) hi'
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le (by omega : 2^d ≤ i)] at hval
      exact hval

end FiveSquares

namespace FiveSquares

def radix : ℕ := 2^40

def fourTest (z : ℕ) : Bool := decide (449 ≤ z / radix)

def fiveTest (z : ℕ) : Bool := decide (z ≠ 448)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small_sizes : (rows 0 182).four < radix ∧ (rows 0 182).five < radix := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check_four : checkDigits (radix^2) fourTest 12
    ((rows 40 182).four / radix^21600) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem check_five : checkDigits radix fiveTest 15 (rows 40 182).five = true := by decide +kernel

end FiveSquares

namespace FiveSquares

open Finset

theorem countSq_cons {k R T m x : ℕ} (hR : R ≤ T) (hx : x < T) :
    countSq k R m ≤ countSq (k+1) T (x^2+m) := by
  classical
  let U := ((range R).sym k).filter (fun s => squareSum s = m)
  have hinj : Function.Injective (@Sym.cons ℕ k x) := fun a b h => (Sym.cons_inj_right x a b).mp h
  have hs : U.image (Sym.cons x) ⊆ ((range T).sym (k+1)).filter
      (fun s => squareSum s = x^2 + m) := by
    intro s h
    rcases mem_image.mp h with ⟨t, ht, rfl⟩
    rcases mem_filter.mp ht with ⟨htR, htM⟩
    refine mem_filter.mpr ⟨mem_sym_iff.mpr ?_, (squareSum_cons _ _ _).trans (by rw [htM])⟩
    intro z hz
    rcases Sym.mem_cons.mp hz with rfl | hz'
    · exact mem_range.mpr hx
    · exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_sym_iff.mp htR z hz')) hR)
  have h := card_le_card hs
  rwa [card_image_of_injective _ hinj] at h

theorem square_le_squareSum {k : ℕ} (s : Sym ℕ k) {x : ℕ} (hx : x ∈ s) : x^2 ≤ squareSum s := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (show x ∈ (s : Multiset ℕ) from hx)
  simp [squareSum, ht]

theorem countSq_eq_range {k R m : ℕ} (hm : m < R^2) : countSq k R m = countSq k (m+1) m := by
  unfold countSq
  congr 1
  ext s
  simp only [mem_filter, mem_sym_iff, mem_range]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨fun x hx => ?_, h⟩
    have hl := square_le_squareSum s hx
    rw [h] at hl
    have hx' : x ≤ x^2 := Nat.le_self_pow (by decide) _
    omega
  · rintro ⟨_, h⟩
    refine ⟨fun x hx => ?_, h⟩
    have hl := square_le_squareSum s hx
    rw [h] at hl
    by_contra! hh
    exact (not_le_of_gt hm) (le_trans (Nat.pow_le_pow_left hh 2) hl)

theorem odd_remainder {n : ℕ} (hn : 29792 ≤ n) (ht : n < 1536^2) :
    ∃ x m : ℕ, 21600 ≤ m ∧ m < 29792 ∧ m % 2 = 1 ∧ n = x^2 + m := by
  let b := (n-21600).sqrt
  have hs := Nat.sqrt_le (n-21600)
  have ht' := Nat.lt_succ_sqrt (n-21600)
  change b*b ≤ n-21600 at hs
  change n-21600 < (b+1)*(b+1) at ht'
  have hlarge : 1 ≤ b := by
    by_contra! h
    have hb : b = 0 := by omega
    rw [hb] at ht'
    omega
  have hsmall : b ≤ 1536 := by
    by_contra! h
    have := Nat.mul_self_le_mul_self (show 1537 ≤ b by omega)
    norm_num at ht this
    omega
  let x := if (b+n) % 2 = 1 then b else b-1
  have hx : x ≤ b ∧ b ≤ x+1 ∧ (x+n)%2 = 1 := by
    dsimp [x]
    split <;> omega
  have hxs := Nat.mul_self_le_mul_self hx.1
  have hs' := Nat.mul_self_le_mul_self hx.2.1
  have : x^2 % 2 = x%2 := by
    rw [pow_two, Nat.mul_mod]
    have := Nat.mod_lt x (by decide : 0 < 2)
    rcases (by omega : x%2 = 0 ∨ x%2 = 1) with h | h <;> rw [h]
  refine ⟨x, n-x^2, ?_, ?_, ?_, ?_⟩
  · simp only [pow_two]; omega
  · nlinarith only [ht', hs', hx.1, hsmall, Nat.sub_add_cancel (by omega : 21600 ≤ n),
      Nat.sub_add_cancel (show x^2 ≤ n by nlinarith only [hxs, hs, Nat.sub_le n 21600])]
  · have hxx : x^2 ≤ n := by nlinarith only [hxs, hs, Nat.sub_le n 21600]
    omega
  · simp only [pow_two]; omega

end FiveSquares

namespace FiveSquares

open Finset

theorem rows_four_eq (w R : ℕ) : (rows w R).four = spectrum (2^w) 4 R :=
  congrArg Rows.four (rows_correct w R)

theorem rows_five_eq (w R : ℕ) : (rows w R).five = spectrum (2^w) 5 R :=
  congrArg Rows.five (rows_correct w R)

theorem four_count_digit (m : ℕ) : (rows 40 182).four / radix^m % radix = countSq 4 182 m := by
  have hb := small_sizes.1
  rw [rows_four_eq, Nat.pow_zero, spectrum_card] at hb
  rw [rows_four_eq]
  exact digit_of_sum _ squareSum _ _ hb

theorem five_count_digit (m : ℕ) : (rows 40 182).five / radix^m % radix = countSq 5 182 m := by
  have hb := small_sizes.2
  rw [rows_five_eq, Nat.pow_zero, spectrum_card] at hb
  rw [rows_five_eq]
  exact digit_of_sum _ squareSum _ _ hb

theorem count_five_small {n : ℕ} (hn : n < 29792) : countSq 5 (n+1) n ≠ 448 := by
  rw [← countSq_eq_range (R := 182) (by omega : n < 182^2), ← five_count_digit]
  exact of_decide_eq_true (checkDigits_sound _ _ check_five n (by omega))

theorem odd_digit (z B start i : ℕ) : z / B^start / (B^2)^i % B^2 / B =
    z / B^(start+(2*i).succ) % B := by
  have h (t : ℕ) : t % B^2 / B = t / B % B := by
    rw [Nat.pow_two, Nat.mod_mul_right_div_self]
  rw [h, ← Nat.pow_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem count_four_middle {m : ℕ} (hlo : 21600 ≤ m) (hhi : m < 29792) (hodd : m%2 = 1) :
    449 ≤ countSq 4 182 m := by
  let i := (m-21600)/2
  have hindex : i < 2^12 := by dsimp [i]; omega
  have he : 21600+(2*i).succ = m := by dsimp [i]; omega
  have h := checkDigits_sound _ _ check_four i hindex
  have hh := of_decide_eq_true h
  change 449 ≤ (rows 40 182).four / radix^21600 / (radix^2)^i % radix^2 / radix at hh
  rw [odd_digit, he, four_count_digit] at hh
  exact hh

theorem count_five_middle {n : ℕ} (hn : 29792 ≤ n) (ht : n < 1536^2) :
    449 ≤ countSq 5 (n+1) n := by
  obtain ⟨x, m, hlo, hhi, hodd, he⟩ := odd_remainder hn ht
  have hx : x < n+1 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) x
    omega
  have h := countSq_cons (k := 4) (m := m) (R := 182) (by omega : 182 ≤ n+1) hx
  rw [← he] at h
  exact (count_four_middle hlo hhi hodd).trans h

end FiveSquares

namespace FiveSquares

open OMA.S_oeis_a295159

def rootsOfTuple {k : ℕ} (v : Fin k → ℕ) : Sym ℕ k :=
  ⟨(List.ofFn v : Multiset ℕ),by simp⟩

theorem roots_mem {k : ℕ} (v : Fin k → ℕ) (x : ℕ) :
    x ∈ rootsOfTuple v ↔ ∃ i, v i = x := by
  change x ∈ (List.ofFn v : Multiset ℕ) ↔ _
  simp [List.mem_ofFn]

theorem roots_sum {k : ℕ} (v : Fin k → ℕ) :
    squareSum (rootsOfTuple v) = ∑ i, v i^2 := by
  simp [squareSum,rootsOfTuple,List.map_ofFn,Fin.sum_ofFn,Function.comp_def]

theorem roots_sorted {k : ℕ} (s : Sym ℕ k) :
    ∃ v : Fin k → ℕ, Monotone v ∧ rootsOfTuple v = s := by
  let L := (s : Multiset ℕ).sort (· ≤ ·)
  have len : L.length=k := by simp [L]
  have make (l : List ℕ) (n : ℕ) (hh : l.length=n) : ∃ w : Fin n → ℕ, List.ofFn w=l := by
    subst n
    exact ⟨_,List.ofFn_get l⟩
  obtain ⟨v,hv⟩ := make L k len
  refine ⟨v,List.sortedLE_ofFn_iff.mp ?_,Sym.coe_injective ?_⟩
  · rw [hv]
    exact (Multiset.pairwise_sort (s := (s : Multiset ℕ)) (r := fun a b : ℕ => a ≤ b)).sortedLE
  · change (List.ofFn v : Multiset ℕ) = (s : Multiset ℕ)
    rw [hv]
    exact Multiset.sort_eq _ _

theorem roots_unique {k : ℕ} {v w : Fin k → ℕ} (hv : Monotone v) (hw : Monotone w)
    (h : rootsOfTuple v = rootsOfTuple w) : v=w := by
  have he : (List.ofFn v : Multiset ℕ) = (List.ofFn w : Multiset ℕ) :=
    congrArg (fun s : Sym ℕ k => (s : Multiset ℕ)) h
  exact List.ofFn_injective ((Multiset.coe_eq_coe.mp he).eq_of_pairwise'
    hv.sortedLE_ofFn.pairwise hw.sortedLE_ofFn.pairwise)

theorem canonical_count (m : ℕ) : countSq 5 (m+1) m = reps m := by
  classical
  symm
  unfold reps countSq
  apply Finset.card_bij (fun v _ => rootsOfTuple v)
  · intro v hv
    obtain ⟨hb,_,hs⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_sym_iff.mpr ?_,(roots_sum v).trans hs⟩
    intro x hx
    obtain ⟨i,rfl⟩ := (roots_mem v x).mp hx
    exact Fintype.mem_piFinset.mp hb i
  · intro v hv w hw he
    exact roots_unique (Fin.monotone_iff_le_succ.mpr (Finset.mem_filter.mp hv).2.1)
      (Fin.monotone_iff_le_succ.mpr (Finset.mem_filter.mp hw).2.1) he
  · intro s hs
    obtain ⟨hb,hsum⟩ := Finset.mem_filter.mp hs
    obtain ⟨v,hmono,hv⟩ := roots_sorted s
    refine ⟨v,Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,
      Fin.monotone_iff_le_succ.mp hmono,?_⟩,hv⟩
    · intro i
      apply Finset.mem_sym_iff.mp hb
      rw [← hv]
      exact (roots_mem v _).mpr ⟨i,rfl⟩
    · rw [← roots_sum,hv]
      exact hsum

end FiveSquares

namespace FiveSquaresTail

open OMA.S_oeis_a295159

theorem prescribed_max {m x : ℕ} (hx : x^2 ≤ m) (hcover : m ≤ 2*x^2) :
    ∃ v : Fin 5 → ℕ, Monotone v ∧ (∑ i, v i ^ 2) = m ∧ v 4 = x := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (m-x^2)
  have total : a^2+b^2+c^2+d^2+x^2 = m := by omega
  let f : Fin 5 → ℕ := ![a,b,c,d,x]
  have bounded (i : Fin 5) : f i ≤ x := by
    have small : a^2+b^2+c^2+d^2 ≤ x^2 := by omega
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    fin_cases i <;> simp [f] <;> omega
  let v := f ∘ Tuple.sort f
  have mono : Monotone v := Tuple.monotone_sort f
  refine ⟨v,mono,?_,?_⟩
  · calc
      (∑ i, v i^2) = ∑ i, f i^2 := Equiv.sum_comp (Tuple.sort f) (fun i => f i^2)
      _ = m := by simpa [f,Fin.sum_univ_succ,Nat.add_assoc] using total
  · apply le_antisymm (bounded _)
    obtain ⟨i,hi⟩ := (Tuple.sort f).surjective 4
    have hl := mono (show i ≤ 4 by omega)
    change f (Tuple.sort f i) ≤ v 4 at hl
    rw [hi] at hl
    exact hl

theorem root_bounds (m : ℕ) (hm : 1536^2 ≤ m) (i : Fin 449) :
    let x := m.sqrt - 448 + i.val
    x^2 ≤ m ∧ m ≤ 2*x^2 := by
  dsimp only
  have hbig : 1536 ≤ m.sqrt := Nat.le_sqrt'.mpr hm
  have hi := i.isLt
  have hle : m.sqrt-448+i.val ≤ m.sqrt := by omega
  refine ⟨(Nat.pow_le_pow_left hle 2).trans (Nat.sqrt_le' _),?_⟩
  have hu := Nat.sqrt_le_add m
  obtain ⟨t,ht⟩ : ∃ t, m.sqrt = 1536+t := ⟨m.sqrt-1536,by omega⟩
  have hbase : 1088+t ≤ m.sqrt-448+i.val := by omega
  have hs := Nat.pow_le_pow_left hbase 2
  rw [ht] at hu
  nlinarith

theorem tail (m : ℕ) (hm : 1536^2 ≤ m) : 449 ≤ reps m := by
  classical
  have witnesses (i : Fin 449) := prescribed_max (root_bounds m hm i).1 (root_bounds m hm i).2
  choose v hmono hsum hlast using witnesses
  have inj : Set.InjOn v (Finset.univ : Finset (Fin 449)) := by
    intro i _ j _ heq
    have h := congrFun heq 4
    rw [hlast,hlast] at h
    exact Fin.ext (by omega)
  unfold reps
  have le := Finset.card_le_card_of_injOn v (t :=
    (Fintype.piFinset fun _ : Fin 5 => Finset.range (m+1)).filter
      (fun w => (∀ i : Fin 4, w i.castSucc ≤ w i.succ) ∧ ∑ i, w i ^ 2 = m)) (by
    intro i _
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun j => ?_), fun j => hmono i Fin.castSucc_lt_succ.le, hsum i⟩
    have hj := hmono i (show j ≤ 4 by omega)
    rw [hlast] at hj
    have hbound := Nat.sqrt_le_self m
    have hbig : 1536 ≤ m.sqrt := Nat.le_sqrt'.mpr hm
    have hi := i.isLt
    exact Finset.mem_range.mpr (by omega)) inj
  simpa using le

end FiveSquaresTail

theorem OMA.solution : type_of% @OMA.S_oeis_a295159.main := by
  intro n
  by_cases hs : n < 29792
  · rw [← FiveSquares.canonical_count]
    exact FiveSquares.count_five_small hs
  by_cases ht : n < 1536^2
  · rw [← FiveSquares.canonical_count]
    have h := FiveSquares.count_five_middle (by omega) ht
    omega
  · have h := FiveSquaresTail.tail n (by omega)
    omega
