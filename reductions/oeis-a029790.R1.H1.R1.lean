import OMAReductions.R_oeis_a029790_R1
import Mathlib.Data.Nat.Log

/-! A trailing block fixes the corresponding decimal places of both powers.
A leading block puts each power in an interval. Testing both ends of the
number excludes 98 complete digit alphabets, at every decimal length. -/
namespace OMA.R_oeis_a029790_R1_H1_R1

open OMA.S_oeis_a029790
open OMA.R_oeis_a029790_R1

private def known : List ℕ :=
  [2, 3, 7, 8, 22, 47, 53, 77, 92, 157, 187, 188, 192, 552, 558, 577, 707,
   772, 922, 2522, 8338, 17177, 66888, 575757, 929522, 1717177, 8888588]

/-- The sorted list of decimal digits that occur in n. -/
private def alphabet (n : ℕ) : List ℕ :=
  (List.range 10).filter fun d => (Nat.digits 10 n).contains d

private theorem mem_alphabet (n d : ℕ) : d ∈ alphabet n ↔ d ∈ Nat.digits 10 n := by
  simp only [alphabet, List.mem_filter, List.mem_range, List.contains_iff_mem]
  exact ⟨And.right, fun h => ⟨Nat.digits_lt_base (by decide) h,h⟩⟩

private theorem size_alphabet (n : ℕ) : (alphabet n).length = (Nat.digits 10 n).toFinset.card := by
  have h : (alphabet n).toFinset = (Nat.digits 10 n).toFinset := by
    ext d; simpa only [List.mem_toFinset] using mem_alphabet n d
  rw [← h, alphabet, List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]

/-- If lo and hi have a common decimal prefix containing a digit in D,
every integer in the closed interval has that digit. -/
private def collision (D : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, lo, hi => lo != 0 && ((lo == hi && D.contains (lo%10)) ||
        collision D f (lo/10) (hi/10))

private theorem collision_sound {D : List ℕ} {f lo hi a : ℕ}
    (hl : lo ≤ a) (hh : a ≤ hi) (ok : collision D f lo hi = true) :
    ∃ d ∈ D, d ∈ Nat.digits 10 a := by
  induction f generalizing lo hi a with
  | zero => contradiction
  | succ f ih =>
    change (_ && (_ || _)) = true at ok
    obtain ⟨hn, cases⟩ := Bool.and_eq_true_iff.mp ok
    have hn' : lo ≠ 0 := bne_iff_ne.mp hn
    have ha : 0 < a := by omega
    rcases Bool.or_eq_true_iff.mp cases with same | further
    · obtain ⟨eqs, hd⟩ := Bool.and_eq_true_iff.mp same
      have he : lo = hi := of_decide_eq_true eqs
      have : a = lo := by omega
      subst a
      exact ⟨lo%10, List.contains_iff_mem.mp hd, by rw [Nat.digits_def' (by decide) ha]; simp⟩
    · obtain ⟨d,hd,hmem⟩ := ih (Nat.div_le_div_right hl) (Nat.div_le_div_right hh) further
      exact ⟨d, hd, by rw [Nat.digits_def' (by decide) ha]; exact List.mem_cons_of_mem _ hmem⟩

private def terminate (D : List ℕ) (v : ℕ) : Bool :=
  known.contains v || collision D 48 (v^2) (v^2) || collision D 48 (v^3) (v^3)

private theorem terminate_sound {n : ℕ} (h : qualifies n) (ok : terminate (alphabet n) n = true) :
    n ∈ known := by
  rcases Bool.or_eq_true_iff.mp ok with left | cube
  · rcases Bool.or_eq_true_iff.mp left with listed | square
    · exact List.contains_iff_mem.mp listed
    · obtain ⟨d, hd, hm⟩ := collision_sound (le_refl _) (le_refl _) square
      exact ((h.2 d ((mem_alphabet n d).mp hd)).1 hm).elim
  · obtain ⟨d, hd, hm⟩ := collision_sound (le_refl _) (le_refl _) cube
    exact ((h.2 d ((mem_alphabet n d).mp hd)).2 hm).elim

private def suffix (D : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, place, r => D.all fun d =>
      let v := r+place*d
      D.contains (v^2/place%10) || D.contains (v^3/place%10) ||
        ((decide (v < place) || terminate D v) && suffix D f (place*10) v)

private theorem suffix_sound {n : ℕ} (h : qualifies n) (f j : ℕ) (bound : 10^j ≤ n)
    (ok : suffix (alphabet n) f (10^j) (n%10^j) = true) : n ∈ known := by
  induction f generalizing j with
  | zero => contradiction
  | succ f ih =>
    let D := alphabet n
    let d := n/10^j%10
    let v := n%(10^j*10)
    have hd : d ∈ D := (mem_alphabet n d).mpr (digit_at_mem j n bound)
    have hb := List.all_eq_true.mp ok d hd
    change ((_ || _) || ((_ || _) && _)) = true at hb
    have expand : n%10^j + 10^j*d = v := Nat.mod_mul.symm
    rw [expand] at hb
    have no (e : ℕ) (he : e = 2 ∨ e = 3) : v^e/10^j%10 ∉ alphabet n := by
      rw [show v^e/10^j%10 = n^e/10^j%10 from suffix_digit n j e]
      intro hin
      have hx := h.2 _ ((mem_alphabet n _).mp hin)
      rcases he with rfl | rfl
      · exact hx.1 (digit_at_mem j _ (bound.trans (Nat.le_pow (by decide))))
      · exact hx.2 (digit_at_mem j _ (bound.trans (Nat.le_pow (by decide))))
    simp only [List.contains_eq_mem, decide_eq_false (no 2 (Or.inl rfl)),
      decide_eq_false (no 3 (Or.inr rfl)), Bool.false_or, Bool.and_eq_true] at hb
    by_cases short : n < 10^j*10
    · have hv : v = n := Nat.mod_eq_of_lt short
      rw [hv] at hb
      exact terminate_sound h ((Bool.or_eq_true_iff.mp hb.1).resolve_left (by simp [Nat.not_lt.mpr bound]))
    · exact ih (j+1) (by simpa [pow_succ] using Nat.le_of_not_gt short)
        (by simpa [pow_succ, v] using hb.2)

private def leading (D : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, a =>
    collision D 48 (a^2) ((a+1)^2-1) || collision D 48 (a^3) ((a+1)^3-1) ||
      (terminate D a && D.all fun d => leading D f (10*a+d))

private theorem leading_collision {n : ℕ} (h : qualifies n) (j e : ℕ) (he : e=2 ∨ e=3) :
    collision (alphabet n) 48 ((n/10^j)^e) ((n/10^j+1)^e-1) ≠ true := by
  intro bad
  let a := n/10^j
  have hm : a*10^j ≤ n := Nat.div_mul_le_self _ _
  have h1 : n < (a+1)*10^j := (Nat.div_lt_iff_lt_mul (by positivity : 0<10^j)).mp (by omega)
  have hp : 0 < e := by omega
  have lo : a^e ≤ n^e/10^(j*e) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    simpa [pow_mul, mul_pow] using Nat.pow_le_pow_left hm e
  have hi : n^e/10^(j*e) ≤ (a+1)^e-1 := by
    have hh : n^e/10^(j*e) < (a+1)^e := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      simpa [pow_mul, mul_pow] using Nat.pow_lt_pow_left h1 hp.ne'
    omega
  obtain ⟨d, hd, hm'⟩ := collision_sound lo hi bad
  have hm'' := (digits_after (n^e) (j*e)).subset hm'
  have forbid := h.2 d ((mem_alphabet n d).mp hd)
  rcases he with rfl | rfl
  · exact forbid.1 hm''
  · exact forbid.2 hm''

private theorem leading_sound {n : ℕ} (h : qualifies n) (f j : ℕ) (bound : 10^j ≤ n)
    (ok : leading (alphabet n) f (n/10^j) = true) : n ∈ known := by
  induction f generalizing j with
  | zero => contradiction
  | succ f ih =>
    change ((_ || _) || (_ && _)) = true at ok
    rcases Bool.or_eq_true_iff.mp ok with clash | cont
    · rcases Bool.or_eq_true_iff.mp clash with hs | hc
      · exact (leading_collision h j 2 (Or.inl rfl) hs).elim
      · exact (leading_collision h j 3 (Or.inr rfl) hc).elim
    · obtain ⟨hstop,hnext⟩ := Bool.and_eq_true_iff.mp cont
      cases j with
      | zero => exact terminate_sound h (by simpa using hstop)
      | succ j =>
        have bound' : 10^j ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_succ j)).trans bound
        have hd := (mem_alphabet n _).mpr (digit_at_mem j n bound')
        have step := List.all_eq_true.mp hnext _ hd
        have expand : 10*(n/10^(j+1)) + n/10^j%10 = n/10^j := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_add_mod _ _
        exact ih j bound' (by simpa only [expand] using step)

/-- The remaining two-digit alphabets. -/
private def pairs : List (List ℕ) := [
  [0, 7], [0, 8], [1, 2], [1, 7], [1, 8],
  [2, 5], [2, 6], [2, 7], [3, 8], [4, 7],
  [5, 7], [5, 8], [6, 8], [7, 8]]

/-- The remaining three-digit alphabets. -/
private def triples : List (List ℕ) := [
  [0, 1, 2], [0, 1, 3], [0, 1, 7], [0, 1, 8], [0, 2, 6],
  [0, 2, 7], [0, 2, 9], [0, 3, 8], [0, 4, 7], [0, 5, 8],
  [0, 6, 7], [0, 6, 8], [0, 7, 8], [0, 8, 9], [1, 2, 3],
  [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 9], [1, 3, 4],
  [1, 3, 8], [1, 4, 7], [1, 5, 7], [1, 5, 8], [1, 6, 7],
  [1, 6, 8], [1, 7, 8], [1, 8, 9], [2, 3, 5], [2, 3, 6],
  [2, 3, 7], [2, 3, 9], [2, 5, 6], [2, 5, 7], [2, 5, 9],
  [2, 6, 7], [2, 6, 9], [2, 7, 8], [2, 7, 9], [3, 4, 5],
  [3, 5, 6], [3, 5, 8], [3, 6, 8], [3, 8, 9], [4, 5, 7],
  [4, 6, 7], [4, 7, 8], [5, 6, 7], [5, 6, 8], [5, 7, 8],
  [5, 8, 9], [6, 7, 8], [6, 8, 9]]

private def certified (D : List ℕ) : Bool :=
  suffix D 7 1 0 || D.all fun d => d == 0 || leading D 14 d

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem classified : (List.range 10).sublists.all (fun D =>
    decide (D.length < 2 ∨ 3 < D.length) || pairs.contains D || triples.contains D ||
      certified D) = true := by
  apply all_halves 512
  all_goals apply all_halves 256
  all_goals apply all_halves 128
  all_goals apply all_halves 64
  all_goals dsimp only [certified, pairs, triples]
  all_goals as_aux_lemma => decide +kernel

/-- Every qualifying number using two or three digits is already on the
published list or uses one of the surviving alphabets. -/
theorem restrict_alphabet (n : ℕ) (hq : qualifies n)
    (h₂ : 2 ≤ (alphabet n).length) (h₃ : (alphabet n).length ≤ 3) :
    n ∈ known ∨ alphabet n ∈ pairs ∨ alphabet n ∈ triples := by
  have hm : alphabet n ∈ (List.range 10).sublists := List.mem_sublists.mpr List.filter_sublist
  have ok := List.all_eq_true.mp classified (alphabet n) hm
  have hn : ¬ ((alphabet n).length < 2 ∨ 3 < (alphabet n).length) := by omega
  simp only [decide_eq_false hn, Bool.false_or, Bool.or_eq_true,
    List.contains_iff_mem] at ok
  rcases ok with (a | b) | cert
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr b)
  left
  rcases Bool.or_eq_true_iff.mp cert with trail | front
  · exact suffix_sound hq 7 0 (by have := hq.1; simp; omega) (by simpa only [pow_zero,Nat.mod_one] using trail)
  · let j := Nat.log 10 n
    have lb : 10^j ≤ n := Nat.pow_log_le_self 10 hq.1.ne'
    have ub : n/10^j < 10 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by simpa [j, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) n)
    have pos : 0 < n/10^j := Nat.div_pos_iff.mpr ⟨by positivity, lb⟩
    have hd : n/10^j ∈ alphabet n := (mem_alphabet n _).mpr (by
      simpa [Nat.mod_eq_of_lt ub] using digit_at_mem j n lb)
    have next := List.all_eq_true.mp front _ hd
    exact leading_sound hq 14 j lb ((Bool.or_eq_true_iff.mp next).resolve_left (by simp [pos.ne']))

def H1 : Prop := ∀ n : ℕ, qualifies n →
    (List.range 10).filter (fun d => (Nat.digits 10 n).contains d) ∈ [
  [0, 7], [0, 8], [1, 2], [1, 7], [1, 8],
  [2, 5], [2, 6], [2, 7], [3, 8], [4, 7],
  [5, 7], [5, 8], [6, 8], [7, 8]] →
    n ∈ ([2, 3, 7, 8, 22, 47, 53, 77, 92, 157, 187, 188, 192, 552, 558, 577, 707,
   772, 922, 2522, 8338, 17177, 66888, 575757, 929522, 1717177, 8888588] : List ℕ)

def H2 : Prop := ∀ n : ℕ, qualifies n →
    (List.range 10).filter (fun d => (Nat.digits 10 n).contains d) ∈ [
  [0, 1, 2], [0, 1, 3], [0, 1, 7], [0, 1, 8], [0, 2, 6],
  [0, 2, 7], [0, 2, 9], [0, 3, 8], [0, 4, 7], [0, 5, 8],
  [0, 6, 7], [0, 6, 8], [0, 7, 8], [0, 8, 9], [1, 2, 3],
  [1, 2, 5], [1, 2, 6], [1, 2, 7], [1, 2, 9], [1, 3, 4],
  [1, 3, 8], [1, 4, 7], [1, 5, 7], [1, 5, 8], [1, 6, 7],
  [1, 6, 8], [1, 7, 8], [1, 8, 9], [2, 3, 5], [2, 3, 6],
  [2, 3, 7], [2, 3, 9], [2, 5, 6], [2, 5, 7], [2, 5, 9],
  [2, 6, 7], [2, 6, 9], [2, 7, 8], [2, 7, 9], [3, 4, 5],
  [3, 5, 6], [3, 5, 8], [3, 6, 8], [3, 8, 9], [4, 5, 7],
  [4, 6, 7], [4, 7, 8], [5, 6, 7], [5, 6, 8], [5, 7, 8],
  [5, 8, 9], [6, 7, 8], [6, 8, 9]] →
    n ∈ ([2, 3, 7, 8, 22, 47, 53, 77, 92, 157, 187, 188, 192, 552, 558, 577, 707,
   772, 922, 2522, 8338, 17177, 66888, 575757, 929522, 1717177, 8888588] : List ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a029790_R1.H1 := by
  intro p t n h lo hi
  rw [← size_alphabet n] at lo hi
  rcases restrict_alphabet n h lo hi with done | pair | triple
  · exact done
  · exact p n h pair
  · exact t n h triple

end OMA.R_oeis_a029790_R1_H1_R1
