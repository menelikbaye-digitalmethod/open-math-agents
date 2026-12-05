import OMAReductions.R_oeis_a029790_R1_H2_R1
import Mathlib.Data.Nat.Log

/-! The prefix/suffix induction adapts @Cameron-Lyons, PR #114608.
The placewise digit-range certificate and the four/five-digit classification are new. -/
namespace AlphaFourFive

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

/-- At some decimal position, every attainable digit lies in D. -/
private def collision (D : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, lo, hi => lo != 0 &&
      ((decide (hi-lo < D.length) && (List.range (hi-lo+1)).all (fun j => D.contains ((lo+j)%10))) ||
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
    rcases Bool.or_eq_true_iff.mp cases with all | later
    · have w := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 (a-lo) (List.mem_range.mpr (by omega))
      rw [show lo+(a-lo)=a by omega] at w
      exact ⟨a%10,List.contains_iff_mem.mp w,by rw [Nat.digits_def' (by decide) ha]; simp⟩
    · obtain ⟨d,hd,hmem⟩ := ih (Nat.div_le_div_right hl) (Nat.div_le_div_right hh) later
      exact ⟨d,hd,by rw [Nat.digits_def' (by decide) ha]; exact List.mem_cons_of_mem _ hmem⟩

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

private def survivors : List ℕ := [
    15, 27, 39, 43, 45, 46, 58, 59, 71, 77, 78, 79, 106, 108, 110,
    135, 141, 142, 143, 163, 165, 166, 167, 172, 174, 178, 195, 197, 198, 199,
    204, 205, 206, 209, 210, 225, 226, 227, 228, 230, 240, 242, 267, 271, 282,
    291, 297, 298, 299, 300, 302, 312, 314, 323, 329, 330, 331, 353, 354, 360,
    361, 362, 364, 387, 390, 401, 402, 403, 404, 406, 417, 418, 419, 420, 422,
    432, 433, 434, 436, 449, 450, 451, 464, 465, 466, 480, 482, 496, 519, 525,
    526, 527, 549, 550, 551, 556, 557, 558, 581, 582, 588, 589, 590, 612, 614,
    620, 646, 652, 654, 676, 677, 678, 684, 708, 709, 710, 716, 740, 771, 777,
    801, 802, 803, 809, 833, 834, 835, 840, 842, 864, 865, 866, 897, 898, 899,
    928, 992]
private def leadingMasks : List ℕ := [
    30, 31, 47, 62, 102, 147, 211, 481, 583, 645, 647, 653, 778, 779, 808,
    810, 841, 872, 929, 960, 962]
private def mask (D : List ℕ) := (D.map (fun d => 2^d)).sum
private def certified (D : List ℕ) : Bool :=
  if leadingMasks.contains (mask D) then D.all fun d => d == 0 || leading D 18 d
  else suffix D 14 1 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem classified : (List.range 10).sublists.all (fun D =>
    decide (D.length < 4 ∨ 5 < D.length) || survivors.contains (mask D) || certified D) = true := by
  apply all_halves 512
  all_goals apply all_halves 256
  all_goals apply all_halves 128
  all_goals apply all_halves 64
  all_goals apply all_halves 32
  all_goals dsimp only [certified,leadingMasks,survivors]
  all_goals as_aux_lemma => decide +kernel

theorem restrict : OMA.R_oeis_a029790_R1_H2_R1.H1 := by
  intro n hq lo hi
  rw [←size_alphabet n] at lo hi
  let D := alphabet n
  have valid := List.all_eq_true.mp classified D (List.mem_sublists.mpr List.filter_sublist)
  change 4 ≤ D.length at lo
  change D.length ≤ 5 at hi
  simp only [decide_eq_false (show ¬(D.length < 4 ∨ 5 < D.length) by omega),
    Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at valid
  change mask D ∈ survivors
  rcases valid with kept | cert
  · exact kept
  have listed : n ∈ known := by
    unfold certified at cert
    split at cert
    · let j := Nat.log 10 n
      have lb : 10^j ≤ n := Nat.pow_log_le_self 10 hq.1.ne'
      have ub : n/10^j < 10 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        (by simpa [j, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) n)
      have pos : 0 < n/10^j := Nat.div_pos_iff.mpr ⟨by positivity, lb⟩
      have hd : n/10^j ∈ alphabet n := (mem_alphabet n _).mpr (by
        simpa [Nat.mod_eq_of_lt ub] using digit_at_mem j n lb)
      have next := List.all_eq_true.mp cert _ hd
      exact leading_sound hq 18 j lb ((Bool.or_eq_true_iff.mp next).resolve_left (by simp [pos.ne']))
    · exact suffix_sound hq 14 0 (by have := hq.1; simp; omega) (by simpa only [pow_zero,Nat.mod_one] using cert)
  have few : known.all (fun v => decide ((alphabet v).length < 4)) = true := by decide +kernel
  have lt := of_decide_eq_true ((List.all_eq_true.mp few) n listed)
  exact (show False by change (alphabet n).length < 4 at lt; change 4 ≤ (alphabet n).length at lo; omega).elim

end AlphaFourFive

theorem OMA.solution : OMA.R_oeis_a029790_R1_H2_R1.H1 := AlphaFourFive.restrict
