import OMAReductions.R_OeisA7406_conjecture_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree

/-!
# Extend the prime-wise Wolstenholme exclusion through 17000

The simultaneous modular numerator scan covers all leading digits for primes
through 17000 except 7 and 16843. The existing argument handles 7. At 16843
the only positive single digits with square-divisible numerators are 8421
and 16842. The complete-block identity reduces checking their 16843 children
to two short residue scans. No child has a square-divisible numerator. The
parent condition therefore excludes cubes at every depth for this prime.

The prime-wise induction and simultaneous sieve adapt the merged R1.H2.R2
by @marcusbuffett. The complete-block congruence adapts @William7743's
independently checked argument in PR #142085. The checked exceptional-prime
scan and rational bridge are new here.
-/

namespace WolstCompleteBlock

open Finset

/-- Closed expression for the unit terms in all the complete blocks and the final digit. -/
private def CompleteBlockExpansion : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → ∀ t r : ℕ, r < p →
    let S (k n : ℕ) : ℚ := ∑ i ∈ range n, 1 / ((i:ℚ)+1)^k
    let T := (t : ℚ)
    let P := (p : ℚ)
    let full := T*S 2 (p-1)
    let tail := S 2 r - 2*(T*P)*S 3 r + 3*(T*P)^2*S 4 r
    ∃ e : ℚ, ¬ p ∣ e.den ∧ S 2 (t*p+r) = S 2 t/P^2 + full + tail + P^3*e

/-- Exact Taylor remainder for one denominator prime to the block length. -/
theorem inverse_square_block {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p)
    (j : ℕ) :
    ∃ q : ℚ, (¬ p ∣ q.den) ∧
      (1 : ℚ) / ((j : ℚ) * p + i)^2 =
        1 / (i : ℚ)^2 - 2 * ((j : ℚ) * p) / (i : ℚ)^3 +
        3 * ((j : ℚ) * p)^2 / (i : ℚ)^4 + (p : ℚ)^3 * q := by
  let d : ℕ := i^4 * (j*p+i)^2
  let n : ℕ := j^3 * (4*i+3*j*p)
  have hn : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt hi hip
  have hb : ¬ p ∣ j*p+i := by
    intro h
    exact hn ((Nat.dvd_add_iff_right (dvd_mul_left p j)).mpr h)
  have hd : ¬ p ∣ d := by
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hn (hp.dvd_of_dvd_pow h)
    · exact hb (hp.dvd_of_dvd_pow h)
  have hd0 : (d : ℚ) ≠ 0 := by dsimp [d]; positivity
  refine ⟨(-(n : ℚ)) * (d : ℚ)⁻¹, ?_, ?_⟩
  · intro h
    have hprod := h.trans (Rat.mul_den_dvd (-(n : ℚ)) ((d : ℚ)⁻¹))
    rw [Rat.den_inv_of_ne_zero hd0] at hprod
    exact hd (by simpa using hprod)
  · have hi0 : (i : ℚ) ≠ 0 := by positivity
    have hb0 : (j : ℚ) * p + i ≠ 0 := by positivity
    dsimp [n, d]
    push_cast
    field_simp [hi0, hb0]
    ring

/-- All complete blocks collapse to three moments of a single period. -/
private theorem block_expansion_raw :
  ∀ p : ℕ, p.Prime → ∀ t r : ℕ, r < p →
    let S (k n : ℕ) : ℚ := ∑ i ∈ range n, 1 / ((i:ℚ)+1)^k
    let T := (t : ℚ)
    let P := (p : ℚ)
    let full := T*S 2 (p-1) - P*T*(T-1)*S 3 (p-1) +
      P^2*T*(T-1)*(2*T-1)/2*S 4 (p-1)
    let tail := S 2 r - 2*(T*P)*S 3 r + 3*(T*P)^2*S 4 r
    ∃ e : ℚ, ¬ p ∣ e.den ∧ S 2 (t*p+r) = S 2 t/P^2 + full + tail + P^3*e := by
  intro p hp t r hr
  let S (k n : ℕ) : ℚ := ∑ i ∈ range n, 1 / ((i:ℚ)+1)^k
  let F (j n : ℕ) := S 2 n - 2*((j:ℚ)*p)*S 3 n + 3*((j:ℚ)*p)^2*S 4 n
  let G (j : ℕ) := (j:ℚ)*S 2 (p-1) - (p:ℚ)*j*(j-1:ℚ)*S 3 (p-1) +
    (p:ℚ)^2*j*(j-1:ℚ)*(2*j-1:ℚ)/2*S 4 (p-1)
  have succS (k n : ℕ) : S k (n+1) = S k n + 1/((n:ℚ)+1)^k := sum_range_succ _ _
  have addGood (a b : ℚ) (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a+b).den :=
    fun h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb
  have tail (j n : ℕ) (hn : n < p) : ∃ e : ℚ, ¬ p ∣ e.den ∧
      S 2 (j*p+n) = S 2 (j*p) + F j n + (p:ℚ)^3*e := by
    induction n with
    | zero => exact ⟨0,by simpa using hp.not_dvd_one,by simp [F,S]⟩
    | succ n ih =>
      obtain ⟨e,he,eq⟩ := ih (by omega)
      obtain ⟨d,hd,digit⟩ := inverse_square_block (i:=n+1) hp (by omega) hn j
      push_cast at digit
      refine ⟨e+d,addGood _ _ he hd,?_⟩
      rw [← Nat.add_assoc, succS, eq]
      push_cast
      rw [show (j:ℚ)*p+n+1 = (j:ℚ)*p+(n+1) by ring,digit]
      simp only [F,succS]
      ring
  have full (j : ℕ) : ∃ e : ℚ, ¬ p ∣ e.den ∧
      S 2 (j*p) = S 2 j/(p:ℚ)^2 + G j + (p:ℚ)^3*e := by
    induction j with
    | zero => exact ⟨0,by simpa using hp.not_dvd_one,by simp [S,G]⟩
    | succ j ih =>
      obtain ⟨a,ha,eq⟩ := ih
      obtain ⟨b,hb,bl⟩ := tail j (p-1) (by have := hp.pos; omega)
      refine ⟨a+b,addGood _ _ ha hb,?_⟩
      have idx : (j+1)*p = (j*p+(p-1))+1 := by rw [Nat.succ_mul]; have := hp.pos; omega
      have idxQ : ((j*p+(p-1):ℕ):ℚ)+1 = ((j:ℚ)+1)*p := by
        exact_mod_cast idx.symm
      rw [idx,succS,bl,eq,idxQ,succS]
      simp only [G,F,Nat.cast_add,Nat.cast_one,mul_pow,div_mul_eq_div_div,one_div]
      ring
  obtain ⟨a,ha,eq⟩ := full t
  obtain ⟨b,hb,bl⟩ := tail t r hr
  exact ⟨a+b,addGood _ _ ha hb,by change S 2 (t*p+r) = S 2 t/(p:ℚ)^2 + G t + F t r + (p:ℚ)^3*(a+b); rw [bl,eq]; ring⟩

private theorem numerator_congr {p : ℕ} (hp : p.Prime) (x y e : ℚ)
    (he : ¬ p ∣ e.den) (h : x = y + (p : ℚ)^3 * e) :
    p^3 ∣ x.num.natAbs ↔ p^3 ∣ y.num.natAbs := by
  have step (a b : ℚ) (s : ℤ)
      (hab : a = b + (s : ℚ) * (p : ℚ)^3 * e)
      (hb : p^3 ∣ b.num.natAbs) : p^3 ∣ a.num.natAbs := by
    have hpb : p ∣ b.num.natAbs := dvd_trans
      (show p ∣ p^3 by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ 3 by decide)) hb
    have hbd : ¬ p ∣ b.den := by
      intro hpd
      have hg := Nat.dvd_gcd hpb hpd
      rw [b.reduced.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    have hc : (p^3).Coprime (b.den * e.den) :=
      ((hp.coprime_iff_not_dvd.mpr hbd).mul_right
        (hp.coprime_iff_not_dvd.mpr he)).pow_left _
    have ha0 : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have hb0 : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
    have he0 : (e.den : ℚ) ≠ 0 := by exact_mod_cast e.den_ne_zero
    have hcross :
        a.num * ((b.den : ℤ) * (e.den : ℤ)) =
          b.num * (a.den : ℤ) * (e.den : ℤ) +
          s * (p : ℤ)^3 * e.num * (a.den : ℤ) * (b.den : ℤ) := by
      have hh := a.num_div_den.trans (hab.trans (congrArg₂ (· + ·)
        b.num_div_den.symm (congrArg (fun z : ℚ => (s : ℚ) * (p : ℚ)^3 * z)
          e.num_div_den.symm)))
      have hq :
          (a.num : ℚ) * ((b.den : ℚ) * (e.den : ℚ)) =
            (b.num : ℚ) * (a.den : ℚ) * (e.den : ℚ) +
            (s : ℚ) * (p : ℚ)^3 * (e.num : ℚ) * (a.den : ℚ) * (b.den : ℚ) := by
        field_simp [ha0, hb0, he0] at hh ⊢
        linear_combination hh
      exact_mod_cast hq
    have hbz : (p : ℤ)^3 ∣ b.num := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
      exact hb
    have hz : (p : ℤ)^3 ∣ a.num * ((b.den : ℤ) * (e.den : ℤ)) := by
      rw [hcross]
      apply dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hbz _) _)
      exact ⟨s * e.num * (a.den : ℤ) * (b.den : ℤ), by ring⟩
    apply hc.dvd_of_dvd_mul_right
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hz
  constructor
  · apply step y x (-1)
    push_cast
    linear_combination -h
  · apply step x y 1
    simpa using h

private theorem moment_eq (k n : ℕ) :
    (∑ i ∈ range n, 1/((i:ℚ)+1)^k) = (∑ i ∈ Icc 1 n, 1/(i:ℚ)^k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),
      sum_insert (by simp),sum_range_succ,ih,add_comm]
    push_cast
    rfl

private theorem a_eq (n : ℕ) :
    OeisA7406.a n = (∑ i ∈ range n, 1 / ((i:ℚ)+1)^2).num.natAbs := by
  rw [moment_eq]; rfl

theorem block_num_dvd_and_den {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 0 < k) (hkp : k < p - 1) :
    p ∣ (∑ i ∈ Icc 1 (p-1), (1 : ℚ) / (i : ℚ)^k).num.natAbs ∧
    ¬ p ∣ (∑ i ∈ Icc 1 (p-1), (1 : ℚ) / (i : ℚ)^k).den := by
  let Res (x : ℚ) (z : ZMod p) : Prop :=
    ¬ p ∣ x.den ∧ (x : ZMod p) = z
  have res_add {x y : ℚ} {a b : ZMod p} (hx : Res x a) (hy : Res y b) :
      Res (x+y) (a+b) := by
    refine ⟨fun hd => (Fact.out : p.Prime).dvd_mul.mp (hd.trans (Rat.add_den_dvd x y)) |>.elim hx.1 hy.1, ?_⟩
    rw [Rat.cast_add_of_ne_zero (by simpa [ZMod.natCast_eq_zero_iff] using hx.1)
      (by simpa [ZMod.natCast_eq_zero_iff] using hy.1), hx.2, hy.2]
  have res_term {i : ℕ} (hi : ¬ p ∣ i) :
      Res ((1:ℚ) / (i:ℚ)^k) (((i:ZMod p)⁻¹)^k) := by
    have hip : (i : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hi
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    have eq : (1:ℚ) / (i:ℚ)^k = ((i^k:ℕ):ℚ)⁻¹ := by push_cast; rw [one_div]
    rw [eq]
    refine ⟨?_, ?_⟩
    · rw [Rat.den_inv_of_ne_zero (by positivity)]
      simpa using (show ¬ p ∣ i^k from fun d => hi ((Fact.out : p.Prime).dvd_of_dvd_pow d))
    · rw [Rat.cast_inv_of_ne_zero (q := ((i^k:ℕ):ℚ)) (by simpa using pow_ne_zero k hip)]
      simp [inv_pow]
  have hsum (s : Finset ℕ) (hs : ∀ i ∈ s, ¬p ∣ i) :
      Res (∑ i ∈ s, (1:ℚ) / (i:ℚ)^k) (∑ i ∈ s, ((i:ZMod p)⁻¹)^k) := by
    induction s using Finset.induction_on with
    | empty => simp [Res, (Fact.out : p.Prime).not_dvd_one]
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact res_add (res_term (hs i (mem_insert_self _ _)))
        (ih (fun j hj => hs j (mem_insert_of_mem hj)))
  have z : ∑ i ∈ range p, ((i:ZMod p)⁻¹)^k = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have eqf (i : Fin p) : (ZMod.finEquiv p i : ZMod p) = (i.val : ZMod p) := by
      cases p with
      | zero => omega
      | succ p => exact (Fin.cast_val_eq_self _).symm
    simp_rw [← eqf]
    calc
      _ = ∑ v : ZMod p, v⁻¹^k := Equiv.sum_comp (ZMod.finEquiv p).toEquiv _
      _ = ∑ v : ZMod p, v^k := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun v => v^k)
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have he : insert 0 (Icc 1 (p-1)) = range p := by
    ext i
    simp only [mem_insert, mem_Icc, mem_range]
    omega
  rw [← he, sum_insert (by simp), Nat.cast_zero, inv_zero, zero_pow hk.ne', zero_add] at z
  obtain ⟨hd, hz⟩ := hsum (Icc 1 (p-1)) (fun i hi hd =>
    (show ¬ p ≤ i by have := (mem_Icc.mp hi).2; omega)
      (Nat.le_of_dvd (mem_Icc.mp hi).1 hd))
  rw [z, Rat.cast_def, div_eq_zero_iff] at hz
  have hd' := (ZMod.natCast_eq_zero_iff ..).not.mpr hd
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hz.resolve_right hd')
  exact ⟨by simpa [← Int.natCast_dvd] using hv, hd⟩


private theorem frac_den {p d : ℕ} (hd : ¬ p ∣ d) (n : ℤ) :
    ¬ p ∣ ((n : ℚ) / (d : ℚ)).den := by
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by rintro rfl; simp at hd)
  rw [div_eq_mul_inv]
  intro h
  have hh := h.trans (Rat.mul_den_dvd (n : ℚ) (d : ℚ)⁻¹)
  rw [Rat.den_inv_of_ne_zero hd0] at hh
  exact hd (by simpa using hh)

theorem block_p_factor {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : 0 < k) (hkp : k < p-1) :
    ∃ q : ℚ, (¬ p ∣ q.den) ∧
      (∑ i ∈ Icc 1 (p-1), (1 : ℚ) / (i : ℚ)^k) = (p : ℚ) * q := by
  let x : ℚ := ∑ i ∈ Icc 1 (p-1), (1 : ℚ) / (i : ℚ)^k
  obtain ⟨hn, hd⟩ := block_num_dvd_and_den hk hkp
  have hh : (p : ℤ) ∣ x.num := by simpa [Int.natCast_dvd, x] using hn
  obtain ⟨n, he⟩ := hh
  refine ⟨(n : ℚ) / (x.den : ℚ), frac_den hd n, ?_⟩
  change x = _
  conv_lhs => rw [← Rat.num_div_den x, he]
  push_cast
  ring


private theorem add_den_prime {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x+y).den :=
  fun hd => (hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd x y))).elim hx hy

private theorem sum_den_prime {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den := by
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact add_den_prime hp (hf i (mem_insert_self _ _))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem block_cubic_factor {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) :
    ∃ q : ℚ, (¬ p ∣ q.den) ∧
      (∑ i ∈ Icc 1 (p-1), (1 : ℚ) / (i : ℚ)^3) = (p : ℚ)^2 * q := by
  have hp : p.Prime := Fact.out
  let s := Icc 1 (p-1)
  let f (i : ℕ) : ℚ := 1 / (i : ℚ)^3
  let g (i : ℕ) : ℚ := 1 / (i : ℚ)^4
  let n (i : ℕ) : ℤ := 6 * (i : ℤ)^2 - 8 * (p : ℤ) * i + 3 * (p : ℤ)^2
  let d (i : ℕ) := i^4 * (p-i)^3
  let r (i : ℕ) : ℚ := (n i : ℚ) / (d i : ℚ)
  have hm {i : ℕ} (hi : i ∈ s) : 0 < i ∧ i < p := by
    have hh := mem_Icc.mp hi
    omega
  have href {i : ℕ} (hi : i ∈ s) : p-i ∈ s := by
    have := hm hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsym : ∑ i ∈ s, f (p-i) = ∑ i ∈ s, f i := by
    refine Finset.sum_bij (fun i _ => p-i) (fun i hi => href hi) ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj hij
      have := hm hi
      have := hm hj
      omega
    · intro i hi
      have := hm hi
      exact ⟨p-i, href hi, by omega⟩
  have hterm (i : ℕ) (hi : i ∈ s) :
      f i + f (p-i) + 3 * (p : ℚ) * g i = (p : ℚ)^2 * r i := by
    obtain ⟨hi0, hip⟩ := hm hi
    have hj0 : 0 < p-i := by omega
    have ha : (i : ℚ) ≠ 0 := by positivity
    have hb : ((p-i : ℕ) : ℚ) ≠ 0 := by positivity
    have he : ((p-i : ℕ) : ℚ) = (p : ℚ) - i := by
      exact Nat.cast_sub hip.le
    dsimp [f, g, r, n, d]
    push_cast
    field_simp [ha, hb, ← he]
    rw [he]
    ring
  have hr (i : ℕ) (hi : i ∈ s) : ¬ p ∣ (r i).den := by
    have hdi : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt (hm hi).1 (hm hi).2
    have hdj : ¬ p ∣ p-i := Nat.not_dvd_of_pos_of_lt (hm (href hi)).1 (hm (href hi)).2
    exact frac_den (fun hh => (hp.dvd_mul.mp hh).elim
      (fun hx => hdi (hp.dvd_of_dvd_pow hx)) (fun hx => hdj (hp.dvd_of_dvd_pow hx))) (n i)
  obtain ⟨q₄, hq₄, hfour⟩ := block_p_factor (p := p) (k := 4) (by decide) (by omega)
  change ∑ i ∈ s, g i = _ at hfour
  have h := Finset.sum_congr rfl hterm
  rw [sum_add_distrib, sum_add_distrib, hsym, ← mul_sum, ← mul_sum, hfour] at h
  let u := (∑ i ∈ s, r i) + (-3 : ℚ)*q₄
  have hu : ¬ p ∣ u.den := by
    apply add_den_prime hp (sum_den_prime hp s r hr)
    intro hh
    have hh' := hh.trans (Rat.mul_den_dvd (-3) q₄)
    exact hq₄ (by simpa using hh')
  have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hden : ¬ p ∣ 2 * u.den := fun hh => (hp.dvd_mul.mp hh).elim h2 hu
  refine ⟨(u.num : ℚ) / ((2*u.den : ℕ) : ℚ), frac_den hden u.num, ?_⟩
  change ∑ i ∈ s, f i = _
  have he : (u.num : ℚ) / ((2*u.den : ℕ) : ℚ) = u / 2 := by
    conv_rhs => rw [← Rat.num_div_den u]
    push_cast
    ring
  rw [he]
  dsimp [u]
  linarith only [h]

/-- On a complete block the cubic and quartic corrections both vanish modulo the prime cube. -/
theorem block_expansion : CompleteBlockExpansion := by
  intro p hp hp5 t r hr
  obtain ⟨e,he,eq⟩ := block_expansion_raw p hp t r hr
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu,hcu⟩ := block_cubic_factor hp5
  obtain ⟨v,hv,hqv⟩ := block_p_factor (p:=p) (k:=4) (by decide) (by omega)
  rw [← moment_eq] at hcu hqv
  dsimp only at eq ⊢
  rw [hcu,hqv] at eq
  let a : ℤ := -(t:ℤ)*((t:ℤ)-1)
  let b : ℤ := (t:ℤ)*((t:ℤ)-1)*(2*(t:ℤ)-1)
  have good_mul (x y : ℚ) (hx : ¬p ∣ x.den) (hy : ¬p ∣ y.den) : ¬p ∣ (x*y).den :=
    fun d => (hp.dvd_mul.mp (d.trans (Rat.mul_den_dvd x y))).elim hx hy
  have good_add (x y : ℚ) (hx : ¬p ∣ x.den) (hy : ¬p ∣ y.den) : ¬p ∣ (x+y).den :=
    fun d => (hp.dvd_mul.mp (d.trans (Rat.add_den_dvd x y))).elim hx hy
  have inta (n : ℤ) : ¬p ∣ (n:ℚ).den := by simpa using hp.not_dvd_one
  have half : ¬p ∣ (1/2:ℚ).den := by
    simpa only [Int.cast_one,Nat.cast_ofNat] using
      frac_den (p:=p) (d:=2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (1:ℤ)
  refine ⟨e+(a:ℚ)*u+((b:ℚ)*(1/2))*v,good_add _ _ (good_add _ _ he (good_mul _ _ (inta a) hu))
    (good_mul _ _ (good_mul _ _ (inta b) half) hv),?_⟩
  dsimp [a,b]
  push_cast
  linear_combination eq

end WolstCompleteBlock

namespace Wolst16843

private def step (i : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  let s := (i+1)^2
  (a.1*s+a.2,a.2*s)

private def boundedStep (M i : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  let a' := step i a
  (a'.1 % M,a'.2 % M)

private def accumulate (next : ℕ → (ℕ × ℕ) → ℕ × ℕ) (start : ℕ) (a : ℕ × ℕ) :
    ℕ → ℕ × ℕ
  | 0 => a
  | k+1 => next (start+k) (accumulate next start a k)

private def scan (M : ℕ) (test : ℕ → ℕ × ℕ → Bool) : ℕ → ℕ → (ℕ × ℕ) → Bool
  | 0, i, a => test i a
  | k+1, i, a => test i a && scan M test k (i+1) (boundedStep M i a)

private abbrev p : ℕ := 16843
private abbrev m₂ : ℕ := 283686649
private abbrev m₄ : ℕ := 80478114820849201

private def rootTest (i : ℕ) (a : ℕ × ℕ) : Bool :=
  (a.1 % m₂ == 0) == (i == 0 || i == 8421 || i == 16842)

private def childTest (_i : ℕ) (a : ℕ × ℕ) : Bool := a.1 != 0

set_option maxRecDepth 90000 in
set_option maxHeartbeats 10000000 in
theorem roots_checked : scan m₂ rootTest 16842 0 (0,1) = true := by decide +kernel

set_option maxRecDepth 90000 in
set_option maxHeartbeats 10000000 in
theorem root8421_value :
    accumulate (boundedStep m₄) 0 (0,1) 8421 = (31768904138875802,2748410302846271) := by
  decide +kernel

set_option maxRecDepth 90000 in
set_option maxHeartbeats 10000000 in
theorem root16842_value :
    accumulate (boundedStep m₄) 0 (0,1) 16842 = (381308047593933,36328015273327429) := by
  decide +kernel

set_option maxRecDepth 90000 in
set_option maxHeartbeats 10000000 in
theorem children8421_checked :
    scan m₂ childTest 16842 (8421*p) (111985898,146870961) = true := by decide +kernel

set_option maxRecDepth 90000 in
set_option maxHeartbeats 10000000 in
theorem children16842_checked :
    scan m₂ childTest 16842 (16842*p) (1344117,19571567) = true := by decide +kernel

end Wolst16843

namespace Wolst16843

open Finset
open scoped BigOperators

private def reduce (M : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (a.1 % M, a.2 % M)

lemma boundedStep_reduce (M i : ℕ) (a : ℕ × ℕ) :
    boundedStep M i (reduce M a) = reduce M (step i a) := by
  apply Prod.ext
  · exact ((Nat.mod_modEq a.1 M).mul_right ((i+1)^2) |>.add (Nat.mod_modEq a.2 M))
  · exact ((Nat.mod_modEq a.2 M).mul_right ((i+1)^2))

lemma bounded_eq (M i : ℕ) (a : ℕ × ℕ) (r : ℕ) :
    accumulate (boundedStep M) i (reduce M a) r = reduce M (accumulate step i a r) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [accumulate, ih, boundedStep_reduce]

lemma accumulate_shift (next : ℕ → (ℕ × ℕ) → ℕ × ℕ) (i : ℕ) (a : ℕ × ℕ) (r : ℕ) :
    accumulate next i a (r+1) = accumulate next (i+1) (next i a) r := by
  induction r with
  | zero => simp [accumulate]
  | succ r ih =>
    change next (i+(r+1)) (accumulate next i a (r+1)) =
      next (i+1+r) (accumulate next (i+1) (next i a) r)
    rw [ih, show i+(r+1) = i+1+r by omega]

lemma scan_sound (M : ℕ) (test : ℕ → ℕ × ℕ → Bool) (k i : ℕ) (a : ℕ × ℕ)
    (h : scan M test k i a = true) (r : ℕ) (hr : r ≤ k) :
    test (i+r) (accumulate (boundedStep M) i a r) = true := by
  induction k generalizing i a r with
  | zero =>
    have h0 : r = 0 := by omega
    simpa [h0, scan, accumulate] using h
  | succ k ih =>
    simp only [scan, Bool.and_eq_true] at h
    cases r with
    | zero => simpa [accumulate] using h.1
    | succ r =>
      rw [accumulate_shift, show i+(r+1) = i+1+r by omega]
      exact ih (i+1) _ h.2 r (by omega)

private def shifted (start r : ℕ) : ℚ := ∑ i ∈ range r, 1 / (((start+i : ℕ) : ℚ)+1)^2

private def frac (a : ℕ × ℕ) : ℚ := (a.1 : ℚ) / (a.2 : ℚ)

lemma den_good (start r : ℕ) (a : ℕ × ℕ) (ha : a.2 ≠ 0) (hp : p.Prime)
    (hap : ¬ p ∣ a.2) (hterms : ∀ i < r, ¬ p ∣ start+i+1) :
    (accumulate step start a r).2 ≠ 0 ∧ ¬ p ∣ (accumulate step start a r).2 := by
  induction r with
  | zero => exact ⟨ha,hap⟩
  | succ r ih =>
    obtain ⟨hn, hpv⟩ := ih (fun i hi => hterms i (by omega))
    simp only [accumulate, step]
    have hs : ¬ p ∣ (start+r+1)^2 := fun h => hterms r (by omega) (hp.dvd_of_dvd_pow h)
    exact ⟨Nat.mul_ne_zero hn (by positivity), fun h => (hp.dvd_mul.mp h).elim hpv hs⟩

lemma frac_accumulate (start r : ℕ) (a : ℕ × ℕ) (ha : a.2 ≠ 0) :
    frac (accumulate step start a r) = frac a + shifted start r := by
  induction r with
  | zero => simp [shifted, accumulate]
  | succ r ih =>
    let a' := accumulate step start a r
    have hp' (R : ℕ) : (accumulate step start a R).2 ≠ 0 := by
      induction R with
      | zero => exact ha
      | succ R ih => exact Nat.mul_ne_zero ih (by positivity)
    have hpos : (a'.2 : ℚ) ≠ 0 := by exact_mod_cast hp' r
    have hpos2 : (((start+r : ℕ) : ℚ)+1) ≠ 0 := by positivity
    rw [show shifted start (r+1) = shifted start r + 1 / (((start+r : ℕ):ℚ)+1)^2 by
      simp only [shifted, sum_range_succ]]
    rw [← add_assoc, ← ih]
    change frac (step (start+r) a') = frac a' + _
    simp only [frac, step, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul]
    field_simp

lemma raw_num_dvd (a : ℕ × ℕ) (ha : a.2 ≠ 0) : (frac a).num.natAbs ∣ a.1 := by
  have hh : frac a = Rat.divInt (a.1 : ℤ) (a.2 : ℤ) := by rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [hh]
  simpa using Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd (a.1 : ℤ) (b := (a.2 : ℤ)) (by exact_mod_cast ha))

lemma frac_den_dvd (a : ℕ × ℕ) : (frac a).den ∣ a.2 := by
  have hh : frac a = Rat.divInt (a.1 : ℤ) (a.2 : ℤ) := by rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [hh]
  exact_mod_cast Rat.den_dvd (a.1 : ℤ) (a.2 : ℤ)

lemma prime16843 : p.Prime := by norm_num

private def raw (t : ℕ) : ℕ × ℕ := accumulate step 0 (0,1) t

lemma raw_den (t : ℕ) (ht : t < p) : (raw t).2 ≠ 0 ∧ ¬ p ∣ (raw t).2 :=
  den_good 0 t (0,1) (by decide) prime16843 (by decide)
    (fun i hi => Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

lemma raw_frac (t : ℕ) : frac (raw t) = shifted 0 t := by
  simpa [raw, frac] using frac_accumulate 0 t (0,1) (by decide)

lemma root_values (t : ℕ) (ht : t = 8421 ∨ t = 16842) :
    reduce m₄ (raw t) = if t = 8421 then (31768904138875802,2748410302846271)
      else (381308047593933,36328015273327429) := by
  have h := (bounded_eq m₄ 0 (0,1) t).symm
  change reduce m₄ (raw t) = accumulate (boundedStep m₄) 0 (0,1) t at h
  rcases ht with rfl | rfl
  · rw [h, root8421_value]
    rfl
  · rw [h, root16842_value]
    rfl

lemma square_roots (t : ℕ) (ht0 : 0 < t) (htp : t < p)
    (hd : p^2 ∣ (shifted 0 t).num.natAbs) : t = 8421 ∨ t = 16842 := by
  have hh : t ≤ 16842 := by change t < 16843 at htp; omega
  have hs := scan_sound m₂ rootTest 16842 0 (0,1) roots_checked t hh
  rw [← raw_frac] at hd
  have hd' := hd.trans (raw_num_dvd (raw t) (raw_den t htp).1)
  have hr := bounded_eq m₂ 0 (0,1) t
  change accumulate (boundedStep m₂) 0 (0,1) t = reduce m₂ (raw t) at hr
  have hmod : (raw t).1 % m₂ = 0 := Nat.dvd_iff_mod_eq_zero.mp hd'
  simpa [rootTest, hr, reduce, hmod, ht0.ne'] using hs

end Wolst16843

namespace Wolst16843

open Finset
open scoped BigOperators

open WolstCompleteBlock (block_expansion)

private def IntegralAt (q : ℚ) : Prop := ¬ p ∣ q.den

private lemma good_add {x y : ℚ} (hx : IntegralAt x) (hy : IntegralAt y) :
    IntegralAt (x+y) :=
  fun h => (prime16843.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim hx hy

private lemma good_mul {x y : ℚ} (hx : IntegralAt x) (hy : IntegralAt y) :
    IntegralAt (x*y) :=
  fun h => (prime16843.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy

private lemma good_nat (x : ℕ) : IntegralAt (x : ℚ) := by
  simpa [IntegralAt] using prime16843.not_dvd_one

private lemma good_frac {a : ℕ × ℕ} (_ha : a.2 ≠ 0) (hp : ¬ p ∣ a.2) : IntegralAt (frac a) :=
  fun h => hp (h.trans (frac_den_dvd a))

private lemma num_pow_of_good {x q : ℚ} (hq : IntegralAt q)
    (heq : x = (p : ℚ)^2 * q) : p^2 ∣ x.num.natAbs := by
  have hx0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hq0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hRat : (x.num : ℚ) / x.den = (p : ℚ)^2 * ((q.num : ℚ) / q.den) := by
    rw [Rat.num_div_den, Rat.num_div_den, heq]
  have hcross : x.num * (q.den : ℤ) = (p : ℤ)^2 * q.num * (x.den : ℤ) := by
    have hQ : (x.num : ℚ) * q.den = (p : ℚ)^2 * q.num * x.den := by
      field_simp [hx0,hq0] at hRat ⊢
      linear_combination hRat
    apply (Int.cast_injective (α := ℚ))
    push_cast
    exact hQ
  have hZ : (p : ℤ)^2 ∣ x.num * (q.den : ℤ) := by
    rw [hcross]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hn : p^2 ∣ x.num.natAbs * q.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr hZ
  exact ((prime16843.coprime_iff_not_dvd.mpr hq).pow_left 2).dvd_of_dvd_mul_right hn

private lemma good_div_of_square {x : ℚ} (h : p^2 ∣ x.num.natAbs) :
    IntegralAt (x / (p : ℚ)^2) := by
  have hd : ¬ p ∣ x.den := by
    intro he
    have hn : p ∣ x.num.natAbs := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
    have hg := Nat.dvd_gcd hn he
    rw [x.reduced.gcd_eq_one] at hg
    exact prime16843.not_dvd_one hg
  have hZ : (p : ℤ)^2 ∣ x.num := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mp h
  obtain ⟨n,hn⟩ := hZ
  have hdiv : x / (p : ℚ)^2 = ((n : ℤ) : ℚ) / x.den := by
    have hh := x.num_div_den.symm
    rw [hn] at hh
    nth_rw 1 [hh]
    push_cast
    field_simp
    <;> ring
  rw [hdiv, div_eq_mul_inv]
  intro hh
  have hprod := hh.trans (Rat.mul_den_dvd (n : ℚ) (x.den : ℚ)⁻¹)
  change p ∣ _ at hprod
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  rw [Rat.den_inv_of_ne_zero hx] at hprod
  exact hd (by simpa using hprod)

private lemma good_of_square {x : ℚ} (h : p^2 ∣ x.num.natAbs) : IntegralAt x := by
  intro hden
  have hnum := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
  have hg := Nat.dvd_gcd hnum hden
  rw [x.reduced.gcd_eq_one] at hg
  exact prime16843.not_dvd_one hg

private lemma good_sub {x y : ℚ} (hx : IntegralAt x) (hy : IntegralAt y) :
    IntegralAt (x-y) := by
  rw [sub_eq_add_neg]
  exact good_add hx (by simpa [IntegralAt] using hy)

private lemma raw_square_of_root (t : ℕ) (ht : t = 8421 ∨ t = 16842) :
    p^2 ∣ (raw t).1 := by
  have h := congrArg Prod.fst (root_values t ht)
  change (raw t).1 % m₄ = _ at h
  have hd : p^2 ∣ m₄ := by decide
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd _ hd, h]
  rcases ht with rfl | rfl <;> decide

private lemma raw_quotient (t : ℕ) (hd : p^2 ∣ (raw t).1) :
    shifted 0 t / (p : ℚ)^2 = frac ((raw t).1 / p^2,(raw t).2) := by
  rw [← raw_frac]
  have hh := Nat.div_mul_cancel hd
  have hpq : (p : ℚ) ≠ 0 := by norm_num [p]
  rw [frac, frac]
  have hc : ((((raw t).1 / p^2 : ℕ) : ℚ) * (p : ℚ)^2) = (raw t).1 := by exact_mod_cast hh
  rw [← hc]
  by_cases hz : ((raw t).2 : ℚ) = 0
  · simp [hz]
  · field_simp

private lemma raw_initial (t : ℕ) (ht : t = 8421 ∨ t = 16842) :
    reduce m₂ ((raw t).1 / p^2,(raw t).2) = if t = 8421 then (111985898,146870961)
      else (1344117,19571567) := by
  have hu := congrArg Prod.fst (root_values t ht)
  have hv := congrArg Prod.snd (root_values t ht)
  change (raw t).1 % m₄ = _ at hu
  change (raw t).2 % m₄ = _ at hv
  apply Prod.ext
  · change ((raw t).1 / m₂) % m₂ = _
    rw [← Nat.mod_mul_right_div_self, show m₂*m₂=m₄ from rfl, hu]
    rcases ht with rfl | rfl <;> rfl
  · change (raw t).2 % m₂ = _
    rw [← Nat.mod_mod_of_dvd _ (show m₂ ∣ m₄ from by decide), hv]
    rcases ht with rfl | rfl <;> rfl

private lemma shifted_good (t r : ℕ) (hr : r < p) : IntegralAt (shifted (t*p) r) := by
  have hs := den_good (t*p) r (0,1) (by decide) prime16843 (by decide) (fun i hi => by
    intro h
    rw [Nat.add_assoc] at h
    exact (Nat.not_dvd_of_pos_of_lt (show 0 < i+1 by omega) (show i+1 < p by omega))
      ((Nat.dvd_add_iff_right (dvd_mul_left p t)).mpr h))
  have hx : shifted (t*p) r = frac (accumulate step (t*p) (0,1) r) := by
    simpa [frac] using (frac_accumulate (t*p) r (0,1) (by decide)).symm
  rw [hx]
  exact good_frac hs.1 hs.2

private lemma block_at_16843 (t r : ℕ) (_hr : r < p) :
    ∃ e : ℚ, IntegralAt e ∧ shifted 0 (t*p+r) =
      shifted 0 t / (p : ℚ)^2 + shifted (t*p) r + (p : ℚ)^2 * e := by
  obtain ⟨e,he,eq⟩ := block_expansion p prime16843 (by decide) t 0 (by decide)
  let R := shifted 0 (p-1) / (p : ℚ)^2
  have hroot : p-1 = 16842 := by decide
  have hq := raw_quotient (p-1) (raw_square_of_root _ (Or.inr hroot))
  have hR : IntegralAt R := by
    change IntegralAt (shifted 0 (p-1) / (p : ℚ)^2)
    rw [hq]
    exact good_frac (raw_den _ (by decide)).1 (raw_den _ (by decide)).2
  have er : IntegralAt ((t : ℚ)*R+(p:ℚ)*e) :=
    good_add (good_mul (good_nat _) hR) (good_mul (good_nat _) he)
  refine ⟨_, er, ?_⟩
  have ap : shifted 0 (t*p+r) = shifted 0 (t*p) + shifted (t*p) r := by
    simp only [shifted, zero_add, Finset.sum_range_add]
  rw [ap]
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, add_zero] at eq
  have eq' : shifted 0 (t*p) = shifted 0 t / (p : ℚ)^2 + (t : ℚ)*shifted 0 (p-1) +
    (p : ℚ)^3*e := by simpa only [shifted,zero_add] using eq
  rw [eq']
  dsimp [R]
  field_simp
  <;> ring

private lemma child_no_square (t r : ℕ) (ht : t = 8421 ∨ t = 16842) (hr : r < p) :
    ¬ p^2 ∣ (shifted 0 (t*p+r)).num.natAbs := by
  intro hd
  obtain ⟨e,he,eq⟩ := block_at_16843 t r hr
  let a : ℕ × ℕ := ((raw t).1 / p^2,(raw t).2)
  let b := accumulate step (t*p) a r
  have tlt : t < p := by rcases ht with rfl | rfl <;> decide
  have nonden := den_good (t*p) r a (raw_den t tlt).1 prime16843 (raw_den t tlt).2 (fun i hi => by
    intro h
    rw [Nat.add_assoc] at h
    exact (Nat.not_dvd_of_pos_of_lt (show 0 < i+1 by omega) (show i+1 < p by omega))
      ((Nat.dvd_add_iff_right (dvd_mul_left p t)).mpr h))
  have repr : frac b = shifted 0 t / (p : ℚ)^2 + shifted (t*p) r := by
    rw [frac_accumulate (t*p) r a (raw_den t tlt).1, raw_quotient t (raw_square_of_root _ ht)]
  have rel : frac b = (p : ℚ)^2 * (shifted 0 (t*p+r) / (p : ℚ)^2 - e) := by
    rw [repr]
    have hpq : (p : ℚ) ≠ 0 := by norm_num [p]
    calc
      _ = shifted 0 (t*p+r) - (p : ℚ)^2 * e := by linarith only [eq]
      _ = _ := by field_simp
  have hb := (num_pow_of_good (good_sub (good_div_of_square hd) he) rel).trans
    (raw_num_dvd b nonden.1)
  have hmod : (reduce m₂ b).1 = 0 := Nat.dvd_iff_mod_eq_zero.mp hb
  have hacc := bounded_eq m₂ (t*p) a r
  have hinit := raw_initial t ht
  change reduce m₂ a = _ at hinit
  have hRange : r ≤ 16842 := by change r < 16843 at hr; omega
  have htest : childTest (t*p+r) (reduce m₂ b) = true := by
    rw [← hacc, hinit]
    rcases ht with rfl | rfl
    · exact scan_sound _ _ _ _ _ children8421_checked _ hRange
    · exact scan_sound _ _ _ _ _ children16842_checked _ hRange
  simp [childTest,hmod] at htest

private lemma square_parent (t r : ℕ) (hr : r < p)
    (hd : p^2 ∣ (shifted 0 (t*p+r)).num.natAbs) :
    p^2 ∣ (shifted 0 t).num.natAbs := by
  obtain ⟨e,he,eq⟩ := block_at_16843 t r hr
  have goodRest : IntegralAt (shifted (t*p) r+(p : ℚ)^2*e) :=
    good_add (shifted_good _ _ hr) (good_mul
      (by rw [pow_two]; exact good_mul (good_nat p) (good_nat p)) he)
  have hev : shifted 0 t / (p : ℚ)^2 =
      shifted 0 (t*p+r) - (shifted (t*p) r+(p : ℚ)^2*e) := by linarith only [eq]
  have hdv : IntegralAt (shifted 0 t / (p : ℚ)^2) :=
    hev.symm ▸ good_sub (good_of_square hd) goodRest
  apply num_pow_of_good hdv
  have hpq : (p : ℚ) ≠ 0 := by norm_num [p]
  field_simp

theorem square_index (n : ℕ) (hn : 0 < n) (hd : p^2 ∣ (shifted 0 n).num.natAbs) :
    n = 8421 ∨ n = 16842 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnp : n < p
    · exact square_roots n hn hnp hd
    · let t := n/p
      let r := n%p
      have hh : t*p+r = n := Nat.div_add_mod' n p
      have hr : r < p := Nat.mod_lt _ (by decide)
      rw [← hh] at hd
      have hi := square_parent t r hr hd
      have ht0 : 0 < t := Nat.div_pos (Nat.le_of_not_gt hnp) (by decide)
      have htn : t < n := Nat.div_lt_self hn (by decide)
      exact (child_no_square t r (ih t htn ht0 hi) hr hd).elim

theorem noCube (n : ℕ) (hn : 0 < n) : ¬ p^3 ∣ OeisA7406.a n := by
  have aEq : OeisA7406.a n = (shifted 0 n).num.natAbs := by
    have h (k : ℕ) : shifted 0 k = ∑ i ∈ Icc 1 k, 1 / (i : ℚ)^2 := by
      induction k with
      | zero => simp [shifted]
      | succ k ih =>
        rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ k+1), sum_insert (by simp)]
        simp only [shifted, sum_range_succ, zero_add] at ih ⊢
        rw [ih, add_comm]
        push_cast
        rfl
    rw [h]
    rfl
  rw [aEq]
  intro hc
  have hsq := (pow_dvd_pow p (by decide : 2 ≤ 3)).trans hc
  have hnroot := square_index n hn hsq
  have nlt : n < p := by rcases hnroot with rfl | rfl <;> decide
  rw [← raw_frac] at hc
  have hd := hc.trans (raw_num_dvd (raw n) (raw_den n nlt).1)
  have hmod := congrArg Prod.fst (root_values n hnroot)
  change (raw n).1 % m₄ = _ at hmod
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd _ (show p^3 ∣ m₄ from by decide), hmod] at hd
  rcases hnroot with rfl | rfl <;> norm_num [p] at hd


end Wolst16843

namespace OMA.A7406Finite17000
open Finset

set_option maxRecDepth 6000 in
private theorem local_data {p : ℕ} [Fact p.Prime] :
    (3 < p → ∀ t : ℕ, 0 < t → (p ∣ OeisA7406.a ((t+1)*p-1) ↔ p^3 ∣ OeisA7406.a t)) ∧
    (p ≤ 3 → ∀ t : ℕ, 0 < t → ¬ p ∣ OeisA7406.a t) ∧
    (p = 7 → ∀ t : ℕ, 0 < t → ¬ p^3 ∣ OeisA7406.a t) ∧
    (∀ t : ℕ, p ≤ t → p^2 ∣ OeisA7406.a t → p^2 ∣ OeisA7406.a (t/p)) ∧
    (3 < p → ∀ t r : ℕ, 0 < t → r < p → p ∣ OeisA7406.a r →
      p^3 ∣ OeisA7406.a (t*p+r) → p^3 ∣ OeisA7406.a t) := by
  let h (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / (k : ℚ)^2

  have h_zero : h 0 = 0 := by simp [h]

  have h_succ (n : ℕ) : h (n+1) = h n + 1 / ((n+1 : ℕ) : ℚ)^2 := by
    dsimp only [h]
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),
      Finset.sum_insert (by simp), add_comm]

  have h_pos {n : ℕ} (hn : 0 < n) : 0 < h n := by
    apply Finset.sum_pos
    · intro i hi
      have : 0 < i := (mem_Icc.mp hi).1
      positivity
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩



  let Res (x : ℚ) (z : ZMod p) : Prop :=
    ¬ p ∣ x.den ∧ (x : ZMod p) = z

  have res_add {x y : ℚ} {a b : ZMod p} (hx : Res x a) (hy : Res y b) :
      Res (x+y) (a+b) := by
    refine ⟨fun hd => (Fact.out : p.Prime).dvd_mul.mp (hd.trans (Rat.add_den_dvd x y)) |>.elim hx.1 hy.1, ?_⟩
    rw [Rat.cast_add_of_ne_zero (by simpa [ZMod.natCast_eq_zero_iff] using hx.1)
      (by simpa [ZMod.natCast_eq_zero_iff] using hy.1), hx.2, hy.2]

  have res_term {i : ℕ} (hi : ¬ p ∣ i) :
      Res ((1:ℚ) / (i:ℚ)^2) (((i:ZMod p)⁻¹)^2) := by
    have hip : (i : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hi
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    have eq : (1:ℚ) / (i:ℚ)^2 = ((i^2:ℕ):ℚ)⁻¹ := by push_cast; rw [one_div]
    rw [eq]
    refine ⟨?_, ?_⟩
    · rw [Rat.den_inv_of_ne_zero (by positivity)]
      simpa using (show ¬ p ∣ i^2 from fun d => hi ((Fact.out : p.Prime).dvd_of_dvd_pow d))
    · rw [Rat.cast_inv_of_ne_zero (q := ((i^2:ℕ):ℚ)) (by simpa using pow_ne_zero 2 hip)]
      simp [inv_pow]

  let rem (n : ℕ) : ℚ := h n - h (n/p) / (p:ℚ)^2

  have rem_res (n : ℕ) : Res (rem n)
      (∑ i ∈ range (n+1), ((i:ZMod p)⁻¹)^2) := by
    induction n with
    | zero =>
      simp [rem, h_zero, Res, (Fact.out : p.Prime).not_dvd_one]
    | succ n ih =>
      rw [sum_range_succ]
      by_cases hd : p ∣ n+1
      · have he : rem (n+1) = rem n := by
          have hq := Nat.succ_div_of_dvd hd
          have hn : (n+1:ℕ) = p * (n/p+1) := by
            rw [← hq, Nat.mul_div_cancel' hd]
          have cast : ((n+1:ℕ):ℚ) = (p:ℚ)*((n/p:ℕ)+1:ℚ) := by exact_mod_cast hn
          dsimp only [rem]
          rw [ hq, h_succ, h_succ]
          push_cast at cast ⊢
          rw [cast, mul_pow, one_div, mul_inv_rev]
          ring
        rw [he, (ZMod.natCast_eq_zero_iff ..).mpr hd]
        simpa using ih
      · have he : rem (n+1) = rem n + 1 / ((n+1:ℕ):ℚ)^2 := by
          dsimp only [rem]
          rw [ Nat.succ_div_of_not_dvd hd, h_succ]
          ring
        rw [he]
        exact res_add ih (res_term hd)

  have block_zero (hp : 3 < p) (q : ℕ) :
      ∑ i ∈ range (q*p), ((i:ZMod p)⁻¹)^2 = 0 := by
    have z : ∑ i ∈ range p, ((i:ZMod p)⁻¹)^2 = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      have eqf (i : Fin p) : (ZMod.finEquiv p i : ZMod p) = (i.val : ZMod p) := by
        cases p with
        | zero => omega
        | succ p => exact (Fin.cast_val_eq_self _).symm
      simp_rw [← eqf]
      calc
        _ = ∑ v : ZMod p, v⁻¹^2 := Equiv.sum_comp (ZMod.finEquiv p).toEquiv _
        _ = ∑ v : ZMod p, v^2 := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun v => v^2)
        _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      simpa using z

  have val_num_iff {x : ℚ} (hx : x ≠ 0) {e : ℕ} (he : 0 < e) :
      p^e ∣ x.num.natAbs ↔ (e:ℤ) ≤ padicValRat p x := by
    have hp : p.Prime := Fact.out
    have hnum : x.num.natAbs ≠ 0 := by simpa using (Rat.num_ne_zero.mpr hx)
    rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hnum, padicValRat_def, padicValInt]
    by_cases hden : p ∣ x.den
    · have hu : ¬ p ∣ x.num.natAbs := fun d => hp.not_dvd_one
        ((Nat.dvd_gcd d hden).trans (by simp [x.reduced.gcd_eq_one]))
      rw [padicValNat.eq_zero_of_not_dvd hu]
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hden]
      omega

  have nonneg_of_res {x : ℚ} {a : ZMod p} (hx : Res x a) :
      0 ≤ padicValRat p x := by
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hx.1]
    simp

  have positive_of_res_zero {x : ℚ} (hx : x ≠ 0) (hz : Res x 0) :
      0 < padicValRat p x := by
    have hd : (x.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hz.1
    have hn := hz.2
    rw [Rat.cast_def, div_eq_zero_iff] at hn
    have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hn.resolve_right hd)
    have hV : p^1 ∣ x.num.natAbs := by simpa [← Int.natCast_dvd] using hv
    have := (val_num_iff hx (by decide : 0 < 1)).mp hV
    omega

  have val_scale {t : ℕ} (ht : 0 < t) :
      padicValRat p (h t / (p:ℚ)^2) = padicValRat p (h t) - 2 := by
    have hp : p.Prime := Fact.out
    have hpr : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [padicValRat.div (h_pos ht).ne' (pow_ne_zero _ hpr),padicValRat.pow,
      padicValRat.self hp.one_lt]
    norm_num

  have val_split {n : ℕ} (hn : 0 < n) (ht : 0 < n/p)
      (hs : padicValRat p (h (n/p))-2 < padicValRat p (rem n) ∨ rem n = 0) :
      padicValRat p (h n) = padicValRat p (h (n/p))-2 := by
    have eq : h n = h (n/p)/(p:ℚ)^2 + rem n := by unfold rem; ring
    by_cases hz : rem n = 0
    · rw [eq, hz, add_zero, val_scale ht]
    have hp : p.Prime := Fact.out
    have hpr : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [eq, padicValRat.add_eq_of_lt (eq ▸ (h_pos hn).ne')
      (div_ne_zero (h_pos ht).ne' (pow_ne_zero _ hpr)) hz
      (by rw [val_scale ht]; exact hs.resolve_right hz), val_scale ht]

  have drop_two {n : ℕ} (ht : 0 < n/p) (hv : padicValRat p (h (n/p)) < 2) :
      padicValRat p (h n) = padicValRat p (h (n/p))-2 := by
    have hn : 0 < n := by contrapose! ht; simp [Nat.eq_zero_of_le_zero ht]
    have hi := nonneg_of_res (rem_res n)
    exact val_split hn ht (Or.inl (by omega))

  have full_res (hp : 3 < p) {q : ℕ} (hq : 0 < q) : Res (rem (q*p-1)) 0 := by
    have hpp : p.Prime := Fact.out
    have hn := Nat.mul_pos hq hpp.pos
    have R := rem_res (q*p-1)
    rw [show q*p-1+1=q*p by omega, block_zero hp q] at R
    exact R

  have prime_cube_iff (hp : 3 < p) {t : ℕ} (ht : 0 < t) :
      p ∣ OeisA7406.a ((t+1)*p-1) ↔ p^3 ∣ OeisA7406.a t := by
    let n := (t+1)*p-1
    have hn : 0 < n := by dsimp [n]; nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ (t+1)*p)]
    have hq : n/p = t := by
      have he : n = t*p+(p-1) := by dsimp [n]; rw [Nat.add_mul,one_mul]; omega
      rw [he,Nat.mul_comm t p,Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega : p-1 < p),add_zero]
    have hr := full_res hp (q:=t+1) (by omega)
    change Res (rem n) 0 at hr
    have hnum (j : ℕ) (hj : 0 < j) (e : ℕ) (he : 0 < e) :
        p^e ∣ OeisA7406.a j ↔ (e:ℤ) ≤ padicValRat p (h j) :=
      val_num_iff (h_pos hj).ne' he
    change p ∣ OeisA7406.a n ↔ _
    rw [← pow_one p, hnum n hn 1 (by decide), pow_one, hnum t ht 3 (by decide)]
    push_cast
    have hqt : 0 < n/p := hq ▸ ht
    by_cases hz : rem n = 0
    · rw [val_split hn hqt (Or.inr hz),hq]; omega
    have hv := positive_of_res_zero hz hr
    by_cases large : 3 ≤ padicValRat p (h t)
    · simp only [large, iff_true]
      have eq : h n = h t/(p:ℚ)^2 + rem n := by unfold rem; rw [hq]; ring
      have low := padicValRat.min_le_padicValRat_add (p:=p) (eq ▸ (h_pos hn).ne')
      rw [val_scale ht] at low
      rw [eq]
      exact le_trans (le_min (by omega) (by omega)) low
    · rw [val_split hn hqt (Or.inl (by rw [hq]; omega)), hq]
      omega
  have seven_table : ∀ n : Fin 49, 0 < n.val →
      padicValRat 7 (h n.val) ≤ if n.val < 7 then 2 else 1 := by
    decide +kernel

  have seven_bound (eq7 : p = 7) (n : ℕ) (hn : 0 < n) :
      padicValRat 7 (h n) ≤ if n < 7 then 2 else 1 := by
    subst p
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hs : n < 49
      · exact seven_table ⟨n,hs⟩ hn
      have h7 := ih (n/7) (by omega) (by omega)
      rw [if_neg (by omega)] at h7 ⊢
      rw [drop_two (by omega : 0 < n/7) (by omega)]
      omega
  have tiny (hp : p ≤ 3) (t : ℕ) (ht : 0 < t) : padicValRat p (h t) ≤ 0 := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have pp : p.Prime := Fact.out
      by_cases htp : t < p
      · interval_cases p <;> interval_cases t <;> decide +kernel
      · have hq := Nat.div_pos (by omega : p ≤ t) pp.pos
        have hv := ih (t/p) (Nat.div_lt_self ht pp.one_lt) hq
        rw [drop_two hq (by omega)]
        omega
  refine ⟨fun hp t ht => prime_cube_iff hp ht, ?_, ?_, ?_, ?_⟩
  · intro hp t ht d
    have hv := (val_num_iff (h_pos ht).ne' (e:=1) (by decide)).mp (by simpa [OeisA7406.a, h] using d)
    have hh := tiny hp t ht
    omega
  · intro h7 t ht d
    have hv := (val_num_iff (h_pos ht).ne' (e:=3) (by decide)).mp d
    have hh := seven_bound h7 t ht
    rw [h7] at hv
    split at hh <;> omega
  · intro t hpt square
    have hp : p.Prime := Fact.out
    have ht : 0 < t := hp.pos.trans_le hpt
    have hq := Nat.div_pos hpt hp.pos
    have hv := (val_num_iff (h_pos ht).ne' (e:=2) (by decide)).mp square
    apply (val_num_iff (h_pos hq).ne' (e:=2) (by decide)).mpr
    by_contra! low
    have eq := drop_two hq low
    omega
  · intro hp3 t r ht hr d cube
    let n := t*p+r
    have hp : p.Prime := Fact.out
    have hn : 0 < n := Nat.add_pos_left (Nat.mul_pos ht hp.pos) _
    have hq : n/p = t := by
      dsimp only [n]
      rw [Nat.mul_comm t p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr, add_zero]
    have hqt : 0 < n/p := hq.symm ▸ ht
    have hv := (val_num_iff (h_pos hn).ne' (e:=3) (by decide)).mp cube
    apply (val_num_iff (h_pos ht).ne' (e:=3) (by decide)).mpr
    by_contra! low
    have short := rem_res r
    have hcast : (h r : ZMod p) = 0 := by
      have hd : (p : ℤ) ∣ (h r).num :=
        Int.natAbs_dvd_natAbs.mp (by simpa [OeisA7406.a, h] using d)
      rw [Rat.cast_def, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd, zero_div]
    have hzero : (∑ i ∈ range (r+1), ((i:ZMod p)⁻¹)^2) = 0 := by
      have hh := short.2
      dsimp only [rem] at hh
      rw [Nat.div_eq_of_lt hr, h_zero, zero_div, sub_zero, hcast] at hh
      exact hh.symm
    have hres : Res (rem n) 0 := by
      have hh := rem_res n
      have he : n+1 = t*p+(r+1) := by simp [n, Nat.add_assoc]
      rw [he, sum_range_add, block_zero hp3 t, zero_add] at hh
      have hs : Res (rem n) (∑ i ∈ range (r+1), ((i:ZMod p)⁻¹)^2) := by
        simpa using hh
      rwa [hzero] at hs
    have hs : padicValRat p (h (n/p))-2 < padicValRat p (rem n) ∨ rem n = 0 := by
      by_cases hz : rem n = 0
      · exact Or.inr hz
      · have hx := positive_of_res_zero hz hres
        rw [hq]
        exact Or.inl (by omega)
    rw [val_split hn hqt hs, hq] at hv
    omega

set_option maxRecDepth 170000 in
set_option maxHeartbeats 17000000 in
private theorem firstDigits {p t : ℕ} (hp : p.Prime) (hpB : p ≤ 17000)
    (hp7 : p ≠ 7) (hpExceptional : p ≠ 16843) (ht : 0 < t) (htp : t < p) :
    ¬ p^2 ∣ OeisA7406.a t := by
  have htBound : t ≤ 17000-1 := by omega
  let h (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / (k : ℚ)^2
  have h_zero : h 0 = 0 := by simp [h]
  have h_succ (n : ℕ) : h (n+1) = h n + 1 / ((n+1 : ℕ) : ℚ)^2 := by
    dsimp only [h]
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),
      Finset.sum_insert (by simp), add_comm]
  let denom (i : ℕ) : ℕ := i.factorial^2
  let num : ℕ → ℕ := Nat.rec 0 (fun i last => last*(i+1)^2 + denom i)
  have denom_succ (i : ℕ) : denom (i+1) = denom i*(i+1)^2 := by
    simp [denom, Nat.factorial_succ, mul_pow, mul_comm]
  have h_fraction (i : ℕ) : h i = (Nat.cast (num i) : ℚ)/(Nat.cast (denom i) : ℚ) := by
    induction i with
    | zero => simp [num, h_zero]
    | succ i ih =>
      have hd : (Nat.cast (denom i) : ℚ) ≠ 0 := by dsimp [denom]; positivity
      rw [h_succ, ih, show num (i+1) = num i*(i+1)^2 + denom i by rfl, denom_succ]
      push_cast
      field_simp
  have num_dvd (i : ℕ) : OeisA7406.a i ∣ num i := by
    have hd : (Nat.cast (denom i) : ℤ) ≠ 0 := by dsimp [denom]; positivity
    have eq : h i = Rat.divInt (Nat.cast (num i) : ℤ) (Nat.cast (denom i) : ℤ) := by
      rw [h_fraction, Rat.divInt_eq_div]; push_cast; rfl
    have hv := Rat.num_dvd (Nat.cast (num i) : ℤ) hd
    rw [← eq] at hv
    change (h i).num.natAbs ∣ num i
    simpa using (Int.natAbs_dvd_natAbs.mpr hv)
  -- At stage i the product contains all primes at most i, each once.
  let selected (i q : ℕ) : Bool := decide (2 ≤ i) && (Nat.gcd i q == 1)
  let Q : ℕ → ℕ := Nat.rec 1 (fun i q => if selected (i+1) q then q * (i+1) else q)
  have Qprops (B : ℕ) : Squarefree (Q B) ∧
      ∀ s : ℕ, s.Prime → (s ∣ Q B ↔ s ≤ B) := by
    induction B with
    | zero =>
      refine ⟨squarefree_one, fun s hs => ?_⟩
      simp [Q, hs.not_dvd_one, hs.ne_zero]
    | succ B ih =>
      have hnext : Q (B+1) =
          (if selected (B+1) (Q B) then Q B * (B+1) else Q B) := rfl
      have htest : 2 ≤ B+1 ∧ Nat.gcd (B+1) (Q B) = 1 ↔ (B+1).Prime := by
        constructor
        · rintro ⟨hge,hco⟩
          by_contra bad
          obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (by omega : B+1 ≠ 1)
          have hne : q ≠ B+1 := fun h => bad (h ▸ hq)
          have hle := Nat.le_of_dvd (by omega : 0 < B+1) hqd
          have d := Nat.dvd_gcd hqd ((ih.2 q hq).mpr (by omega))
          rw [hco] at d
          exact hq.not_dvd_one d
        · intro hb
          exact ⟨hb.two_le, hb.coprime_iff_not_dvd.mpr (fun d => by
            have hle := (ih.2 _ hb).mp d
            omega)⟩
      have hselected : selected (B+1) (Q B) = true ↔ 2 ≤ B+1 ∧ Nat.gcd (B+1) (Q B) = 1 := by
        simp [selected]
      rw [hnext]
      split_ifs with hB
      · have test := hselected.mp hB
        have hb := htest.mp test
        refine ⟨?_, ?_⟩
        · rw [squarefree_mul_iff, ← Nat.coprime_iff_isRelPrime]
          exact ⟨(show (B+1).Coprime (Q B) from test.2).symm, ih.1, hb.squarefree⟩
        · intro s hs
          rw [hs.dvd_mul, ih.2 s hs, Nat.prime_dvd_prime_iff_eq hs hb]
          omega
      · refine ⟨ih.1, fun s hs => ?_⟩
        rw [ih.2 s hs]
        by_contra! bad
        have hse : s = B+1 := by omega
        exact hB (hselected.mpr (htest.mpr (hse ▸ hs)))
  let product := Q 17000
  let exclusions := Nat.gcd product (7*16843)
  let seed := product/exclusions
  have hseed : seed*exclusions = product := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have seed_dvd : seed ∣ product := ⟨exclusions, hseed.symm⟩
  have seed_sf : Squarefree seed := (Qprops 17000).1.squarefree_of_dvd seed_dvd
  have p_seed : p ∣ seed := by
    have hd : p ∣ product := (Qprops 17000).2 p hp |>.mpr hpB
    rw [← hseed] at hd
    refine (hp.dvd_mul.mp hd).resolve_right (fun h => ?_)
    rcases hp.dvd_mul.mp (h.trans (Nat.gcd_dvd_right product (7*16843))) with h7 | he
    · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp h7)
    · exact hpExceptional ((Nat.prime_dvd_prime_iff_eq hp Wolst16843.prime16843).mp he)
  -- For a squarefree q, gcd(w, gcd(w,q)^2) = gcd(w,q) excludes square divisors from q.
  -- Remove primes once their values are reached, so the scan only checks first digits.
  let scan (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
    (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ => true)
    (fun _ next i q u v =>
      let s := (i+1)^2
      let q' := q / Nat.gcd q (i+1)
      let M := q'^2
      let w := (u*s+v)%M
      let g := Nat.gcd w q'
      Nat.gcd w (g*g) == g && next (i+1) q' w (v*s%M)) k
  have scan_sound (k i q u v : ℕ) (hsq : Squarefree q)
      (hu : u ≡ num i [MOD q^2]) (hv : v ≡ denom i [MOD q^2])
      (ok : scan k i q u v = true) :
      ∀ p t : ℕ, p.Prime → p ∣ q → i < t → t ≤ i+k → t < p → ¬ p^2 ∣ num t := by
    induction k generalizing i q u v with
    | zero => omega
    | succ k ih =>
      let q' := q / Nat.gcd q (i+1)
      let M := q'^2
      let w := (u*(i+1)^2+v)%M
      let g := Nat.gcd w q'
      change (Nat.gcd w (g*g) == g && scan k (i+1) q' w (v*(i+1)^2 % M)) = true at ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      have hq : q' * Nat.gcd q (i+1) = q := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hq' : q' ∣ q := ⟨_, hq.symm⟩
      have hM : M ∣ q^2 := pow_dvd_pow_of_dvd hq' 2
      have hws : w ≡ num (i+1) [MOD M] :=
        (Nat.mod_modEq _ _).trans (((hu.of_dvd hM).mul_right _).add (hv.of_dvd hM))
      have hvs : v*(i+1)^2 % M ≡ denom (i+1) [MOD M] := by
        rw [denom_succ]
        exact (Nat.mod_modEq _ _).trans ((hv.of_dvd hM).mul_right _)
      intro p t hp hpq hit htk htp
      have hqp : p ∣ q' := by
        have hh : p ∣ q' * Nat.gcd q (i+1) := by rwa [hq]
        exact (hp.dvd_mul.mp hh).resolve_right (fun hd =>
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : i+1 < p))
            (hd.trans (Nat.gcd_dvd_right _ _)))
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hit) with rfl | hlt
      · intro d
        have hd := (hws.dvd_iff (pow_dvd_pow_of_dvd hqp 2)).mpr d
        have hpg : p ∣ g := Nat.dvd_gcd ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd) hqp
        have hg : p*p ∣ g := by
          rw [← ok.1]
          exact Nat.dvd_gcd (by simpa [pow_two] using hd) (Nat.mul_dvd_mul hpg hpg)
        exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp
          (hg.trans ((Nat.gcd_dvd_right _ _).trans hq'))
      · exact ih (i+1) q' w (v*(i+1)^2 % M) (hsq.squarefree_of_dvd hq') hws hvs ok.2
          p t hp hqp hlt (by omega) htp
  have certificate : scan (17000-1) 0 seed 0 1 = true := by
    decide +kernel
  have hu0 : 0 ≡ num 0 [MOD seed^2] := Nat.ModEq.refl 0
  have hv0 : 1 ≡ denom 0 [MOD seed^2] := Nat.ModEq.refl 1
  have valid := scan_sound (17000-1) 0 seed 0 1 seed_sf hu0 hv0
  have bound := valid certificate p t hp p_seed ht htBound htp
  exact fun hd => bound (hd.trans (num_dvd t))

private theorem boundedNoCube {p : ℕ} [Fact p.Prime] (hb : p ≤ 17000)
    (t : ℕ) (ht : 0 < t) : ¬ p^3 ∣ OeisA7406.a t := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, seven, parent, _⟩ := local_data (p := p)
  by_cases h7 : p = 7
  · exact seven h7 t ht
  by_cases hExceptional : p = 16843
  · exact hExceptional.symm ▸ Wolst16843.noCube t ht
  have noSquare (i : ℕ) (hi : 0 < i) : ¬ p^2 ∣ OeisA7406.a i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hs : i < p
      · exact firstDigits hp hb h7 hExceptional hi hs
      · intro d
        have hpi : p ≤ i := by omega
        exact ih (i/p) (Nat.div_lt_self hi hp.one_lt) (Nat.div_pos hpi hp.pos) (parent i hpi d)
  exact fun d => noSquare t ht ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans d)

end OMA.A7406Finite17000

namespace OMA.R_OeisA7406_conjecture_R1_H2_R3

/-- Exclude prime cubes at positive single-digit prefixes for primes outside the certified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17000 < p → ∀ t : ℕ, 0 < t → t < p → ¬ p^3 ∣ OeisA7406.a t

/-- Exclude a first cube at a child of a square-divisible prefix with nonzero last-digit residue. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 17000 < p → ∀ t : ℕ, 0 < t →
    p^2 ∣ OeisA7406.a t → ¬ p^3 ∣ OeisA7406.a t →
    ∀ r : ℕ, r < p → ¬ p ∣ OeisA7406.a r → ¬ p^3 ∣ OeisA7406.a (t*p+r)

open OMA.A7406Finite17000

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R1.H2 := by
  intro roots children n hn comp
  rw [OeisA89026.a, if_neg comp]
  apply Nat.coprime_iff_gcd_eq_one.mp
  apply Nat.coprime_of_dvd
  intro p hp hpn hpa
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨endpoint, tiny, _, parent, lastDigit⟩ := local_data (p := p)
  by_cases small : p ≤ 3
  · exact tiny small (n-1) (by omega) hpa
  obtain ⟨q, eq⟩ := hpn
  have hq : 1 < q := by
    by_contra! bad
    interval_cases q <;> simp_all
  have rep : n = ((q-1)+1)*p := by
    rw [Nat.sub_add_cancel (by omega), Nat.mul_comm]
    exact eq
  rw [rep] at hpa
  have cube := (endpoint (by omega) (q-1) (by omega)).mp hpa
  by_cases hb : p ≤ 17000
  · exact boundedNoCube hb (q-1) (by omega) cube
  have noCube (t : ℕ) (ht : 0 < t) : ¬ p^3 ∣ OeisA7406.a t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases digit : t < p
      · exact roots p hp (by omega) t ht digit
      · intro d
        have ht' : p ≤ t := by omega
        have hqpos := Nat.div_pos ht' hp.pos
        have hqLt := Nat.div_lt_self ht hp.one_lt
        have hr := Nat.mod_lt t hp.pos
        have parNoCube := ih (t/p) hqLt hqpos
        have parSquare := parent t ht' ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans d)
        have childCube : p^3 ∣ OeisA7406.a ((t/p)*p+t%p) := by
          rwa [Nat.div_add_mod' t p]
        by_cases hzero : p ∣ OeisA7406.a (t%p)
        · exact parNoCube (lastDigit (by omega) (t/p) (t%p) hqpos hr hzero childCube)
        · exact children p hp (by omega) (t/p) hqpos parSquare parNoCube (t%p) hr hzero childCube
  exact noCube (q-1) (by omega) cube

end OMA.R_OeisA7406_conjecture_R1_H2_R3
