import OMAStatements.S_oeis_a375824

/-!
# A375824. Decimal carries in triangular numbers with long final runs

Write half of the even member of the consecutive pair forming a triangular number
as `a * 10^k`, with the final zeros removed from `a`. For an even index and
`a < 10^k`, decimal weight nine forces `a = 4 * 10^e`. For an odd index and
`10^k ≥ 10*a`, a borrow forces the decimal weight above nine.
-/

namespace OMA.R_oeis_a375824_R1

open Finset
open OMA.S_oeis_a375824

lemma decimal_step (b v : ℕ) :
    (Nat.digits 10 (b + 10*v)).sum =
      b % 10 + (Nat.digits 10 (b/10 + v)).sum := by
  by_cases h : b + 10*v = 0
  · have hb : b = 0 := by omega
    have hv : v = 0 := by omega
    simp [hb, hv]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]
  rw [show (b + 10*v) % 10 = b % 10 by omega,
      show (b + 10*v) / 10 = b/10 + v by omega]

lemma count_carries (L : List ℕ) (h : ∀ x ∈ L, x % 2 = 0 ∧ x ≤ 18)
    (c : ℕ) (hc : c ≤ 1) :
    (Nat.digits 10 (c + Nat.ofDigits 10 L)).sum + 9 * (L.map (· / 10)).sum =
      c + L.sum := by
  induction L generalizing c with
  | nil =>
    interval_cases c <;> decide
  | cons x xs ih =>
    obtain ⟨he, hx⟩ := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha])) (x / 10) (by omega)
    have hcarry : (c + x) / 10 = x / 10 := by omega
    simp only [Nat.ofDigits_cons, List.map_cons, List.sum_cons]
    rw [← Nat.add_assoc, decimal_step, hcarry]
    omega

lemma decimal_atom_sum (L : List ℕ) :
    (L.map (fun i => 10 ^ (i + 1))).sum = 10 * (L.map (fun i => 10 ^ i)).sum := by
  induction L with
  | nil => simp
  | cons i t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [pow_succ]
    ring

lemma decimal_atoms (L : List ℕ) :
    ∃ E : List ℕ, E.Pairwise (· ≤ ·) ∧ E.length = L.sum ∧
      Nat.ofDigits 10 L = (E.map (fun i => 10 ^ i)).sum := by
  induction L with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨E, hE, hl, hs⟩ := ih
    refine ⟨List.replicate x 0 ++ E.map (fun i => i + 1), ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨by simp, ?_, by simp⟩
      simpa [List.pairwise_map] using hE
    · simp [hl]
    · simp [Nat.ofDigits_cons, List.map_map, Function.comp_def, decimal_atom_sum, hs]

lemma sum_four_powers (a : ℕ) (ha : (Nat.digits 10 a).sum = 4) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧
      a = 10^p + 10^q + 10^r + 10^s := by
  obtain ⟨E, he, hl, hv⟩ := decimal_atoms (Nat.digits 10 a)
  rw [Nat.ofDigits_digits] at hv
  rw [ha] at hl
  obtain ⟨p,q,r,s,rfl⟩ : ∃ p q r s, E = [p,q,r,s] := by
    rcases E with _ | ⟨p,E⟩ <;> simp_all
    rcases E with _ | ⟨q,E⟩ <;> simp_all
    rcases E with _ | ⟨r,E⟩ <;> simp_all
    rcases E with _ | ⟨s,E⟩ <;> simp_all
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, List.Pairwise.nil, and_true, false_implies,
    implies_true] at he
  refine ⟨p,q,r,s,?_,?_,?_,?_⟩ <;> simp_all [add_assoc]

lemma sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma ofDigits_range (n : ℕ) (f : ℕ → ℕ) :
    Nat.ofDigits 10 ((List.range n).map f) = ∑ i ∈ range n, f i * 10^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, Nat.ofDigits_append, Finset.sum_range_succ, ih, mul_comm]

lemma weighted_carries (n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i, f i % 2 = 0 ∧ f i ≤ 18) :
    (Nat.digits 10 (∑ i ∈ range n, f i * 10^i)).sum +
      9 * (∑ i ∈ range n, f i / 10) = ∑ i ∈ range n, f i := by
  have h := count_carries ((List.range n).map f) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hf i) 0 (by decide)
  simpa [ofDigits_range, List.map_map, Function.comp_def, sum_range_list] using h


/- Before carrying, twice the square of four decimal units has total weight 32.
For ordered positions `p ≤ q ≤ r ≤ s` with distinct endpoints, every column has
an even coefficient at most 18. Only columns `2*q` and `p+s` can reach ten.
Each carry therefore removes nine units, and there are at most two carries. -/
set_option maxHeartbeats 4000000 in
lemma doubled_square_columns (p q r s : ℕ) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (hne : p < s) :
    14 ≤ (Nat.digits 10 (2 * (10^p + 10^q + 10^r + 10^s)^2)).sum := by
  let f (i : ℕ) : ℕ :=
    (if i = p+p then 2 else 0) +
    (if i = q+q then 2 else 0) +
    (if i = r+r then 2 else 0) +
    (if i = s+s then 2 else 0) +
    (if i = p+q then 4 else 0) +
    (if i = p+r then 4 else 0) +
    (if i = p+s then 4 else 0) +
    (if i = q+r then 4 else 0) +
    (if i = q+s then 4 else 0) +
    (if i = r+s then 4 else 0)
  have hcoeff (i : ℕ) : f i % 2 = 0 ∧ f i ≤ 18 ∧
      (i ≠ q+q → i ≠ p+s → f i ≤ 8) := by
    dsimp only [f]
    split_ifs <;> omega
  let N := s+s+1
  have idx (x y : ℕ) (hx : x ≤ s := by omega) (hy : y ≤ s := by omega) :
      x+y ∈ range N := by simp [N]; omega
  have hsum : ∑ i ∈ range N, f i = 32 := by
    simp [f, sum_add_distrib, idx p p, idx q q, idx r r, idx s s, idx p q, idx p r, idx p s, idx q r, idx q s, idx r s]
  have hval : (∑ i ∈ range N, f i * 10^i) =
      2 * (10^p + 10^q + 10^r + 10^s)^2 := by
    simp [f, add_mul, ite_mul, sum_add_distrib, idx p p, idx q q, idx r r, idx s s, idx p q, idx p r, idx p s, idx q r, idx q s, idx r s, pow_add]
    ring
  have hcount : (∑ i ∈ range N, f i / 10) ≤ 2 := by
    calc
      _ ≤ ∑ i ∈ range N, ((if i = q+q then 1 else 0) + (if i = p+s then 1 else 0)) := by
        apply sum_le_sum
        intro i _
        obtain ⟨_, hsmall, hrest⟩ := hcoeff i
        split_ifs <;> omega
      _ = 2 := by simp [sum_add_distrib, idx q q, idx p s]
  have h := weighted_carries N f (fun i => ⟨(hcoeff i).1, (hcoeff i).2.1⟩)
  rw [hval, hsum] at h
  omega

/-- A four-unit decimal expansion can give digit sum five after doubling its square
only when all four units occupy the same column. -/
lemma four_units (a : ℕ) (ha : (Nat.digits 10 a).sum = 4)
    (hs : (Nat.digits 10 (2*a^2)).sum = 5) : ∃ e : ℕ, a = 4*10^e := by
  obtain ⟨p,q,r,s,hpq,hqr,hrs,ha'⟩ := sum_four_powers a ha
  by_cases he : p < s
  · have h := doubled_square_columns p q r s hpq hqr hrs he
    rw [← ha', hs] at h
    omega
  · have hq : q = p := by omega
    have hr : r = p := by omega
    have hsp : s = p := by omega
    exact ⟨p, by rw [ha', hq, hr, hsp]; ring⟩

lemma decimal_shift (v k : ℕ) :
    (Nat.digits 10 (10^k*v)).sum = (Nat.digits 10 v).sum := by
  by_cases h : v = 0
  · simp [h]
  · simp [Nat.digits_base_pow_mul (by decide : 1 < 10) (Nat.pos_of_ne_zero h)]

lemma decimal_split (lo hi k : ℕ) (hl : lo < 10^k) :
    (Nat.digits 10 (lo + 10^k * hi)).sum =
      (Nat.digits 10 lo).sum + (Nat.digits 10 hi).sum := by
  by_cases hz : hi = 0
  · simp [hz]
  have len := (Nat.digits_length_le_iff (by decide : 1 < 10) lo).2 hl
  have h := Nat.digits_append_zeroes_append_digits
    (k := k - (Nat.digits 10 lo).length) (n := lo) (m := hi)
    (by decide : 1 < 10) (Nat.pos_of_ne_zero hz)
  rw [show (Nat.digits 10 lo).length + (k - (Nat.digits 10 lo).length) = k by omega] at h
  rw [← h]
  simp

lemma decimal_weight_pos {v : ℕ} (hv : 0 < v) : 0 < (Nat.digits 10 v).sum := by
  by_contra! h
  obtain ⟨E, _, hl, he⟩ := decimal_atoms (Nat.digits 10 v)
  have hnil : E = [] := List.length_eq_zero_iff.mp (by omega)
  rw [Nat.ofDigits_digits, hnil] at he
  simp at he
  omega

/-- Split the two blocks of the triangular number at an index ending in sufficiently many
zeros. The congruence modulo nine forces decimal weights four and five, respectively. -/
lemma long_zero_index (a k : ℕ) (ha : 0 < a) (hgap : a < 10^k) (m : ℕ)
    (hm : m = (2*a*10^k)*(2*a*10^k+1)/2) (hw : (Nat.digits 10 m).sum = 9) :
    ∃ e : ℕ, a = 4*10^e ∧ m = 32 * 10^(2*(k+e)) + 4*10^(k+e) := by
  have heq : m = 10^k * (a + 10^k*(2*a^2)) := by
    rw [hm, show 2*a*10^k*(2*a*10^k+1) = 2*(10^k * (a + 10^k*(2*a^2))) by ring]
    omega
  rw [heq, decimal_shift, decimal_split a (2*a^2) k hgap] at hw
  have hpos := decimal_weight_pos ha
  have hpos' := decimal_weight_pos (v := 2*a^2) (by positivity)
  have hc := (Nat.modEq_nine_digits_sum (2*a^2)).symm.trans
    ((Nat.ModEq.refl 2).mul ((Nat.modEq_nine_digits_sum a).pow 2))
  change (Nat.digits 10 (2*a^2)).sum % 9 = (2*(Nat.digits 10 a).sum^2)%9 at hc
  generalize hx : (Nat.digits 10 a).sum = x at hw hpos hc
  generalize hy : (Nat.digits 10 (2*a^2)).sum = y at hw hpos' hc
  have hx4 : x = 4 := by
    have hlt : x ≤ 8 := by omega
    interval_cases x <;> norm_num at hc <;> omega
  obtain ⟨e, he⟩ := four_units a (hx.trans hx4) (by omega)
  refine ⟨e, he, ?_⟩
  rw [heq, he, show 2*(k+e) = (k+e)+(k+e) by omega]
  simp only [pow_add]
  ring

/-- The lower neighboring triangular index produces a leading nine in the borrowed
block and a positive upper block. Thus its decimal weight already exceeds nine. -/
lemma long_nine_index (a k j : ℕ) (ha : 0 < a) (hgap : a ≤ 10^k)
    (hj : j+1 = 2*a*10^(k+1)) :
    9 < (Nat.digits 10 (j*(j+1)/2)).sum := by
  let T := 10^(k+1)
  have hT : T = 10^k*10 := pow_succ _ _
  have hp : 1 ≤ 2*a^2 := Nat.succ_le_of_lt (by positivity)
  have hle : a ≤ T := by omega
  have hlo : T-a < T := by omega
  have hmul : j*a = (T-a) + T*(2*a^2-1) := by
    have hh : (j+1)*a = (2*a*T)*a := congrArg (fun z => z*a) hj
    have hr : (2*a^2-1+1)*T = (2*a^2)*T :=
      congrArg (fun z => z*T) (Nat.sub_add_cancel hp)
    have hc := Nat.sub_add_cancel hle
    nlinarith
  have hm : j*(j+1)/2 = T*(j*a) := by
    change j*(j+1)/2 = 10^(k+1)*(j*a)
    rw [hj, show j*(2*a*10^(k+1)) = 2*(10^(k+1)*(j*a)) by ring]
    omega
  rw [hm, decimal_shift, hmul, decimal_split (T-a) (2*a^2-1) (k+1) hlo]
  have htail : T-a = (10^k-a) + 10^k*9 := by omega
  rw [htail, decimal_split (10^k-a) 9 k (by omega)]
  have htop := decimal_weight_pos (v := 2*a^2-1) (by nlinarith [Nat.succ_le_of_lt ha, Nat.sub_add_cancel hp])
  have h9 : (Nat.digits 10 9).sum = 9 := by decide
  omega


/-- For the even triangular index, after removing the final zeros from its half,
only the centered family with index twice a power of ten plus six remains. -/
def H1 : Prop :=
  ∀ a k : ℕ, ¬ 10 ∣ a → 10^k ≤ a → (a % 9 = 0 ∨ a % 9 = 4) →
    let t := 10^k
    let v := 2*a^2*t + a
    210010000005 < t*v → (Nat.digits 10 v).sum = 9 →
      ∃ e : ℕ, a*t = 10^e+3

/-- For the odd triangular index, use half of its successor. Only the two odd-indexed
families can occur. The allowable exponent is bounded for each fixed coefficient. -/
def H2 : Prop :=
  ∀ a k : ℕ, ¬ 10 ∣ a → 10^k < 10*a → (a % 9 = 0 ∨ a % 9 = 5) →
    let t := 10^k
    let v := 2*a^2*t - a
    210010000005 < t*v → (Nat.digits 10 v).sum = 9 →
      ∃ e : ℕ, a*t = 10^e+8 ∨ a*t = 4*10^e+1

lemma threshold_case : IsTerm 210010000005 ∧ ¬ InFamilies 210010000005 := by
  refine ⟨⟨⟨648089, by decide⟩, by decide⟩, ?_⟩
  rintro ⟨k, h⟩
  by_cases hk : k < 6
  · interval_cases k <;> norm_num at h
  · have hp : (10:ℕ)^(2*6) ≤ 10^(2*k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hp
    omega

lemma plus_residue (a k m : ℕ) (hm : m = 10^k * (2*a^2*10^k+a))
    (hw : (Nat.digits 10 m).sum = 9) : a%9 = 0 ∨ a%9 = 4 := by
  have ht : 10^k ≡ 1 [MOD 9] := by
    simpa using (show 10 ≡ 1 [MOD 9] by decide).pow k
  have h := ht.mul (((Nat.ModEq.refl (2*a^2)).mul ht).add (Nat.ModEq.refl a))
  have hm9 := Nat.modEq_nine_digits_sum m
  rw [hw] at hm9
  rw [hm] at hm9
  have hc := h.symm.trans hm9
  change (1*(2*a^2*1+a))%9 = 9%9 at hc
  have ha : a%9 < 9 := Nat.mod_lt _ (by decide)
  have hn : (2*(a%9)^2+a%9)%9 = 0 := by
    simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using hc
  generalize he : a%9 = x at *
  interval_cases x <;> norm_num at *

lemma minus_residue (a k m : ℕ) (hm : m + 10^k*a = 2*a^2*(10^k)^2)
    (hw : (Nat.digits 10 m).sum = 9) : a%9 = 0 ∨ a%9 = 5 := by
  have ht : 10^k ≡ 1 [MOD 9] := by
    simpa using (show 10 ≡ 1 [MOD 9] by decide).pow k
  have hm9 := Nat.modEq_nine_digits_sum m
  rw [hw] at hm9
  have h := ((Nat.ModEq.refl (2*a^2)).mul (ht.pow 2)).symm
  rw [← hm] at h
  have hc := h.trans (hm9.add (ht.mul (Nat.ModEq.refl a)))
  change (2*a^2*1^2)%9 = (9+1*a)%9 at hc
  have ha : a%9 < 9 := Nat.mod_lt _ (by decide)
  have hn : (2*(a%9)^2)%9 = a%9 := by
    simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using hc
  generalize he : a%9 = x at *
  interval_cases x <;> norm_num at *


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375824.main := by
  intro h1 h2
  refine ⟨threshold_case, ?_⟩
  intro m hm hlarge
  obtain ⟨⟨j, hj⟩, hw⟩ := hm
  by_cases heven : j % 2 = 0
  · let u := j / 2
    have hju : j = 2*u := by dsimp [u]; omega
    have hu0 : u ≠ 0 := by
      intro h
      rw [hju, h] at hj
      simp at hj
      omega
    obtain ⟨k,a,hnd,hu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 10 (by decide)
    have ha : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at hu
      contradiction
    have hj' : j = 2*a*10^k := by rw [hju, hu]; ring
    have hprod : m = (a*10^k)*(2*(a*10^k)+1) := by
      rw [hj, hj', show 2*a*10^k*(2*a*10^k+1) = 2*((a*10^k)*(2*(a*10^k)+1)) by ring]
      omega
    by_cases hg : a < 10^k
    · obtain ⟨e, _, h⟩ := long_zero_index a k ha hg m (hj' ▸ hj) hw
      exact ⟨k+e, Or.inr (Or.inr (Or.inl h))⟩
    · have hm' : m = 10^k*(2*a^2*10^k+a) := by rw [hprod]; ring
      have hres := plus_residue a k m hm' hw
      rw [hm', decimal_shift] at hw
      obtain ⟨e, he⟩ := h1 a k hnd (by omega) hres (hm' ▸ hlarge) hw
      refine ⟨e, Or.inl ?_⟩
      rw [hprod, he, show 2*e=e+e by omega, pow_add]
      ring
  · let u := (j+1)/2
    have hju : j+1 = 2*u := by dsimp [u]; omega
    have hu0 : u ≠ 0 := by omega
    obtain ⟨k,a,hnd,hu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 10 (by decide)
    have ha : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at hu
      contradiction
    have hj' : j+1 = 2*a*10^k := by rw [hju, hu]; ring
    have hprod : m = j*(a*10^k) := by
      rw [hj, hj', show j*(2*a*10^k) = 2*(j*(a*10^k)) by ring]
      omega
    by_cases hg : 10^k < 10*a
    · have hadd : j*a+a = 2*a^2*10^k := by
        have h := congrArg (fun z => z*a) hj'
        nlinarith only [h]
      have hm' : m = 10^k*(2*a^2*10^k-a) := by
        rw [hprod, ← hadd, Nat.add_sub_cancel]
        ring
      have hsum : m+10^k*a = 2*a^2*(10^k)^2 := by
        rw [hprod]
        nlinarith only [congrArg (fun z => z*10^k) hadd]
      have hres := minus_residue a k m hsum hw
      rw [hm', decimal_shift] at hw
      obtain ⟨e, he | he⟩ := h2 a k hnd hg hres (hm' ▸ hlarge) hw
      · have hj'' : j = 2*10^e+15 := by
          rw [mul_assoc, he] at hj'
          omega
        refine ⟨e, Or.inr (Or.inl ?_)⟩
        rw [hprod, he, hj'', show 2*e=e+e by omega, pow_add]
        ring
      · have hj'' : j = 8*10^e+1 := by
          rw [mul_assoc, he] at hj'
          omega
        refine ⟨e, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [hprod, he, hj'', show 2*e=e+e by omega, pow_add]
        ring
    · cases k with
      | zero => simp at hg; omega
      | succ k =>
        have hgap : a ≤ 10^k := by rw [pow_succ] at hg; omega
        have hb := long_nine_index a k j ha hgap hj'
        rw [← hj, hw] at hb
        omega

end OMA.R_oeis_a375824_R1

