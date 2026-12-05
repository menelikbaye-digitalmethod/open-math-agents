import OMAStatements.S_mo_366137
import Mathlib

open OMA.S_mo_366137
open OMA.S_mo_366137.CyclicTransport OMA.S_mo_366137.CyclicDisplacements
open OMA.S_mo_366137.CyclicDynamics OMA.S_mo_366137.CyclicAnswer
open Finset

namespace OMA.S_mo_366137_Proof

section Helpers

variable {n k : ℕ} [NeZero n] {p : Equiv.Perm (ZMod n)}

private def len (p : Equiv.Perm (ZMod n)) (k : ℕ) (x : ZMod n) : ℕ :=
  ((k : ℤ) - signed p k x).toNat

private def covers (p : Equiv.Perm (ZMod n)) (k : ℕ) (x e : ZMod n) : Prop :=
  (e - p x).val < len p k x

private instance (p : Equiv.Perm (ZMod n)) (k : ℕ) (x e : ZMod n) :
    Decidable (covers p k x e) :=
  inferInstanceAs (Decidable ((e - p x).val < len p k x))

private def ind (p : Equiv.Perm (ZMod n)) (k : ℕ) (x e : ZMod n) : ℤ :=
  if covers p k x e then 1 else 0

private def covCount (p : Equiv.Perm (ZMod n)) (k : ℕ) (e : ZMod n) : ℕ :=
  (Finset.univ.filter (fun x => covers p k x e)).card

private lemma signed_spec (hband : banded p k) (x : ZMod n) :
    |signed p k x| ≤ k ∧ p x = x + (signed p k x : ZMod n) := by
  unfold signed
  split_ifs with hle
  · refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast hle
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
  · have hle2 : (x - p x).val ≤ k := by
      have hb := hband x
      exact (min_le_iff.mp hb).resolve_left hle
    refine ⟨?_, ?_⟩
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast hle2
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring

private lemma signed_unique (hkn : 2 * k < n) (hband : banded p k)
    (h' : ZMod n → ℤ) (hh' : ∀ x, |h' x| ≤ k ∧ p x = x + (h' x : ZMod n)) :
    h' = signed p k := by
  funext x
  have h1 := signed_spec hband x
  have h2 := hh' x
  have hcast : ((h' x - signed p k x : ℤ) : ZMod n) = 0 := by
    push_cast
    have heq : x + (h' x : ZMod n) = x + (signed p k x : ZMod n) := by
      rw [← h2.2, ← h1.2]
    exact sub_eq_zero.mpr (add_left_cancel heq)
  have hdvd : (n : ℤ) ∣ h' x - signed p k x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  obtain ⟨q, hq⟩ := hdvd
  have habs : |h' x - signed p k x| < n := by
    have htri : |h' x - signed p k x| ≤ |h' x| + |signed p k x| := abs_sub _ _
    have hkn' : (2 : ℤ) * k < n := by exact_mod_cast hkn
    linarith [h1.1, h2.1]
  have hq0 : q = 0 := by
    by_contra hne
    have h1q : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
    have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have : (n : ℤ) ≤ |(n : ℤ) * q| := by
      rw [abs_mul, abs_of_nonneg hn0]
      nlinarith
    rw [← hq] at this
    linarith
  rw [hq0, mul_zero] at hq
  linarith

private lemma sumDisplacement_eq (hband : banded p k) :
    sumDisplacement (signed p k) = (n : ℤ) * winding p k := by
  unfold sumDisplacement winding
  have hcast : ((∑ x : ZMod n, signed p k x : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_sum]
    have hterm : ∀ x : ZMod n, (signed p k x : ZMod n) = p x - x := fun x => by
      have := (signed_spec hband x).2
      exact eq_sub_of_add_eq' this.symm
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp p (fun x : ZMod n => x), sub_self]
  have hdvd : (n : ℤ) ∣ ∑ x : ZMod n, signed p k x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  exact (Int.mul_ediv_cancel' hdvd).symm

private lemma abs_winding_le (hband : banded p k) :
    |winding p k| ≤ k := by
  have hsum := sumDisplacement_eq hband
  have hn_pos : (0 : ℤ) < n := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hle : |(n : ℤ) * winding p k| ≤ (n : ℤ) * k := by
    rw [← hsum]
    unfold sumDisplacement
    calc |∑ x : ZMod n, signed p k x|
        ≤ ∑ x : ZMod n, |signed p k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ZMod n, (k : ℤ) := Finset.sum_le_sum (fun x _ => (signed_spec hband x).1)
      _ = (n : ℤ) * k := by simp [ZMod.card]
  rw [abs_mul, abs_of_pos hn_pos] at hle
  nlinarith

private lemma len_cast (hband : banded p k) (x : ZMod n) :
    (len p k x : ℤ) = (k : ℤ) - signed p k x := by
  unfold len
  have h1 := (signed_spec hband x).1
  have hle : signed p k x ≤ k := (abs_le.mp h1).2
  exact Int.toNat_of_nonneg (by linarith)

private lemma len_le (hband : banded p k) (x : ZMod n) :
    len p k x ≤ 2 * k := by
  have h1 := (signed_spec hband x).1
  have hge : -(k : ℤ) ≤ signed p k x := (abs_le.mp h1).1
  have hcast := len_cast hband x
  omega

private lemma len_lt (hkn : 2 * k < n) (hband : banded p k) (x : ZMod n) :
    len p k x < n :=
  lt_of_le_of_lt (len_le hband x) hkn

private lemma p_add_len (hband : banded p k) (x : ZMod n) :
    p x + (len p k x : ZMod n) = x + (k : ZMod n) := by
  have h1 := (signed_spec hband x).2
  have hcast : ((len p k x : ℕ) : ZMod n) = (k : ZMod n) - (signed p k x : ZMod n) := by
    rw [← Int.cast_natCast (len p k x), len_cast hband x, Int.cast_sub, Int.cast_natCast]
  rw [h1, hcast]
  ring

private lemma ind_step (hkn : 2 * k < n) (hband : banded p k) (x e : ZMod n) :
    ind p k x (e + 1) - ind p k x e =
      (if p x = e + 1 then (1 : ℤ) else 0) - (if x + (k : ZMod n) = e + 1 then 1 else 0) := by
  by_cases hlen0 : len p k x = 0
  · have hpx : p x = x + (k : ZMod n) := by
      have := p_add_len hband x
      rw [hlen0, Nat.cast_zero, add_zero] at this
      exact this
    have hc1 : ¬ covers p k x (e + 1) := by simp [covers, hlen0]
    have hc2 : ¬ covers p k x e := by simp [covers, hlen0]
    simp [ind, hc1, hc2, hpx]
  · have hlen_pos : 0 < len p k x := Nat.pos_of_ne_zero hlen0
    have hlen_lt : len p k x < n := len_lt hkn hband x
    have hn1 : 1 < n := lt_of_le_of_lt hlen_pos hlen_lt
    have : Fact (1 < n) := ⟨hn1⟩
    set d : ZMod n := e - p x with hd_def
    have hd1 : e + 1 - p x = d + 1 := by simp [hd_def]; ring
    have hd_lt : d.val < n := ZMod.val_lt d
    have hval1 : (d + 1).val = (d.val + 1) % n := by
      rw [ZMod.val_add, ZMod.val_one]
    by_cases hwrap : d.val + 1 = n
    · have hval_d1 : (d + 1).val = 0 := by rw [hval1, hwrap, Nat.mod_self]
      have hd1_zero : d + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val (d + 1), hval_d1, Nat.cast_zero]
      have hpe : p x = e + 1 := by
        have : e + 1 - p x = 0 := hd1.trans hd1_zero
        exact (sub_eq_zero.mp this).symm
      have hxk_ne : x + (k : ZMod n) ≠ e + 1 := by
        intro heq
        have hlen_eq : (len p k x : ZMod n) = 0 := by
          have := p_add_len hband x
          rw [hpe, heq] at this
          exact add_left_cancel (this.trans (add_zero (e + 1)).symm)
        have := congrArg ZMod.val hlen_eq
        rw [ZMod.val_natCast_of_lt hlen_lt, ZMod.val_zero] at this
        omega
      have hc1 : covers p k x (e + 1) := by
        show (e + 1 - p x).val < len p k x
        rw [hd1, hval_d1]
        exact hlen_pos
      have hc2 : ¬ covers p k x e := by
        show ¬ d.val < len p k x
        omega
      simp [ind, hc1, hc2, hpe, hxk_ne]
    · have hlt_n : d.val + 1 < n := by omega
      have hval_d1 : (d + 1).val = d.val + 1 := by
        rw [hval1, Nat.mod_eq_of_lt hlt_n]
      have hpe_ne : p x ≠ e + 1 := by
        intro heq
        have : (d + 1).val = 0 := by
          rw [← hd1, heq, sub_self, ZMod.val_zero]
        omega
      by_cases hbd : d.val + 1 = len p k x
      · have hxk_eq : x + (k : ZMod n) = e + 1 := by
          have h1 : d + 1 = (len p k x : ZMod n) := by
            rw [← ZMod.natCast_zmod_val (d + 1), hval_d1, hbd]
          rw [← p_add_len hband x, ← h1, ← hd1]
          ring
        have hc1 : ¬ covers p k x (e + 1) := by
          show ¬ (e + 1 - p x).val < len p k x
          rw [hd1, hval_d1, hbd]
          exact lt_irrefl _
        have hc2 : covers p k x e := by
          show d.val < len p k x
          omega
        simp [ind, hc1, hc2, hpe_ne, hxk_eq]
      · have hxk_ne : x + (k : ZMod n) ≠ e + 1 := by
          intro heq
          have h1 : d + 1 = (len p k x : ZMod n) := by
            have := p_add_len hband x
            rw [heq] at this
            rw [← hd1]
            exact eq_of_sub_eq_zero (by linear_combination -this)
          have := congrArg ZMod.val h1
          rw [hval_d1, ZMod.val_natCast_of_lt hlen_lt] at this
          exact hbd this
        have hiff : covers p k x (e + 1) ↔ covers p k x e := by
          show (e + 1 - p x).val < len p k x ↔ d.val < len p k x
          rw [hd1, hval_d1]
          omega
        simp [ind, hiff, hpe_ne, hxk_ne]

private lemma covCount_cast (e : ZMod n) :
    (covCount p k e : ℤ) = ∑ x : ZMod n, ind p k x e := by
  unfold covCount ind
  simp [Finset.sum_boole]

private lemma covCount_add_one (hkn : 2 * k < n) (hband : banded p k) (e : ZMod n) :
    covCount p k (e + 1) = covCount p k e := by
  have hdiff : (covCount p k (e + 1) : ℤ) - (covCount p k e : ℤ) = 0 := by
    rw [covCount_cast, covCount_cast, ← Finset.sum_sub_distrib]
    simp_rw [ind_step hkn hband]
    rw [Finset.sum_sub_distrib]
    have hs1 : ∑ x : ZMod n, (if p x = e + 1 then (1 : ℤ) else 0) = 1 := by
      rw [Equiv.sum_comp p (fun y => if y = e + 1 then (1 : ℤ) else 0)]
      simp
    have hs2 : ∑ x : ZMod n, (if x + (k : ZMod n) = e + 1 then (1 : ℤ) else 0) = 1 := by
      change (∑ x : ZMod n, if Equiv.addRight (k : ZMod n) x = e + 1 then (1 : ℤ) else 0) = 1
      rw [Equiv.sum_comp (Equiv.addRight (k : ZMod n)) (fun y => if y = e + 1 then (1 : ℤ) else 0)]
      simp
    rw [hs1, hs2, sub_self]
  exact_mod_cast sub_eq_zero.mp hdiff

private lemma covCount_const (hkn : 2 * k < n) (hband : banded p k) (e : ZMod n) :
    covCount p k e = covCount p k 0 := by
  have hnat : ∀ m : ℕ, covCount p k (m : ZMod n) = covCount p k 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, covCount_add_one hkn hband, ih]
  rw [← ZMod.natCast_zmod_val e, hnat]

private lemma sum_covers_eq_sum_range {M : Type*} [AddCommMonoid M]
    (hkn : 2 * k < n) (hband : banded p k) (x : ZMod n) (g : ZMod n → M) :
    ∑ j ∈ Finset.range (len p k x), g (p x + (j : ZMod n)) =
      ∑ e : ZMod n, if covers p k x e then g e else 0 := by
  rw [← Finset.sum_filter]
  have hlen_lt : len p k x < n := len_lt hkn hband x
  refine Finset.sum_bij (fun j _ => p x + (j : ZMod n)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_range] at hj
    show (p x + (j : ZMod n) - p x).val < len p k x
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (lt_trans hj hlen_lt)]
    exact hj
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_range] at hj₁ hj₂
    have hcast : (j₁ : ZMod n) = (j₂ : ZMod n) := add_left_cancel heq
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (lt_trans hj₁ hlen_lt),
      ZMod.val_natCast_of_lt (lt_trans hj₂ hlen_lt)] at this
  · intro e he
    rw [Finset.mem_filter] at he
    refine ⟨(e - p x).val, Finset.mem_range.mpr he.2, ?_⟩
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · intro _ _
    rfl

private lemma covCount_eq (hkn : 2 * k < n) (hband : banded p k) (e : ZMod n) :
    (covCount p k e : ℤ) = (k : ℤ) - winding p k := by
  have hsum : (n : ℤ) * (covCount p k 0 : ℤ) = (n : ℤ) * ((k : ℤ) - winding p k) := by
    have h1 : (n : ℤ) * (covCount p k 0 : ℤ) = ∑ e' : ZMod n, (covCount p k e' : ℤ) := by
      simp_rw [covCount_const hkn hband]
      simp [ZMod.card]
    rw [h1]
    simp_rw [covCount_cast]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod n, ∑ e' : ZMod n, ind p k x e' = (len p k x : ℤ) := fun x => by
      have hbij := sum_covers_eq_sum_range hkn hband x (fun _ => (1 : ℤ))
      simpa [ind] using hbij.symm
    simp_rw [hinner, len_cast hband, Finset.sum_sub_distrib]
    have hconst : ∑ _ : ZMod n, (k : ℤ) = (n : ℤ) * k := by simp [ZMod.card]
    rw [hconst, show (∑ x : ZMod n, signed p k x) = sumDisplacement (signed p k) from rfl,
      sumDisplacement_eq hband]
    ring
  have hn_ne : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [covCount_const hkn hband e]
  exact mul_left_cancel₀ hn_ne hsum

omit [NeZero n] in
private lemma telescope (f : ZMod n → ℝ) (a : ZMod n) (m : ℕ) :
    ∑ j ∈ Finset.range m, (f (a + (j : ZMod n) + 1) - f (a + (j : ZMod n))) =
      f (a + (m : ZMod n)) - f a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc]
    ring

private lemma diff_eq_sum_covers (hkn : 2 * k < n) (hband : banded p k)
    (f : ZMod n → ℝ) (x : ZMod n) :
    f (x + (k : ZMod n)) - f (p x) =
      ∑ e : ZMod n, if covers p k x e then f (e + 1) - f e else 0 := by
  rw [← p_add_len hband x, ← telescope f (p x) (len p k x)]
  exact sum_covers_eq_sum_range hkn hband x (fun e => f (e + 1) - f e)

private lemma tv_bound (hkn : 2 * k < n) (hband : banded p k) (f : ZMod n → ℝ) :
    (∑ x : ZMod n, |f (x + (k : ZMod n)) - f (p x)|) ≤
      ((k : ℝ) - winding p k) * totalVariation f := by
  have hstep : ∀ x : ZMod n,
      |f (x + (k : ZMod n)) - f (p x)| ≤
        ∑ e : ZMod n, if covers p k x e then |f (e + 1) - f e| else 0 := fun x => by
    rw [diff_eq_sum_covers hkn hband f x]
    calc |∑ e : ZMod n, if covers p k x e then f (e + 1) - f e else 0|
        ≤ ∑ e : ZMod n, |if covers p k x e then f (e + 1) - f e else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e : ZMod n, if covers p k x e then |f (e + 1) - f e| else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
  calc ∑ x : ZMod n, |f (x + (k : ZMod n)) - f (p x)|
      ≤ ∑ x : ZMod n, ∑ e : ZMod n, if covers p k x e then |f (e + 1) - f e| else 0 :=
        Finset.sum_le_sum fun x _ => hstep x
    _ = ∑ e : ZMod n, ∑ x : ZMod n, if covers p k x e then |f (e + 1) - f e| else 0 :=
        Finset.sum_comm
    _ = ∑ e : ZMod n, ((k : ℝ) - winding p k) * |f (e + 1) - f e| := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : (covCount p k e : ℝ) = (k : ℝ) - winding p k := by
          exact_mod_cast covCount_eq hkn hband e
        exact congrArg (· * |f (e + 1) - f e|) hc
    _ = ((k : ℝ) - winding p k) * totalVariation f := by
        rw [← Finset.mul_sum]
        rfl

private lemma sharpness (hkn : 2 * k < n) (hband : banded p k)
    (hn2 : 2 ≤ n) (h4k : 4 * k ≤ n) :
    ∃ f : ZMod n → ℝ, (∀ x, f x = 0 ∨ f x = 1) ∧ totalVariation f = 2 ∧
      (∑ x : ZMod n, |f (x + (k : ZMod n)) - f (p x)|) = 2 * ((k : ℝ) - winding p k) := by
  have : Fact (1 < n) := ⟨by omega⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hw0 : winding p 0 = 0 := by
      have := abs_winding_le hband
      simp at this
      exact this
    have hp_id : ∀ x : ZMod n, p x = x := fun x => by
      have h1 := signed_spec hband x
      have hs0 : signed p 0 x = 0 := by
        have := h1.1
        simp at this
        exact this
      simpa [hs0] using h1.2
    refine ⟨fun x => if x = 0 then 1 else 0, ?_, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs <;> simp
    · unfold totalVariation
      have hne : (0 : ZMod n) ≠ -1 := by
        intro h
        have h1 : (1 : ZMod n) = 0 := by linear_combination h
        have := congrArg ZMod.val h1
        rw [ZMod.val_one, ZMod.val_zero] at this
        omega
      have hterm : ∀ e : ZMod n,
          |(if e + 1 = (0 : ZMod n) then (1 : ℝ) else 0) - (if e = 0 then 1 else 0)| =
            (if e = -1 then 1 else 0) + (if e = 0 then 1 else 0) := fun e => by
        have hiff : e + 1 = 0 ↔ e = -1 := ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by rw [h]; ring⟩
        by_cases h1 : e = -1
        · simp [h1, hne.symm]
        · by_cases h2 : e = 0
          · simp [h2, hne]
          · simp [hiff, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      norm_num
    · simp [hp_id, hw0]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    let f : ZMod n → ℝ := fun x => if x.val < 2 * k then 1 else 0
    let e₁ : ZMod n := ((2 * k - 1 : ℕ) : ZMod n)
    let e₂ : ZMod n := ((n - 1 : ℕ) : ZMod n)
    have he₁_val : e₁.val = 2 * k - 1 := ZMod.val_natCast_of_lt (by omega)
    have he₂_val : e₂.val = n - 1 := ZMod.val_natCast_of_lt (by omega)
    have he_ne : e₁ ≠ e₂ := by
      intro h
      have := congrArg ZMod.val h
      rw [he₁_val, he₂_val] at this
      omega
    have hdiff : ∀ e : ZMod n,
        f (e + 1) - f e = (if e = e₂ then 1 else 0) - (if e = e₁ then 1 else 0) := fun e => by
      have he_lt : e.val < n := ZMod.val_lt e
      have hval1 : (e + 1).val = (e.val + 1) % n := by rw [ZMod.val_add, ZMod.val_one]
      have he1_iff : e = e₁ ↔ e.val = 2 * k - 1 :=
        ⟨fun h => by rw [h, he₁_val], fun h => by rw [← ZMod.natCast_zmod_val e, h]⟩
      have he2_iff : e = e₂ ↔ e.val = n - 1 :=
        ⟨fun h => by rw [h, he₂_val], fun h => by rw [← ZMod.natCast_zmod_val e, h]⟩
      by_cases h1 : e.val = 2 * k - 1
      · have hsucc : (e + 1).val = 2 * k := by
          rw [hval1, Nat.mod_eq_of_lt (by omega)]
          omega
        simp [f, he1_iff, he2_iff, h1, hsucc, show 2 * k - 1 < 2 * k by omega,
          show 2 * k - 1 ≠ n - 1 by omega]
      · by_cases h2 : e.val = n - 1
        · have hsucc : (e + 1).val = 0 := by
            rw [hval1, show e.val + 1 = n by omega, Nat.mod_self]
          simp [f, he1_iff, he2_iff, h2, hsucc, show ¬ (n - 1 < 2 * k) by omega,
            show 0 < 2 * k by omega, show n - 1 ≠ 2 * k - 1 by omega]
        · have hsucc : (e + 1).val = e.val + 1 := by
            rw [hval1, Nat.mod_eq_of_lt (by omega)]
          have hiff : e.val + 1 < 2 * k ↔ e.val < 2 * k := by omega
          simp [f, he1_iff, he2_iff, h1, h2, hsucc, hiff]
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x
      dsimp [f]
      split_ifs <;> simp
    · unfold totalVariation
      have habs : ∀ e : ZMod n,
          |f (e + 1) - f e| = (if e = e₂ then 1 else 0) + (if e = e₁ then 1 else 0) := fun e => by
        rw [hdiff e]
        by_cases h1 : e = e₁
        · simp [h1, he_ne]
        · by_cases h2 : e = e₂
          · simp [h2, he_ne.symm]
          · simp [h1, h2]
      simp_rw [habs, Finset.sum_add_distrib]
      norm_num
    · have hnotboth : ∀ x : ZMod n, ¬ (covers p k x e₁ ∧ covers p k x e₂) := fun x ⟨hc1, hc2⟩ => by
        have hlen : len p k x ≤ 2 * k := len_le hband x
        set v := (p x).val
        have hv_lt : v < n := ZMod.val_lt (p x)
        by_cases hv : v < 2 * k
        · have hsub : e₂ - p x = ((n - 1 - v : ℕ) : ZMod n) := by
            apply sub_eq_of_eq_add
            change ((n - 1 : ℕ) : ZMod n) = ((n - 1 - v : ℕ) : ZMod n) + p x
            rw [← ZMod.natCast_zmod_val (p x), ← Nat.cast_add]
            congr 1
            omega
          have hval : (e₂ - p x).val = n - 1 - v := by
            rw [hsub, ZMod.val_natCast_of_lt (by omega)]
          change (e₂ - p x).val < len p k x at hc2
          omega
        · have hsub : e₁ - p x = ((n + 2 * k - 1 - v : ℕ) : ZMod n) := by
            apply sub_eq_of_eq_add
            change ((2 * k - 1 : ℕ) : ZMod n) = ((n + 2 * k - 1 - v : ℕ) : ZMod n) + p x
            rw [← ZMod.natCast_zmod_val (p x), ← Nat.cast_add]
            have hadd : n + 2 * k - 1 - v + v = n + (2 * k - 1) := by omega
            rw [hadd, Nat.cast_add, ZMod.natCast_self, zero_add]
          have hval : (e₁ - p x).val = n + 2 * k - 1 - v := by
            rw [hsub, ZMod.val_natCast_of_lt (by omega)]
          change (e₁ - p x).val < len p k x at hc1
          omega
      have hterm : ∀ x : ZMod n,
          |f (x + (k : ZMod n)) - f (p x)| =
            (if covers p k x e₂ then (1 : ℝ) else 0) + (if covers p k x e₁ then 1 else 0) := fun x => by
        rw [diff_eq_sum_covers hkn hband f x]
        have hsum_eq :
            (∑ e : ZMod n, if covers p k x e then f (e + 1) - f e else 0) =
              (if covers p k x e₂ then (1 : ℝ) else 0) - (if covers p k x e₁ then 1 else 0) := by
          simp_rw [hdiff]
          have hsplit : ∀ e : ZMod n,
              (if covers p k x e then (if e = e₂ then (1 : ℝ) else 0) - (if e = e₁ then 1 else 0) else 0) =
                (if e = e₂ then (if covers p k x e then (1 : ℝ) else 0) else 0) -
                (if e = e₁ then (if covers p k x e then (1 : ℝ) else 0) else 0) := fun e => by
            split_ifs <;> ring
          simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp
        rw [hsum_eq]
        have hnb := hnotboth x
        by_cases hc1 : covers p k x e₁ <;> by_cases hc2 : covers p k x e₂
        · exact (hnb ⟨hc1, hc2⟩).elim
        · simp [hc1, hc2]
        · simp [hc1, hc2]
        · simp [hc1, hc2]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hcount : ∀ e : ZMod n,
          (∑ x : ZMod n, if covers p k x e then (1 : ℝ) else 0) = (k : ℝ) - winding p k := fun e => by
        have h1 : (∑ x : ZMod n, if covers p k x e then (1 : ℝ) else 0) = (covCount p k e : ℝ) := by
          unfold covCount
          simp [Finset.sum_boole]
        rw [h1]
        exact_mod_cast covCount_eq hkn hband e
      rw [hcount e₂, hcount e₁]
      ring

private lemma winding_eq_k (hband : banded p k)
    (hw : winding p k = k) (x : ZMod n) : p x = x + (k : ZMod n) := by
  have hsum : ∑ y : ZMod n, (len p k y : ℤ) = 0 := by
    simp_rw [len_cast hband, Finset.sum_sub_distrib]
    have hconst : ∑ _ : ZMod n, (k : ℤ) = (n : ℤ) * k := by simp [ZMod.card]
    rw [hconst, show (∑ y : ZMod n, signed p k y) = sumDisplacement (signed p k) from rfl,
      sumDisplacement_eq hband, hw, sub_self]
  have hsum_nat : ∑ y : ZMod n, len p k y = 0 := by exact_mod_cast hsum
  have hlen0 : len p k x = 0 :=
    Finset.sum_eq_zero_iff.mp hsum_nat x (Finset.mem_univ x)
  have := p_add_len hband x
  rw [hlen0, Nat.cast_zero, add_zero] at this
  exact this

private lemma dynamics (hband : banded p k) (m : ℕ) :
    (∀ x, (p ^ m) x = x + (accumulated p (signed p k) m x : ZMod n)) ∧
    (∀ x, |accumulated p (signed p k) m x| ≤ (m : ℤ) * k) ∧
    sumDisplacement (accumulated p (signed p k) m) = (n : ℤ) * (m * winding p k) := by
  induction m with
  | zero =>
    refine ⟨fun x => by simp [accumulated], fun x => by simp [accumulated], ?_⟩
    simp [sumDisplacement, accumulated]
  | succ m ih =>
    rcases ih with ⟨ih_pos, ih_abs, ih_sum⟩
    refine ⟨fun x => ?_, fun x => ?_, ?_⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, (signed_spec hband ((p ^ m) x)).2]
      nth_rw 1 [ih_pos x]
      simp [accumulated, add_assoc]
    · simp only [accumulated]
      calc |accumulated p (signed p k) m x + signed p k ((p ^ m) x)|
          ≤ |accumulated p (signed p k) m x| + |signed p k ((p ^ m) x)| := abs_add_le _ _
        _ ≤ (m : ℤ) * k + k := add_le_add (ih_abs x) (signed_spec hband ((p ^ m) x)).1
        _ = ((m + 1 : ℕ) : ℤ) * k := by push_cast; ring
    · unfold sumDisplacement
      simp_rw [accumulated]
      rw [Finset.sum_add_distrib]
      have hcomp : ∑ x : ZMod n, signed p k ((p ^ m) x) = sumDisplacement (signed p k) :=
        Equiv.sum_comp (p ^ m) (signed p k)
      rw [hcomp, show (∑ x : ZMod n, accumulated p (signed p k) m x) =
        sumDisplacement (accumulated p (signed p k) m) from rfl,
        ih_sum, sumDisplacement_eq hband]
      push_cast
      ring

private lemma comparePerm_eq_add_gap (hband : banded p k) (y : ZMod n) :
    comparePerm p k y = y + (gap p k y : ZMod n) := by
  have h := p_add_len hband (p.symm y)
  rw [Equiv.apply_symm_apply] at h
  change p.symm y + (k : ZMod n) = y + (gap p k y : ZMod n)
  exact h.symm

private lemma gap_lt (hkn : 2 * k < n) (hband : banded p k) (y : ZMod n) :
    gap p k y < n :=
  len_lt hkn hband (p.symm y)

private lemma comparePerm_eq_self_iff (hkn : 2 * k < n) (hband : banded p k) (y : ZMod n) :
    comparePerm p k y = y ↔ gap p k y = 0 := by
  rw [comparePerm_eq_add_gap hband y]
  constructor
  · intro h
    have h0 : (gap p k y : ZMod n) = 0 := add_left_cancel (h.trans (add_zero y).symm)
    have := congrArg ZMod.val h0
    rwa [ZMod.val_natCast_of_lt (gap_lt hkn hband y), ZMod.val_zero] at this
  · intro h
    rw [h, Nat.cast_zero, add_zero]

private lemma winding_eq_k_sub_one (hkn : 2 * k < n) (hband : banded p k)
    (hw : winding p k = (k : ℤ) - 1) :
    (comparePerm p k).IsCycle ∧
      ∀ x (j : ℕ), 0 < j → j < gap p k x →
        comparePerm p k (x + (j : ZMod n)) = x + (j : ZMod n) := by
  have hcov1 : ∀ e : ZMod n, covCount p k e = 1 := fun e => by
    have := covCount_eq hkn hband e
    rw [hw] at this
    omega
  have hexists_unique : ∀ e : ZMod n, ∃! y : ZMod n, (e - y).val < gap p k y := fun e => by
    have hcard : (Finset.univ.filter (fun x : ZMod n => covers p k x e)).card = 1 := hcov1 e
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hmem : x ∈ Finset.univ.filter (fun x : ZMod n => covers p k x e) := by
      rw [hx]; exact Finset.mem_singleton_self x
    refine ⟨p x, ?_, ?_⟩
    · have hc := (Finset.mem_filter.mp hmem).2
      simpa [covers, gap, len] using hc
    · intro y hy
      have hymem : p.symm y ∈ Finset.univ.filter (fun x : ZMod n => covers p k x e) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [covers, gap, len] using hy
      rw [hx, Finset.mem_singleton] at hymem
      exact p.symm_apply_eq.mp hymem
  have hunique : ∀ e y₁ y₂ : ZMod n,
      (e - y₁).val < gap p k y₁ → (e - y₂).val < gap p k y₂ → y₁ = y₂ := fun e y₁ y₂ h1 h2 => by
    obtain ⟨y, _, hyu⟩ := hexists_unique e
    exact (hyu y₁ h1).trans (hyu y₂ h2).symm
  refine ⟨?_, ?_⟩
  · set π := comparePerm p k
    obtain ⟨a, ha_cov, _⟩ := hexists_unique 0
    have hgap_a : 0 < gap p k a := lt_of_le_of_lt (Nat.zero_le _) ha_cov
    have hπa : π a ≠ a := by
      rw [ne_eq, comparePerm_eq_self_iff hkn hband a]
      omega
    have hπ_iter_ne : ∀ m : ℕ, π ((π ^ m) a) ≠ (π ^ m) a := fun m heq => by
      have h1 : (π ^ m) (π a) = (π ^ m) a := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
        exact heq
      exact hπa ((π ^ m).injective h1)
    have hgap_iter_pos : ∀ m : ℕ, 0 < gap p k ((π ^ m) a) := fun m => by
      have hne := hπ_iter_ne m
      rw [ne_eq, comparePerm_eq_self_iff hkn hband] at hne
      exact Nat.pos_of_ne_zero hne
    let S : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, gap p k ((π ^ i) a)
    have hS0 : S 0 = 0 := by simp [S]
    have hS_succ : ∀ m, S (m + 1) = S m + gap p k ((π ^ m) a) := fun m =>
      Finset.sum_range_succ (fun i => gap p k ((π ^ i) a)) m
    have hiter : ∀ m : ℕ, (π ^ m) a = a + (Nat.cast (S m) : ZMod n) := fun m => by
      induction m with
      | zero => simp [hS0]
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, comparePerm_eq_add_gap hband, hS_succ, Nat.cast_add,
          ← add_assoc]
        nth_rw 1 [ih]
    have hS_ge : ∀ m : ℕ, m ≤ S m := fun m => by
      induction m with
      | zero => simp [hS0]
      | succ m ih =>
        have hpos := hgap_iter_pos m
        rw [hS_succ]
        omega
    have hblock : ∀ m r : ℕ, r < S m → ∃ i < m, S i ≤ r ∧ r < S (i + 1) := fun m => by
      induction m with
      | zero => intro r hr; simp [hS0] at hr
      | succ m ih =>
        intro r hr
        by_cases hlt : r < S m
        · obtain ⟨i, hi, h1, h2⟩ := ih r hlt
          exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, Nat.le_of_not_lt hlt, hr⟩
    refine ⟨a, hπa, fun b hb => ?_⟩
    have hgap_b : 0 < gap p k b := by
      rw [ne_eq, comparePerm_eq_self_iff hkn hband] at hb
      exact Nat.pos_of_ne_zero hb
    set r := (b - a).val
    have hr_lt : r < S n := lt_of_lt_of_le (ZMod.val_lt (b - a)) (hS_ge n)
    obtain ⟨i, _, hSi_le, hSi_lt⟩ := hblock n r hr_lt
    have hcov_i : (b - (π ^ i) a).val < gap p k ((π ^ i) a) := by
      have hsub : b - (π ^ i) a = ((r - S i : ℕ) : ZMod n) := by
        rw [hiter i, Nat.cast_sub hSi_le]
        have hba : a + (r : ZMod n) = b := by
          rw [ZMod.natCast_zmod_val, add_sub_cancel]
        linear_combination -hba
      have hdiff_lt : r - S i < gap p k ((π ^ i) a) := by
        rw [hS_succ] at hSi_lt
        omega
      rw [hsub, ZMod.val_natCast_of_lt (lt_trans hdiff_lt (gap_lt hkn hband _))]
      exact hdiff_lt
    have hcov_b : (b - b).val < gap p k b := by
      simpa using hgap_b
    have heq : (π ^ i) a = b := hunique b ((π ^ i) a) b hcov_i hcov_b
    exact ⟨(i : ℤ), by simpa [zpow_natCast] using heq⟩
  · intro x j hj_pos hj_lt
    set e : ZMod n := x + (j : ZMod n)
    have hj_n : j < n := lt_trans hj_lt (gap_lt hkn hband x)
    have hcov_x : (e - x).val < gap p k x := by
      rw [show e - x = (j : ZMod n) by simp [e], ZMod.val_natCast_of_lt hj_n]
      exact hj_lt
    have he_ne_x : e ≠ x := by
      intro h
      have h0 : (j : ZMod n) = 0 := add_left_cancel (h.trans (add_zero x).symm)
      have := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hj_n, ZMod.val_zero] at this
      omega
    have hgap0 : gap p k e = 0 := by
      by_contra hne
      have hcov_e : (e - e).val < gap p k e := by
        simpa using Nat.pos_of_ne_zero hne
      exact he_ne_x (hunique e e x hcov_e hcov_x)
    exact (comparePerm_eq_self_iff hkn hband e).mpr hgap0

end Helpers

end OMA.S_mo_366137_Proof

theorem OMA.solution : type_of% @OMA.S_mo_366137.main := by
  intro n k _ p hkn hband
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_366137_Proof.signed_spec hband
  · exact OMA.S_mo_366137_Proof.signed_unique hkn hband
  · exact OMA.S_mo_366137_Proof.sumDisplacement_eq hband
  · exact OMA.S_mo_366137_Proof.abs_winding_le hband
  · exact OMA.S_mo_366137_Proof.tv_bound hkn hband
  · exact OMA.S_mo_366137_Proof.sharpness hkn hband
  · exact OMA.S_mo_366137_Proof.winding_eq_k hband
  · exact OMA.S_mo_366137_Proof.dynamics hband
  · exact OMA.S_mo_366137_Proof.winding_eq_k_sub_one hkn hband
