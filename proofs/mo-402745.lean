import OMAStatements.S_mo_402745
import Mathlib

/-!
Proof for MathOverflow 402745: per[|j-k|] over an odd prime p is -1/2 modulo p.

The argument is the cyclic-group-action proof given in the answer at the source. Rotation
x ↦ x+1 acts on permutations by conjugation; modulo p the weight of a permutation is
invariant (the sign changes at the last point cancel in pairs), and the action has order p,
so the total weight is congruent to the weight of the fixed points. These are the rotations
x ↦ x+k, whose weight is (-1)^k k^p = (-1)^k k, and the alternating sum over k < p is (p-1)/2.
-/
namespace OMA.P_mo_402745

open Finset Equiv Fin.NatCast

/-- The rotation `x ↦ x + 1` of `Fin (q+1)`. -/
abbrev T (q : ℕ) : Perm (Fin (q + 1)) := finRotate (q + 1)

lemma T_apply {q : ℕ} (i : Fin (q + 1)) : T q i = i + 1 := by
  simp [T, finRotate_apply]

lemma Tpow_apply {q : ℕ} (k : ℕ) (i : Fin (q + 1)) : (T q ^ k) i = i + (k : Fin (q + 1)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, T_apply, Nat.cast_succ, add_assoc]

lemma Tpow_card (q : ℕ) : T q ^ (q + 1) = 1 := by
  ext i; rw [Tpow_apply]; simp

/-- The weight of a permutation modulo `q + 1`. -/
def wt (q : ℕ) (σ : Perm (Fin (q + 1))) : ZMod (q + 1) :=
  ∏ i, ((|((σ i : ℕ) : ℤ) - ((i : ℕ) : ℤ)| : ℤ) : ZMod (q + 1))

/-- The sign attached to the last point. -/
def sg (q : ℕ) (u : Fin (q + 1)) : ZMod (q + 1) := if u = Fin.last q then -1 else 1

lemma hq0 (q : ℕ) : ((q : ZMod (q + 1)) + 1) = 0 := by
  exact_mod_cast ZMod.natCast_self (q + 1)

lemma key (q : ℕ) (u v : Fin (q + 1)) :
    ((|((T q u : ℕ) : ℤ) - ((T q v : ℕ) : ℤ)| : ℤ) : ZMod (q + 1)) =
      sg q u * sg q v * ((|((u : ℕ) : ℤ) - ((v : ℕ) : ℤ)| : ℤ) : ZMod (q + 1)) := by
  have hu := coe_finRotate (n := q) u
  have hv := coe_finRotate (n := q) v
  simp only [T, sg]
  rw [hu, hv]
  have hlu : u = Fin.last q ↔ (u : ℕ) = q := by
    constructor
    · rintro rfl; simp
    · intro h; exact Fin.ext (by simp [h])
  have hlv : v = Fin.last q ↔ (v : ℕ) = q := by
    constructor
    · rintro rfl; simp
    · intro h; exact Fin.ext (by simp [h])
  have hub := u.isLt
  have hvb := v.isLt
  have h0 := hq0 q
  by_cases a : u = Fin.last q <;> by_cases b : v = Fin.last q
  · simp only [if_pos a, if_pos b]
    have ha := hlu.mp a; have hb := hlv.mp b
    rw [ha, hb]; simp
  · simp only [if_pos a, if_neg b]
    have ha := hlu.mp a
    have hb : (v : ℕ) < q := by
      have := (not_congr hlv).mp b; omega
    rw [ha]
    rw [abs_of_neg (by push_cast; omega), abs_of_pos (by omega)]
    push_cast
    linear_combination h0
  · simp only [if_neg a, if_pos b]
    have hb := hlv.mp b
    have ha : (u : ℕ) < q := by
      have := (not_congr hlu).mp a; omega
    rw [hb]
    rw [abs_of_pos (by push_cast; omega), abs_of_neg (by omega)]
    push_cast
    linear_combination h0
  · simp only [if_neg a, if_neg b]
    push_cast
    ring_nf

/-- Conjugation by the rotation. -/
def conj (q : ℕ) (σ : Perm (Fin (q + 1))) : Perm (Fin (q + 1)) := T q * σ * (T q)⁻¹

lemma wt_conj (q : ℕ) (σ : Perm (Fin (q + 1))) : wt q (conj q σ) = wt q σ := by
  unfold wt
  rw [← Equiv.prod_comp (T q)]
  have : ∀ j, ((|(((conj q σ) (T q j) : ℕ) : ℤ) - ((T q j : ℕ) : ℤ)| : ℤ) : ZMod (q + 1)) =
      sg q (σ j) * sg q j * ((|((σ j : ℕ) : ℤ) - ((j : ℕ) : ℤ)| : ℤ) : ZMod (q + 1)) := by
    intro j
    simp only [conj, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    exact key q (σ j) j
  simp only [this, prod_mul_distrib]
  rw [Equiv.prod_comp σ (sg q)]
  have hs : (∏ j, sg q j) * (∏ j, sg q j) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro j _
    unfold sg; split_ifs <;> ring
  rw [hs, one_mul]

lemma conj_iter (q k : ℕ) (σ : Perm (Fin (q + 1))) :
    (conj q)^[k] σ = T q ^ k * σ * (T q ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [conj, pow_succ', mul_inv_rev]
    group

lemma conj_iter_card (q : ℕ) (σ : Perm (Fin (q + 1))) : (conj q)^[q + 1] σ = σ := by
  rw [conj_iter, Tpow_card]; simp

/-- Permutations with a marker below their weight. -/
abbrev Marked (q : ℕ) := {x : Perm (Fin (q + 1)) × Fin (q + 1) // (x.2 : ℕ) < (wt q x.1).val}

def F (q : ℕ) : Function.End (Marked q) :=
  fun x => ⟨(conj q x.1.1, x.1.2), by rw [wt_conj]; exact x.2⟩

lemma F_pow (q n : ℕ) (x : Marked q) : ((F q ^ n) x).1 = ((conj q)^[n] x.1.1, x.1.2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    change ((F q ^ n) (F q x)).1 = _
    rw [ih]
    rfl

lemma F_pow_card (q : ℕ) : F q ^ (q + 1) ^ 1 = 1 := by
  rw [pow_one]
  funext x
  apply Subtype.ext
  rw [F_pow, conj_iter_card]
  rfl

lemma card_marked (q : ℕ) (Q : Perm (Fin (q + 1)) → Prop) [DecidablePred Q] :
    Fintype.card {x : Perm (Fin (q + 1)) × Fin (q + 1) //
      (x.2 : ℕ) < (wt q x.1).val ∧ Q x.1} = ∑ σ ∈ univ.filter Q, (wt q σ).val := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type, sum_filter]
  apply sum_congr rfl
  intro σ _
  by_cases hQ : Q σ
  · simp only [hQ, and_true, if_true]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < (wt q σ).val then 1 else 0), sum_boole]
    have hlt : (wt q σ).val < q + 1 := ZMod.val_lt _
    have : (range (q + 1)).filter (fun i => i < (wt q σ).val) = range (wt q σ).val := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]; simp
  · simp [hQ]

lemma sum_eq_sum_fixed (q : ℕ) [Fact (Nat.Prime (q + 1))] :
    ∑ σ, wt q σ = ∑ σ ∈ univ.filter (fun σ => conj q σ = σ), wt q σ := by
  classical
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := q + 1) (n := 1) (F_pow_card q)
  have h1 : Fintype.card (Marked q) = ∑ σ, (wt q σ).val := by
    have := card_marked q (fun _ => True)
    rw [filter_true_of_mem (by simp)] at this
    rw [← this]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp))
  have h2 : Fintype.card (Function.fixedPoints (F q)) =
      ∑ σ ∈ univ.filter (fun σ => conj q σ = σ), (wt q σ).val := by
    rw [← card_marked]
    refine Fintype.card_congr ?_
    refine (Equiv.subtypeEquivRight ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun x : Perm (Fin (q + 1)) × Fin (q + 1) => (x.2 : ℕ) < (wt q x.1).val)
      (fun x => conj q x.1 = x.1))
    intro x
    change F q x = x ↔ _
    constructor
    · intro h; have := congrArg (fun y : Marked q => y.1.1) h; exact this
    · intro h; apply Subtype.ext; exact Prod.ext h rfl
  rw [h1] at hmod
  have hmod2 : (∑ σ, (wt q σ).val) ≡
      ∑ σ ∈ univ.filter (fun σ => conj q σ = σ), (wt q σ).val [MOD q + 1] := by
    rw [← h2]; convert hmod
  have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod2
  push_cast [ZMod.natCast_zmod_val] at this
  exact this

lemma fixed_eq (q : ℕ) :
    univ.filter (fun σ => conj q σ = σ) = (range (q + 1)).image (fun k => T q ^ k) := by
  ext σ
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
  constructor
  · intro h
    have hc : T q * σ = σ * T q := by
      have := h; unfold conj at this
      rw [mul_inv_eq_iff_eq_mul] at this; exact this
    have hstep : ∀ j : ℕ, σ (j : Fin (q + 1)) = σ 0 + (j : Fin (q + 1)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have e := congrArg (fun τ : Perm (Fin (q + 1)) => τ (j : Fin (q + 1))) hc
        simp only [Perm.mul_apply, T_apply] at e
        rw [Nat.cast_succ, ← e, ih, add_assoc]
    refine ⟨(σ 0 : ℕ), (σ 0).isLt, Equiv.ext fun i => ?_⟩
    have h1 := hstep (i : ℕ)
    rw [Fin.cast_val_eq_self] at h1
    rw [Tpow_apply, Fin.cast_val_eq_self, h1]; exact add_comm _ _
  · rintro ⟨k, _, rfl⟩
    unfold conj
    rw [← pow_succ', pow_succ, mul_inv_cancel_right]

lemma Tpow_inj (q : ℕ) : Set.InjOn (fun k => T q ^ k) (range (q + 1) : Set ℕ) := by
  intro a ha b hb h
  simp only [coe_range, Set.mem_Iio] at ha hb
  have e := congrArg (fun τ : Perm (Fin (q + 1)) => ((τ 0 : Fin (q + 1)) : ℕ)) h
  simp only [Tpow_apply, zero_add, Fin.val_natCast] at e
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e

lemma wt_Tpow (q : ℕ) [Fact (Nat.Prime (q + 1))] (k : ℕ) (hk : k < q + 1) :
    wt q (T q ^ k) = (-1) ^ k * (k : ZMod (q + 1)) := by
  unfold wt
  have hv : ∀ i : Fin (q + 1), (((T q ^ k) i : Fin (q + 1)) : ℕ) = ((i : ℕ) + k) % (q + 1) := by
    intro i
    rw [Tpow_apply, Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hk]
  simp only [hv]
  rw [Fin.prod_univ_eq_prod_range
    (fun i => ((|(((i + k) % (q + 1) : ℕ) : ℤ) - (i : ℤ)| : ℤ) : ZMod (q + 1))) (q + 1)]
  have hsplit : q + 1 = (q + 1 - k) + k := by omega
  have hpr := prod_range_add
    (fun i => ((|(((i + k) % (q + 1) : ℕ) : ℤ) - (i : ℤ)| : ℤ) : ZMod (q + 1))) (q + 1 - k) k
  rw [← hsplit] at hpr
  rw [hpr]
  have hA : ∀ i ∈ range (q + 1 - k),
      ((|(((i + k) % (q + 1) : ℕ) : ℤ) - (i : ℤ)| : ℤ) : ZMod (q + 1)) = (k : ZMod (q + 1)) := by
    intro i hi
    rw [mem_range] at hi
    rw [Nat.mod_eq_of_lt (by omega)]
    push_cast
    rw [show ((i : ℤ) + k - i) = k by ring, abs_of_nonneg (by positivity)]
    push_cast; ring
  have hB : ∀ x ∈ range k,
      ((|((((q + 1 - k + x) + k) % (q + 1) : ℕ) : ℤ) - ((q + 1 - k + x : ℕ) : ℤ)| : ℤ) :
        ZMod (q + 1)) = -(k : ZMod (q + 1)) := by
    intro x hx
    rw [mem_range] at hx
    rw [show q + 1 - k + x + k = x + (q + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    rw [show ((x : ℕ) : ℤ) - ((q + 1 - k + x : ℕ) : ℤ) = -((q + 1 - k : ℕ) : ℤ) by push_cast [Nat.cast_sub hk.le]; ring]
    rw [abs_neg, abs_of_nonneg (by positivity)]
    push_cast [Nat.cast_sub hk.le]
    have h0 := hq0 q
    linear_combination h0
  rw [prod_congr rfl hA, prod_congr rfl hB, prod_const, prod_const, card_range, card_range,
    neg_pow, mul_comm ((-1 : ZMod (q + 1)) ^ k), ← mul_assoc, ← pow_add,
    show q + 1 - k + k = q + 1 by omega, ZMod.pow_card, mul_comm]

lemma alt_sum {R : Type*} [CommRing R] (m : ℕ) :
    ∑ k ∈ range (2 * m + 1), (-1 : R) ^ k * (k : R) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have e1 : (-1 : R) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    have e2 : (-1 : R) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, e1]; ring
    rw [e1, e2]; push_cast; ring

theorem main_proof : ∀ p : ℕ, p.Prime → Odd p →
    (p : ℤ) ∣ 2 * Matrix.permanent
      (Matrix.of fun j k : Fin p => |((j : ℕ) : ℤ) - ((k : ℕ) : ℤ)|) + 1 := by
  intro p hp hodd
  obtain ⟨m, rfl⟩ := hodd
  have : Fact (Nat.Prime (2 * m + 1)) := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hper : ((Matrix.permanent
      (Matrix.of fun j k : Fin (2 * m + 1) => |((j : ℕ) : ℤ) - ((k : ℕ) : ℤ)|) : ℤ) :
        ZMod (2 * m + 1)) = ∑ σ, wt (2 * m) σ := by
    rw [Matrix.permanent]
    push_cast
    rfl
  push_cast
  rw [hper, sum_eq_sum_fixed, fixed_eq, sum_image (Tpow_inj _)]
  rw [sum_congr rfl (fun k hk => wt_Tpow (2 * m) k (mem_range.mp hk)), alt_sum]
  have := hq0 (2 * m)
  push_cast at this
  linear_combination this

end OMA.P_mo_402745

theorem OMA.solution : type_of% @OMA.S_mo_402745.main :=
  OMA.P_mo_402745.main_proof
