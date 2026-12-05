import OMAStatements.S_mo_309293
open Finset
open scoped BigOperators
namespace DAG309293

abbrev V (m : ℕ) := Fin (2^m)

def halves (m : ℕ) : V m ⊕ V m ≃ V (m+1) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

lemma sum_halves (m : ℕ) (f : V (m+1) → ℝ) :
    ∑ u, f u = (∑ u, f (halves m (.inl u))) + ∑ u, f (halves m (.inr u)) := by
  rw [← (halves m).sum_comp f, Fintype.sum_sum_type]

lemma left_lt_right (m : ℕ) (u v : V m) : halves m (.inl u) < halves m (.inr v) := by
  change u.val < 2^m + v.val
  omega

lemma left_lt (m : ℕ) (u v : V m) : halves m (.inl u) < halves m (.inl v) ↔ u < v := Iff.rfl
lemma right_lt (m : ℕ) (u v : V m) : halves m (.inr u) < halves m (.inr v) ↔ u < v := by
  change 2^m + u.val < 2^m + v.val ↔ u.val < v.val
  omega

noncomputable def wt : (m : ℕ) → V m → V m → ℝ
  | 0, _, _ => 0
  | m+1, u, v =>
    match (halves m).symm u, (halves m).symm v with
    | .inl a, .inl b => wt m a b
    | .inr a, .inr b => wt m a b
    | .inl _, .inr _ => 1 / (2:ℝ)^m
    | .inr _, .inl _ => 0

@[simp] lemma wt_ll (m : ℕ) (u v : V m) : wt (m+1) (halves m (.inl u)) (halves m (.inl v)) = wt m u v := by
  simp [wt]
@[simp] lemma wt_rr (m : ℕ) (u v : V m) : wt (m+1) (halves m (.inr u)) (halves m (.inr v)) = wt m u v := by
  simp [wt]
@[simp] lemma wt_lr (m : ℕ) (u v : V m) : wt (m+1) (halves m (.inl u)) (halves m (.inr v)) = 1/(2:ℝ)^m := by
  simp [wt]
@[simp] lemma wt_rl (m : ℕ) (u v : V m) : wt (m+1) (halves m (.inr u)) (halves m (.inl v)) = 0 := by
  simp [wt]

lemma wt_nonneg (m : ℕ) (u v : V m) : 0 ≤ wt m u v := by
  induction m with
  | zero => simp [wt]
  | succ m ih =>
    obtain ⟨u,rfl⟩ := (halves m).surjective u
    obtain ⟨v,rfl⟩ := (halves m).surjective v
    cases u <;> cases v <;> simp [ih] <;> positivity

lemma wt_forward (m : ℕ) (u v : V m) (h : wt m u v ≠ 0) : u < v := by
  induction m with
  | zero => exact (h rfl).elim
  | succ m ih =>
    obtain ⟨u,rfl⟩ := (halves m).surjective u
    obtain ⟨v,rfl⟩ := (halves m).surjective v
    cases u with
    | inl a =>
      cases v with
      | inl b => exact (left_lt m a b).2 (ih _ _ (by simpa using h))
      | inr b => exact left_lt_right m a b
    | inr a =>
      cases v with
      | inl b => exact (h (wt_rl m a b)).elim
      | inr b => exact (right_lt m a b).2 (ih _ _ (by simpa using h))

lemma wt_rows_cols (m : ℕ) : (∀ u, ∑ v, wt m u v ≤ (m : ℝ)) ∧ (∀ v, ∑ u, wt m u v ≤ (m : ℝ)) := by
  induction m with
  | zero => simp [wt]
  | succ m ih =>
    have he : (∑ _ : V m, 1/(2:ℝ)^m) = 1 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    constructor <;> intro i <;> obtain ⟨i,rfl⟩ := (halves m).surjective i <;> cases i <;>
      rw [sum_halves] <;> simp only [wt_ll, wt_lr, wt_rl, wt_rr, he, sum_const_zero, add_zero,
        zero_add, Nat.cast_succ] <;> linarith [ih.1 ‹V m›, ih.2 ‹V m›]

section Distributions
variable {k : ℕ}
noncomputable def hist {m : ℕ} (r : V m → Fin k) (i : Fin k) : ℝ :=
  (∑ u, if r u = i then 1 else 0) / (2:ℝ)^m

lemma hist_nonneg {m : ℕ} (r : V m → Fin k) (i : Fin k) : 0 ≤ hist r i := by
  unfold hist
  exact div_nonneg (sum_nonneg fun u _ => by split_ifs <;> norm_num) (by positivity)

lemma hist_sum {m : ℕ} (r : V m → Fin k) : (∑ i, hist r i) = 1 := by
  simp only [hist, ← sum_div]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (show (2:ℝ)^m ≠ 0 by positivity)

lemma hist_halves {m : ℕ} (r : V (m+1) → Fin k) (i : Fin k) :
    hist r i = (hist (fun u => r (halves m (.inl u))) i + hist (fun u => r (halves m (.inr u))) i)/2 := by
  simp only [hist, pow_succ]
  rw [sum_halves m]
  ring

noncomputable def energy {m : ℕ} (r : V m → Fin k) : ℝ := ∑ i, (hist r i)^2

lemma energy_one {m : ℕ} (r : V m → Fin k) : energy r ≤ 1 := by
  rw [← hist_sum r]
  exact sum_le_sum fun i _ => by
    have hi := hist_nonneg r i
    have h1 : hist r i ≤ 1 := (single_le_sum (fun j _ => hist_nonneg r j) (mem_univ i)).trans_eq (hist_sum r)
    nlinarith [mul_nonneg hi (sub_nonneg.mpr h1)]

lemma energy_zero (r : V 0 → Fin k) : energy r = 1 := by
  have he (i : Fin k) : hist r i ^ 2 = hist r i := by
    letI : Unique (V 0) := inferInstanceAs (Unique (Fin 1))
    simp only [hist, Fintype.sum_unique, pow_zero, div_one]
    split_ifs <;> norm_num
  simpa only [energy, he] using hist_sum r

noncomputable def cross (p q : Fin k → ℝ) : ℝ := ∑ i, ∑ j, if i ≤ j then p i * q j else 0

lemma cross_self (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : 1/2 ≤ cross p p := by
  have hi (i j : Fin k) : p i*p j ≤ (if i ≤ j then p i*p j else 0) + (if j ≤ i then p j*p i else 0) := by
    have h := mul_nonneg (hp i) (hp j)
    rcases le_total i j with hij | hji
    · by_cases hji : j ≤ i <;> simp [hij,hji,mul_comm (p j),h]
    · by_cases hij : i ≤ j <;> simp [hij,hji,mul_comm (p j),h]
  have hh := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => hi i j))
  simp_rw [sum_add_distrib, ← mul_sum, hs, mul_one] at hh
  rw [hs] at hh
  have he : (∑ i : Fin k, ∑ j : Fin k, if j ≤ i then p j * p i else 0) = cross p p := by
    rw [cross, sum_comm]
  rw [he] at hh
  change 1 ≤ cross p p + cross p p at hh
  linarith

lemma cross_diff (p q : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    cross p p - cross p q ≤ ∑ j, |p j - q j| := by
  rw [cross, cross, ← sum_sub_distrib]
  calc
    (∑ i, ((∑ j, if i ≤ j then p i*p j else 0) - (∑ j, if i ≤ j then p i*q j else 0)))
      ≤ ∑ i, ∑ j, p i * |p j - q j| := by
        apply sum_le_sum
        intro i _
        rw [← sum_sub_distrib]
        apply sum_le_sum
        intro j _
        split_ifs
        · rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (hp i)
        · simpa only [sub_zero] using mul_nonneg (hp i) (abs_nonneg (p j-q j))
    _ = _ := by simp_rw [← mul_sum, ← sum_mul, hs, one_mul]

lemma cross_lower (p q : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, p i = 1) :
    1/4 - 4 * (k:ℝ) * (∑ j, (p j - q j)^2) ≤ cross p q := by
  have hnn : 0 ≤ cross p q := by
    unfold cross
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs <;> first | exact mul_nonneg (hp i) (hq j) | exact le_rfl
  have hsq := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin k))) (f := fun j => |p j - q j|)
  simp only [card_univ, Fintype.card_fin, sq_abs] at hsq
  by_cases h : 1/4 ≤ cross p q
  · have hh : 0 ≤ 4 * (k:ℝ) * ∑ j, (p j - q j)^2 := by
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · have hab : (1:ℝ)/4 ≤ ∑ j, |p j - q j| := by linarith [cross_self p hp hs, cross_diff p q hp hs]
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hab 2
    linarith

lemma hist_expect {m : ℕ} (r : V m → Fin k) (f : Fin k → ℝ) :
    (∑ i, hist r i * f i) = (∑ u, f (r u)) / (2:ℝ)^m := by
  simp only [hist, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  have he (u : V m) : (∑ i : Fin k, (if r u = i then 1 else 0) * f i) = f (r u) := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  simp only [he]

lemma cross_counts {m : ℕ} (r s : V m → Fin k) :
    cross (hist r) (hist s) = (∑ u, ∑ v, if r u ≤ s v then (1:ℝ) else 0) / ((2:ℝ)^m)^2 := by
  have h₁ (i : Fin k) :
      (∑ j, if i ≤ j then hist r i * hist s j else 0) = hist r i * ∑ j, hist s j * (if i ≤ j then 1 else 0) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  simp only [cross, h₁, hist_expect, sum_div]
  simp only [div_div, pow_two]

lemma energy_halves {m : ℕ} (r : V (m+1) → Fin k) :
    (energy (fun u => r (halves m (.inl u))) + energy (fun u => r (halves m (.inr u)))) / 2 - energy r =
      (∑ j, (hist (fun u => r (halves m (.inl u))) j - hist (fun u => r (halves m (.inr u))) j)^2) / 4 := by
  simp only [energy, hist_halves, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

noncomputable def badWeight {m : ℕ} (r : V m → Fin k) : ℝ :=
  ∑ u, ∑ v, if r u ≤ r v then wt m u v else 0

lemma bad_halves {m : ℕ} (r : V (m+1) → Fin k) :
    badWeight r = badWeight (fun u => r (halves m (.inl u))) + badWeight (fun u => r (halves m (.inr u))) +
      (2:ℝ)^m * cross (hist (fun u => r (halves m (.inl u)))) (hist (fun u => r (halves m (.inr u)))) := by
  rw [badWeight, sum_halves m]
  simp only [sum_halves m, wt_ll, wt_lr, wt_rr, wt_rl, ite_self, sum_const_zero,
    zero_add, sum_add_distrib]
  rw [cross_counts]
  have he (u v : V m) : (if r (halves m (.inl u)) ≤ r (halves m (.inr v)) then 1/(2:ℝ)^m else 0) =
      (if r (halves m (.inl u)) ≤ r (halves m (.inr v)) then (1:ℝ) else 0) / (2:ℝ)^m := by
    split_ifs <;> simp
  simp only [he, ← sum_div, badWeight]
  have hn : (2:ℝ)^m ≠ 0 := by positivity
  field_simp [hn]
  ring

lemma bad_normalized {m : ℕ} (r : V m → Fin k) : (m:ℝ)/8 - 8*(k:ℝ)*(1-energy r) ≤ badWeight r / (2:ℝ)^m := by
  induction m with
  | zero => simp [badWeight, wt, energy_zero]
  | succ m ih =>
    let l : V m → Fin k := fun u => r (halves m (.inl u))
    let t : V m → Fin k := fun u => r (halves m (.inr u))
    have he := energy_halves r
    have hc := cross_lower (hist l) (hist t) (hist_nonneg _) (hist_nonneg _) (hist_sum _)
    have hl := ih l
    have ht := ih t
    have hb : badWeight r / (2:ℝ)^(m+1) = ((badWeight l / (2:ℝ)^m + badWeight t / (2:ℝ)^m) + cross (hist l) (hist t))/2 := by
      rw [bad_halves, pow_succ]
      change (badWeight l + badWeight t + 2^m * cross (hist l) (hist t)) / (2^m * 2) = _
      have hn : (2:ℝ)^m ≠ 0 := by positivity
      field_simp [hn]
    change (energy l + energy t) / 2 - energy r = (∑ j, (hist l j - hist t j)^2) / 4 at he
    rw [hb, Nat.cast_succ]
    nlinarith [congrArg (fun x : ℝ => (k:ℝ) * x) he]

end Distributions
end DAG309293
open Finset
open scoped BigOperators
namespace DAG309293

section FiniteProbability
variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

noncomputable def mass (w : ι → α → ℝ) (P : (ι → α) → Prop) : ℝ := by
  classical
  exact ∑ x, if P x then ∏ i, w i (x i) else 0

lemma mass_univ (w : ι → α → ℝ) (hw : ∀ i, ∑ a, w i a = 1) : mass w (fun _ => True) = 1 := by
  rw [mass]
  simp only [if_true, ← Fintype.prod_sum, hw, prod_const_one]

lemma mass_mono (w : ι → α → ℝ) (hw : ∀ i a, 0 ≤ w i a) {P Q : (ι → α) → Prop}
    (h : ∀ x, P x → Q x) : mass w P ≤ mass w Q := by
  classical
  unfold mass
  apply sum_le_sum
  intro x _
  by_cases hx : P x
  · simp [hx,h x hx]
  · simp only [hx, if_false]
    split_ifs <;> first | exact prod_nonneg (fun i _ => hw i (x i)) | exact le_rfl

lemma mass_exists_le {J : Type*} [Fintype J] (w : ι → α → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (P : J → (ι → α) → Prop) : mass w (fun x => ∃ j, P j x) ≤ ∑ j, mass w (P j) := by
  classical
  simp only [mass]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  split_ifs with h
  · obtain ⟨j,hj⟩ := h
    apply le_trans _ (single_le_sum (f := fun j => if P j x then ∏ i, w i (x i) else 0)
      (fun j _ => by split_ifs <;> first | exact prod_nonneg (fun i _ => hw i (x i)) | exact le_rfl) (mem_univ j))
    rw [if_pos hj]
  · exact sum_nonneg fun j _ => by split_ifs <;> first | exact prod_nonneg (fun i _ => hw i (x i)) | exact le_rfl

lemma positive_outside (w : ι → α → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hs : ∀ i, ∑ a, w i a = 1) (P Q : (ι → α) → Prop) (hsmall : mass w P + mass w Q < 1) :
    ∃ x, (∏ i, w i (x i)) ≠ 0 ∧ ¬ P x ∧ ¬ Q x := by
  classical
  by_contra hn
  have h : mass w (fun _ => True) ≤ mass w P + mass w Q := by
    simp only [mass, if_true, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    let t := ∏ i, w i (x i)
    change t ≤ (if P x then t else 0) + (if Q x then t else 0)
    by_cases hz : t = 0
    · simp [hz]
    · have hpos : 0 ≤ t := prod_nonneg fun i _ => hw i (x i)
      by_cases hp : P x
      · rw [if_pos hp]
        exact le_add_of_nonneg_right (by split_ifs <;> first | exact hpos | exact le_rfl)
      · rw [if_neg hp, zero_add, if_pos (show Q x by
          by_contra hq
          exact hn ⟨x,hz,hp,hq⟩)]
  rw [mass_univ w hs] at h
  exact (not_lt_of_ge h) hsmall

lemma mass_exp (w : ι → α → ℝ) (hw : ∀ i a, 0 ≤ w i a) (P : (ι → α) → Prop)
    (C : ι → α → Prop) [∀ i, DecidablePred (C i)] (Z : ι → α → ℝ) (b : ℝ)
    (ht : ∀ x, P x → (∀ i, C i (x i)) ∧ b ≤ ∑ i, Z i (x i)) :
    mass w P ≤ Real.exp (-b) * ∏ i, ∑ a, if C i a then w i a * Real.exp (Z i a) else 0 := by
  classical
  rw [mass, Fintype.prod_sum, mul_sum]
  apply sum_le_sum
  intro x _
  split_ifs with h
  · obtain ⟨hc,hz⟩ := ht x h
    simp only [hc, if_true, prod_mul_distrib, ← Real.exp_sum]
    have hp : 0 ≤ ∏ i, w i (x i) := prod_nonneg fun i _ => hw i (x i)
    rw [mul_left_comm, ← Real.exp_add]
    exact le_mul_of_one_le_right hp (Real.one_le_exp_iff.mpr (by linarith))
  · exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => by split_ifs <;> first | exact mul_nonneg (hw i (x i)) (Real.exp_pos _).le | exact le_rfl)

lemma tilt (q : α → ℝ) (hs : ∑ a, q a = 1) (hit : α → Prop) [DecidablePred hit] (c : ℝ) :
    (∑ a, q a * Real.exp (if hit a then c else 0)) =
      1 + (Real.exp c - 1) * (∑ a, if hit a then q a else 0) := by
  classical
  have he (a : α) : q a * Real.exp (if hit a then c else 0) =
      q a + (Real.exp c - 1) * (if hit a then q a else 0) := by
    split_ifs <;> (try simp [Real.exp_zero]) <;> ring
  simp only [he, sum_add_distrib, ← mul_sum, hs]

lemma tilt_up (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a = 1) (hit : α → Prop) [DecidablePred hit] :
    (∑ a, q a * Real.exp (if hit a then Real.log 2 else 0)) ≤ Real.exp (∑ a, if hit a then q a else 0) := by
  classical
  rw [tilt q hs, Real.exp_log (by norm_num : (0:ℝ) < 2), show (2:ℝ)-1=1 by norm_num, one_mul]
  rw [add_comm]
  exact Real.add_one_le_exp _

lemma tilt_down (q : α → ℝ) (hq : ∀ a, 0 ≤ q a) (hs : ∑ a, q a = 1) (hit : α → Prop) [DecidablePred hit] :
    (∑ a, q a * Real.exp (if hit a then -Real.log 2 else 0)) ≤
      Real.exp (-(∑ a, if hit a then q a else 0) / 2) := by
  classical
  rw [tilt q hs, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  calc
    _ = -(∑ a, if hit a then q a else 0) / 2 + 1 := by ring
    _ ≤ _ := Real.add_one_le_exp _

lemma sum_ite_hit (hit : ι → Prop) [DecidablePred hit] :
    (∑ i, if hit i then (1:ℝ) else 0) = ((univ.filter hit).card : ℝ) := by
  simp [sum_filter]

end FiniteProbability
end DAG309293
open Finset
open scoped BigOperators
namespace DAG309293

def K : ℕ := 1024
instance : NeZero K := ⟨by decide⟩
def D : ℕ := 4096 * K * K
abbrev Slot (m : ℕ) := V m × Fin K
abbrev Sample (m : ℕ) := Slot m → Option (V m)
abbrev Code (m : ℕ) := V m → Option (Fin K × V m)

noncomputable def q {m : ℕ} (u : V m) : Option (V m) → ℝ
  | none => 1 - ∑ v, wt m u v / (m:ℝ)
  | some v => wt m u v / (m:ℝ)

lemma q_nonneg {m : ℕ} (u : V m) (a : Option (V m)) : 0 ≤ q u a := by
  cases a with
  | none =>
    unfold q
    rw [sub_nonneg, ← sum_div]
    by_cases hm : m = 0
    · simp [hm]
    · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hm)).mpr ((wt_rows_cols m).1 u)
  | some v => exact div_nonneg (wt_nonneg m u v) (Nat.cast_nonneg _)

lemma q_sum {m : ℕ} (u : V m) : ∑ a, q u a = 1 := by
  rw [Fintype.sum_option]
  simp [q]

lemma q_col {m : ℕ} (v : V m) : ∑ u, q u (some v) ≤ 1 := by
  simp only [q, ← sum_div]
  by_cases hm : m = 0
  · simp [hm]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hm)).mpr ((wt_rows_cols m).2 v)

noncomputable def w {m : ℕ} (s : Slot m) := q s.1

noncomputable def incidence {m : ℕ} (S : Finset (V m)) (s : Slot m) (a : Option (V m)) : Prop :=
  match a with
  | none => False
  | some v => s.1 ∈ S ∨ v ∈ S

instance {m : ℕ} (S : Finset (V m)) (s : Slot m) (a : Option (V m)) : Decidable (incidence S s a) := by
  cases a <;> unfold incidence <;> infer_instance

noncomputable def countInc {m : ℕ} (S : Finset (V m)) (x : Sample m) : ℕ := by
  classical
  exact (univ.filter fun s => incidence S s (x s)).card

noncomputable def bad {m k : ℕ} (r : V m → Fin k) (s : Slot m) (a : Option (V m)) : Prop :=
  match a with
  | none => False
  | some v => r s.1 ≤ r v

instance {m k : ℕ} (r : V m → Fin k) (s : Slot m) (a : Option (V m)) : Decidable (bad r s a) := by
  cases a <;> unfold bad <;> infer_instance

noncomputable def countBad {m k : ℕ} (r : V m → Fin k) (x : Sample m) : ℕ := by
  classical
  exact (univ.filter fun s => bad r s (x s)).card

noncomputable def bprob {m k : ℕ} (r : V m → Fin k) (u : V m) : ℝ := by
  classical
  exact ∑ a, if bad r (u,0) a then q u a else 0

lemma bprob_id {m k : ℕ} (r : V m → Fin k) (u : V m) :
  bprob r u = ∑ v, (if r u ≤ r v then wt m u v else 0) / (m:ℝ) := by
  classical
  unfold bprob
  rw [Fintype.sum_option]
  have hn : (if bad r (u,0) none then q u none else 0) = 0 := if_neg (by simp [bad])
  rw [hn,zero_add]
  apply sum_congr rfl
  intro v _
  by_cases hv : r u ≤ r v
  · rw [if_pos (show bad r (u,0) (some v) from hv), if_pos hv, q]
  · rw [if_neg (show ¬ bad r (u,0) (some v) from hv), if_neg hv, zero_div]

lemma bprob_nonneg {m k : ℕ} (r : V m → Fin k) (u : V m) : 0 ≤ bprob r u := by
  classical
  unfold bprob
  exact sum_nonneg fun a _ => by split_ifs <;> first | exact q_nonneg u a | norm_num

lemma bprob_large {m k : ℕ} (r : V m → Fin k) (hm : 0 < m) (hk : 128*k ≤ m) :
    (2:ℝ)^m/16 ≤ ∑ u, bprob r u := by
  rw [show (∑ u, bprob r u) = badWeight r / (m:ℝ) by simp only [bprob_id, ← sum_div, badWeight]]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (128:ℝ)*k ≤ m := by exact_mod_cast hk
  have he : 0 ≤ energy r := sum_nonneg fun _ _ => sq_nonneg _
  have hb := bad_normalized r
  have h : (m:ℝ)/16 ≤ badWeight r/(2:ℝ)^m := by
    linarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) he]
  have hh := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^m)).mp h
  apply (le_div_iff₀ hm').mpr
  linarith

lemma prob_inc {m : ℕ} (S : Finset (V m)) :
    (∑ s : Slot m, ∑ a, if incidence S s a then w s a else 0) ≤ 2 * K * (S.card:ℝ) := by
  classical
  have he (u : V m) (j : Fin K) : (∑ a, if incidence S (u,j) a then q u a else (0:ℝ)) ≤
      (if u ∈ S then 1 else 0) + ∑ v ∈ S, q u (some v) := by
    by_cases hu : u ∈ S
    · simp only [hu, if_true]
      calc
        _ ≤ ∑ a, q u a := sum_le_sum fun a _ => by split_ifs <;> first | rfl | exact q_nonneg u a
        _ ≤ _ := by rw [q_sum]; linarith [sum_nonneg (s := S) (fun v _ => q_nonneg u (some v))]
    · rw [if_neg hu, zero_add, Fintype.sum_option]
      simp only [incidence, hu, false_or, reduceCtorEq, false_and, exists_false, if_false, zero_add, Option.some.injEq, exists_eq_left, ←sum_filter]
      simp
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ u : V m, ∑ j : Fin K, ((if u ∈ S then 1 else 0) + ∑ v ∈ S, q u (some v)) :=
      sum_le_sum fun u _ => sum_le_sum fun j _ => he u j
    _ = (K:ℝ) * ((S.card:ℝ) + ∑ v ∈ S, ∑ u, q u (some v)) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ←mul_sum, sum_add_distrib, ←sum_filter, filter_mem_eq_inter, univ_inter, mul_one]
      rw [sum_comm (s := univ) (t := S)]
    _ ≤ _ := by
      have hh := sum_le_sum (s := S) (fun v _ => q_col v)
      simp only [sum_const, nsmul_eq_mul, mul_one] at hh
      have hK : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
      linarith [mul_le_mul_of_nonneg_left hh hK]

end DAG309293
open Finset
open scoped BigOperators
namespace DAG309293

lemma logtwo_lo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
lemma logtwo_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]

lemma incident_tail {m : ℕ} (S : Finset (V m)) (hS : 2048 * K * (S.card:ℝ) ≤ (2:ℝ)^m) :
    mass (@w m) (fun x => 8*2^m ≤ countInc S x) ≤ Real.exp (-(3:ℝ)*2^m) := by
  classical
  let Z : Slot m → Option (V m) → ℝ := fun s a => if incidence S s a then Real.log 2 else 0
  let b : ℝ := Real.log 2 * (8 * (2:ℝ)^m)
  have h := mass_exp (@w m) (fun s a => q_nonneg s.1 a) (fun x => 8*2^m ≤ countInc S x)
    (fun _ _ => True) Z b (by
      intro x hx
      refine ⟨fun _ => trivial, ?_⟩
      have he : (∑ s, Z s (x s)) = Real.log 2 * (countInc S x : ℝ) := by
        unfold Z countInc
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (by linarith [logtwo_lo])
      exact_mod_cast hx)
  simp only [if_true] at h
  apply h.trans
  calc
    _ ≤ Real.exp (-b) * ∏ s : Slot m, Real.exp (∑ a, if incidence S s a then w s a else 0) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact prod_le_prod (fun s _ => sum_nonneg fun a _ => mul_nonneg (q_nonneg s.1 a) (Real.exp_pos _).le)
        (fun s _ => tilt_up (w s) (q_nonneg s.1) (q_sum s.1) (incidence S s))
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
      have hp := prob_inc S
      have hl := mul_le_mul_of_nonneg_right logtwo_lo (show 0 ≤ (8:ℝ)*2^m by positivity)
      unfold b at *
      norm_num [K] at hS hp ⊢
      linarith

lemma incident_union (m : ℕ) :
    mass (@w m) (fun x => ∃ S : Finset (V m), 2048 * K * (S.card:ℝ) ≤ (2:ℝ)^m ∧ 8*2^m ≤ countInc S x) ≤ Real.exp (-(2:ℝ)*2^m) := by
  classical
  refine (mass_exists_le (@w m) (fun s a => q_nonneg s.1 a) _).trans ?_
  calc
    _ ≤ ∑ _ : Finset (V m), Real.exp (-(3:ℝ)*2^m) := by
      apply sum_le_sum
      intro S _
      by_cases hS : 2048 * K * (S.card:ℝ) ≤ (2:ℝ)^m
      · simpa only [hS, true_and] using incident_tail S hS
      · simp only [hS, false_and, mass, if_false, sum_const_zero]
        exact (Real.exp_pos _).le
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have he : (2:ℝ)^(2^m : ℕ) = Real.exp ((2:ℝ)^m * Real.log 2) := calc
        _ = Real.exp (Real.log 2)^(2^m : ℕ) := by rw [Real.exp_log (by norm_num : (0:ℝ)<2)]
        _ = Real.exp ((↑(2^m : ℕ):ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
        _ = _ := by push_cast; rfl
      rw [he, ← Real.exp_add, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left logtwo_hi (show 0 ≤ (2:ℝ)^m by positivity)
      linarith

end DAG309293
open Finset
open scoped BigOperators
namespace DAG309293

noncomputable def fits {m k : ℕ} (c : Code m) (r : V m → Fin k) : Prop :=
  ∀ u, match c u with
  | none => (r u).val = 0
  | some (_,v) => u < v ∧ (r u).val = (r v).val + 1

lemma fits_unique {m k : ℕ} (c : Code m) {r t : V m → Fin k} (hr : fits c r) (ht : fits c t) : r = t := by
  funext u
  induction u using (measure (fun u : V m => 2^m - u.val)).wf.induction with
  | h u ih =>
    apply Fin.ext
    have h₁ := hr u
    have h₂ := ht u
    cases h : c u with
    | none =>
      rw [h] at h₁ h₂
      exact h₁.trans h₂.symm
    | some jv =>
      rcases jv with ⟨j,v⟩
      rw [h] at h₁ h₂
      have huv : u.val < v.val := h₁.1
      have hv := v.isLt
      have hm : (measure (fun u : V m => 2^m-u.val)).rel v u := by
        change 2^m-v.val < 2^m-u.val
        omega
      have he := congrArg Fin.val (ih v hm)
      exact h₁.2.trans ((congrArg (·+1) he).trans h₂.2.symm)

def fixed {m : ℕ} (c : Code m) (s : Slot m) : Option (V m) :=
  match c s.1 with
  | none => none
  | some (j,v) => if s.2 = j then some v else none

def agrees {m : ℕ} (c : Code m) (s : Slot m) (a : Option (V m)) : Prop :=
  match fixed c s with
  | none => True
  | some v => a = some v

instance {m : ℕ} (c : Code m) (s : Slot m) (a : Option (V m)) : Decidable (agrees c s a) := by
  unfold agrees
  split <;> infer_instance

noncomputable def cwt {m : ℕ} (u : V m) : Option (Fin K × V m) → ℝ
  | none => 1
  | some (_,v) => q u (some v)

lemma cwt_nonneg {m : ℕ} (u : V m) (a : Option (Fin K × V m)) : 0 ≤ cwt u a := by
  cases a with
  | none => exact zero_le_one
  | some z => rcases z with ⟨j,v⟩; exact q_nonneg u (some v)

lemma cwt_row {m : ℕ} (u : V m) : ∑ a, cwt u a ≤ 1 + K := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [cwt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : ∑ v, q u (some v) ≤ 1 := by
    have h := q_nonneg u none
    have h' := q_sum u
    rw [Fintype.sum_option] at h'
    linarith
  norm_num [K] at *
  linarith

lemma cwt_total (m : ℕ) :
    (∑ c : Code m, ∏ u, cwt u (c u)) ≤ Real.exp (11*(2:ℝ)^m) := by
  rw [← Fintype.prod_sum]
  calc
    _ ≤ ∏ _ : V m, (1+K:ℝ) :=
      prod_le_prod (fun u _ => sum_nonneg fun a _ => cwt_nonneg u a) (fun u _ => cwt_row u)
    _ ≤ _ := by
      simp only [prod_const, card_univ, Fintype.card_fin]
      have h : (1+K:ℝ) ≤ Real.exp 11 := by
        calc
          _ ≤ (2:ℝ)^11 := by norm_num [K]
          _ = Real.exp (11*Real.log 2) := by
            rw [show (11:ℝ) = ((11:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
          _ ≤ _ := Real.exp_le_exp.mpr (by linarith [logtwo_hi])
      rw [mul_comm, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num [K]) h _

lemma free_count {m : ℕ} (c : Code m) (u : V m) :
    (K:ℝ)-1 ≤ ∑ j : Fin K, if fixed c (u,j) = none then (1:ℝ) else 0 := by
  classical
  cases h : c u with
  | none => simp only [fixed,h,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]; linarith
  | some z =>
    rcases z with ⟨j,v⟩
    have he (i : Fin K) : (if fixed c (u,i) = none then (1:ℝ) else 0) = 1 - (if i = j then 1 else 0) := by
      by_cases hij : i = j <;> simp [fixed,h,hij]
    simp [he, sum_sub_distrib]

lemma bad_slot_mass {m k : ℕ} (c : Code m) (r : V m → Fin k) (hm : 0 < m) (hk : 128*k ≤ m) :
    (K-1) * (2:ℝ)^m /16 ≤ ∑ s : Slot m, if fixed c s = none then bprob r s.1 else 0 := by
  classical
  have he (u : V m) : (∑ j : Fin K, if fixed c (u,j) = none then bprob r u else 0) ≥ ((K:ℝ)-1) * bprob r u := by
    simpa only [sum_mul, ite_mul, one_mul, zero_mul] using mul_le_mul_of_nonneg_right (free_count c u) (bprob_nonneg r u)
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ((K:ℝ)-1) * ∑ u, bprob r u := by
      have h := mul_le_mul_of_nonneg_left (bprob_large r hm hk) (by norm_num [K] : 0 ≤ (K:ℝ)-1)
      norm_num [K] at h ⊢
      linarith
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun u _ => he u

lemma code_prod {m : ℕ} (c : Code m) :
    (∏ s : Slot m, match fixed c s with | none => (1:ℝ) | some v => q s.1 (some v)) = ∏ u, cwt u (c u) := by
  classical
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro u _
  cases h : c u with
  | none => simp [fixed,h,cwt]
  | some z =>
    rcases z with ⟨j,v⟩
    have he (i : Fin K) : (match fixed c (u,i) with | none => (1:ℝ) | some v => q u (some v)) =
        if i = j then q u (some v) else 1 := by
      by_cases hij : i = j <;> simp [fixed,h,hij]
    simp [he,cwt]

end DAG309293
open Finset
open scoped BigOperators
namespace DAG309293

noncomputable def codeEvent {m k : ℕ} (c : Code m) (x : Sample m) : Prop :=
  (∀ s, agrees c s (x s)) ∧ ∃ r : V m → Fin k, fits c r ∧ countBad r x ≤ 8*2^m

lemma code_tail {m k : ℕ} (c : Code m) (hm : 0 < m) (hk : 128*k ≤ m) :
    mass (@w m) (@codeEvent m k c) ≤ (∏ u, cwt u (c u)) * Real.exp (-(23:ℝ)*2^m) := by
  classical
  by_cases hr : ∃ r : V m → Fin k, fits c r
  · obtain ⟨r, hr⟩ := hr
    let Z : Slot m → Option (V m) → ℝ := fun s a => if fixed c s = none ∧ bad r s a then -Real.log 2 else 0
    let b : ℝ := -Real.log 2 * (8*(2:ℝ)^m)
    have ht (x : Sample m) (hx : codeEvent (k := k) c x) :
        (∀ s, agrees c s (x s)) ∧ b ≤ ∑ s, Z s (x s) := by
      refine ⟨hx.1, ?_⟩
      obtain ⟨t, ht, hn⟩ := hx.2
      obtain rfl := fits_unique c hr ht
      let T : Finset (Slot m) := univ.filter (fun s => fixed c s = none ∧ bad r s (x s))
      have hc : T.card ≤ countBad r x := by
        apply card_le_card
        intro s hs
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.2⟩
      have he : (∑ s, Z s (x s)) = -Real.log 2 * (T.card : ℝ) := by
        unfold Z T
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rw [he]
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast hc.trans hn) (by linarith [logtwo_lo])
    refine (mass_exp (@w m) (fun s a => q_nonneg s.1 a) (codeEvent c) (agrees c) Z b ht).trans ?_
    let A : Slot m → ℝ := fun s => match fixed c s with | none => 1 | some v => q s.1 (some v)
    let R : Slot m → ℝ := fun s => if fixed c s = none then bprob r s.1 else 0
    have hb (s : Slot m) : (∑ a, if agrees c s a then w s a * Real.exp (Z s a) else 0) ≤ A s * Real.exp (- R s/2) := by
      cases h : fixed c s with
      | none =>
        simp only [agrees, h, if_true, A, R, Z, true_and, one_mul]
        exact tilt_down _ (q_nonneg s.1) (q_sum s.1) (bad r s)
      | some v =>
        simp only [agrees, h, A, R, Z, reduceCtorEq, false_and, if_false, Real.exp_zero, mul_one, neg_zero, zero_div]
        simp [w]
    calc
      _ ≤ Real.exp (-b) * ∏ s : Slot m, A s * Real.exp (-R s/2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply prod_le_prod _ (fun s _ => hb s)
        intro s _
        exact sum_nonneg fun a _ => by split_ifs <;> first | exact mul_nonneg (q_nonneg s.1 a) (Real.exp_pos _).le | exact le_rfl
      _ = (∏ u, cwt u (c u)) * Real.exp (-b + ∑ s, -R s/2) := by
        rw [prod_mul_distrib, show (∏ s, A s) = ∏ u, cwt u (c u) from code_prod c, ← Real.exp_sum, mul_left_comm, ← Real.exp_add]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun u _ => cwt_nonneg u (c u))
        rw [Real.exp_le_exp]
        simp only [← sum_div, ← sum_neg_distrib]
        have hR : (K-1)*(2:ℝ)^m/16 ≤ ∑ s, R s := bad_slot_mass c r hm hk
        have hl := mul_le_mul_of_nonneg_right logtwo_hi (show 0 ≤ (8:ℝ)*2^m by positivity)
        unfold b
        norm_num [K] at hR ⊢
        nlinarith [show 0 ≤ (2:ℝ)^m by positivity]
  · unfold mass
    have he (x : Sample m) : ¬ codeEvent (k := k) c x := fun hx => hr ⟨hx.2.choose,hx.2.choose_spec.1⟩
    simp only [he, if_false, sum_const_zero]
    exact mul_nonneg (prod_nonneg fun u _ => cwt_nonneg u (c u)) (Real.exp_pos _).le

lemma code_union {m k : ℕ} (hm : 0 < m) (hk : 128*k ≤ m) :
    mass (@w m) (fun x => ∃ c : Code m, codeEvent (k := k) c x) ≤ Real.exp (-(12:ℝ)*2^m) := by
  classical
  refine (mass_exists_le (@w m) (fun s a => q_nonneg s.1 a) _).trans ?_
  calc
    _ ≤ ∑ c : Code m, (∏ u, cwt u (c u)) * Real.exp (-(23:ℝ)*2^m) := sum_le_sum fun c _ => code_tail c hm hk
    _ ≤ _ := by
      rw [← sum_mul, ← show (11:ℝ)*2^m + -23*2^m = -12*2^m by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (cwt_total m) (Real.exp_pos _).le

lemma good_sample {m k : ℕ} (hm : 0 < m) (hk : 128*k ≤ m) :
    ∃ x : Sample m, (∀ (s : Slot m) (v : V m), x s = some v → s.1 < v) ∧
      (∀ S : Finset (V m), 2048*K*(S.card:ℝ) ≤ (2:ℝ)^m → countInc S x < 8*2^m) ∧
      (∀ c : Code m, ¬ codeEvent (k := k) c x) := by
  classical
  let P (x : Sample m) := ∃ S : Finset (V m), 2048*K*(S.card:ℝ) ≤ (2:ℝ)^m ∧ 8*2^m ≤ countInc S x
  let Q (x : Sample m) := ∃ c : Code m, codeEvent (k := k) c x
  have hw (s : Slot m) (a : Option (V m)) : 0 ≤ w s a := q_nonneg s.1 a
  have hinc : mass (@w m) P ≤ Real.exp (-(2:ℝ)*2^m) := incident_union m
  have hcode : mass (@w m) Q ≤ Real.exp (-(12:ℝ)*2^m) := code_union hm hk
  have hsmall : mass (@w m) P + mass (@w m) Q < 1 := by
    have hN : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    have he : Real.exp (-(2:ℝ)) < 1/2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<2)]
      linarith [Real.add_one_le_exp (2:ℝ)]
    have h₁ := Real.exp_le_exp.mpr (show -(2:ℝ)*2^m ≤ -2 by linarith)
    have h₂ := Real.exp_le_exp.mpr (show -(12:ℝ)*2^m ≤ -2 by linarith)
    linarith
  obtain ⟨x,hz,hp,hq⟩ := positive_outside (@w m) hw (fun s => q_sum s.1) P Q hsmall
  refine ⟨x, ?_, ?_, ?_⟩
  · intro s v hx
    apply wt_forward _ _ _
    intro he
    apply hz
    have he' : w s (x s) = 0 := by rw [hx,w,q,he,zero_div]
    exact prod_eq_zero (mem_univ s) he'
  · intro S hS
    exact lt_of_not_ge (fun hh => hp ⟨S,hS,hh⟩)
  · intro c hc
    exact hq ⟨c,hc⟩

end DAG309293
open Finset
namespace DAG309293
open OMA.S_mo_309293

section Rank
variable {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n))

def next (u : Fin n) : Finset (Fin n) :=
  univ.filter (fun v => u < v ∧ (u,v) ∈ E ∧ u ∉ S ∧ v ∉ S)

def rank (u : Fin n) : ℕ := (next E S u).attach.sup (fun v => rank v + 1)
termination_by n - u.val
decreasing_by
  have h := (mem_filter.mp v.property).2.1
  have hv := v.val.isLt
  change u.val < v.val.val at h
  omega

lemma rank_eq (u : Fin n) : rank E S u = (next E S u).attach.sup (fun v => rank E S v + 1) := by
  rw [rank]

lemma rank_gt {u v : Fin n} (h : v ∈ next E S u) : rank E S v < rank E S u := by
  rw [rank_eq E S u]
  exact Nat.lt_of_succ_le (le_sup (f := fun z : {z // z ∈ next E S u} => rank E S z.val + 1) (mem_attach (next E S u) ⟨v,h⟩))

lemma rank_witness {u : Fin n} (h : 0 < rank E S u) : ∃ v ∈ next E S u, rank E S u = rank E S v + 1 := by
  have hne : (next E S u).attach.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    rw [rank_eq E S u, he, sup_empty] at h
    exact (lt_irrefl _ h)
  obtain ⟨v, _, hv⟩ := (show ∃ v ∈ _, _ from sup_mem_of_nonempty (f := fun v : {v // v ∈ next E S u} => rank E S v.val + 1) hne)
  exact ⟨v,v.property,(rank_eq E S u).trans hv.symm⟩

lemma rank_path (u : Fin n) (hu : u ∉ S) :
    ∃ t : List (Fin n), IsPath E S (u :: t) ∧ (∀ v ∈ t, u < v) ∧ (u :: t).length = rank E S u + 1 := by
  induction u using (measure (fun u : Fin n => n-u.val)).wf.induction with
  | h u ih =>
    by_cases hz : 0 < rank E S u
    · obtain ⟨v,hv,he⟩ := rank_witness E S hz
      obtain ⟨hlt,hedge,_,hvS⟩ := (mem_filter.mp hv).2
      have hm : (measure (fun u : Fin n => n-u.val)).rel v u := by
        change n-v.val < n-u.val
        change u.val < v.val at hlt
        have hvlt := v.isLt
        omega
      obtain ⟨t, hpath, ht, hlen⟩ := ih v hm hvS
      have hlarge (z : Fin n) (hz : z ∈ v :: t) : u < z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hlt
        · exact hlt.trans (ht z hz)
      refine ⟨v :: t, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨fun h => (hlarge u h).false,hpath.2.1⟩, ?_, ?_⟩,hlarge,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hu
        · exact hpath.2.2.1 w hw
      · intro a b hab
        change (a,b) ∈ (u,v) :: ((v :: t).zip t) at hab
        rcases List.mem_cons.mp hab with h | h
        · rw [h]
          exact hedge
        · exact hpath.2.2.2 a b h
      · simp only [List.length_cons] at hlen ⊢
        omega
    · refine ⟨[], ⟨by simp, by simp, ?_, by simp⟩, by simp, by simpa using Nat.eq_zero_of_not_pos hz⟩
      intro v hv
      have he : v = u := by simpa using hv
      rwa [he]

end Rank
end DAG309293
open Finset
open scoped BigOperators
namespace DAG309293
open OMA.S_mo_309293

noncomputable def incoming {m : ℕ} (x : Sample m) (v : V m) : Finset (Slot m) :=
  univ.filter (fun s => x s = some v)

noncomputable def heavy {m : ℕ} (x : Sample m) : Finset (V m) :=
  univ.filter (fun v => D < (incoming x v).card)

lemma heavy_bound {m : ℕ} (x : Sample m) : 4096*K*(heavy x).card ≤ 2^m := by
  classical
  have h₁ : D*(heavy x).card ≤ ∑ v ∈ heavy x, (incoming x v).card := by
    rw [mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => (mem_filter.mp hv).2.le
  have h₂ : (∑ v ∈ heavy x, (incoming x v).card) ≤ ∑ v : V m, (incoming x v).card :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have h₃ : (∑ v : V m, (incoming x v).card) ≤ 2^m*K := by
    simp only [incoming, card_filter]
    rw [sum_comm]
    have he (s : Slot m) : (∑ v : V m, if x s = some v then 1 else 0) ≤ 1 := by
      cases h : x s with
      | none => simp [h]
      | some v => simp [h]
    calc
      _ ≤ ∑ _s : Slot m, (1:ℕ) := sum_le_sum fun s _ => he s
      _ = _ := by simp
  have h := h₁.trans (h₂.trans h₃)
  change 4096*K*K*(heavy x).card ≤ 2^m*K at h
  apply Nat.le_of_mul_le_mul_right _ (show 0<K by decide)
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

noncomputable def edges {m : ℕ} (x : Sample m) : Finset (V m × V m) :=
  univ.filter fun e => e.1 ∉ heavy x ∧ e.2 ∉ heavy x ∧ ∃ j : Fin K, x (e.1,j) = some e.2

lemma edges_forward {m : ℕ} (x : Sample m) (hx : ∀ (s : Slot m) (v : V m), x s = some v → s.1 < v) : Forward (edges x) := by
  intro u v h
  obtain ⟨j,hj⟩ := (mem_filter.mp h).2.2.2
  exact hx (u,j) v hj

lemma edges_degree {m : ℕ} (x : Sample m) : DegreeBound (edges x) D := by
  classical
  intro v
  constructor
  · let es := (edges x).filter (fun e => e.1 = v)
    have he (e : es) : ∃ j : Fin K, x (v,j) = some e.val.2 := by
      obtain ⟨h,hev⟩ := mem_filter.mp e.property
      simpa only [hev] using (mem_filter.mp h).2.2.2
    have hi : Function.Injective (fun e : es => (he e).choose) := by
      intro a b hab
      apply Subtype.ext
      have ha := (he a).choose_spec
      have hb := (he b).choose_spec
      change (he a).choose = (he b).choose at hab
      rw [hab] at ha
      exact Prod.ext ((mem_filter.mp a.property).2.trans (mem_filter.mp b.property).2.symm)
        (Option.some.inj (ha.symm.trans hb))
    have h := Fintype.card_le_of_injective _ hi
    have hKD : Fintype.card (Fin K) ≤ D := by rw [Fintype.card_fin]; norm_num [D,K]
    simpa only [Fintype.card_coe, es] using h.trans hKD
  · let es := (edges x).filter (fun e => e.2 = v)
    by_cases hv : v ∈ heavy x
    · have h : es = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        have ⟨h,heq⟩ := mem_filter.mp he
        exact (mem_filter.mp h).2.2.1 (heq ▸ hv)
      change es.card ≤ D
      simp [h]
    · have he (e : es) : ∃ j : Fin K, x (e.val.1,j) = some v := by
        obtain ⟨h,hev⟩ := mem_filter.mp e.property
        simpa only [hev] using (mem_filter.mp h).2.2.2
      let f (e : es) : incoming x v := ⟨(e.val.1,(he e).choose),mem_filter.mpr ⟨mem_univ _,(he e).choose_spec⟩⟩
      have hi : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        exact Prod.ext (congrArg (fun z : incoming x v => z.val.1) hab)
          ((mem_filter.mp a.property).2.trans (mem_filter.mp b.property).2.symm)
      have hh : (incoming x v).card ≤ D := by
        apply le_of_not_gt
        exact fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi : es.card ≤ (incoming x v).card).trans hh

end DAG309293
open Finset
open scoped BigOperators
namespace DAG309293
open OMA.S_mo_309293

noncomputable def eps : ℝ := 1 / (4096*K)

lemma small_union {m : ℕ} (x : Sample m) (W : Finset (V m))
    (hW : (W.card:ℝ) / (↑(2^m : ℕ):ℝ) < eps) :
    2048*K*(((W ∪ heavy x).card:ℕ):ℝ) ≤ (2:ℝ)^m := by
  have hK : 0 < (K:ℝ) := by norm_num [K]
  have hN : 0 < (↑(2^m : ℕ):ℝ) := by positivity
  have hh : (4096:ℝ)*K*((heavy x).card:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast heavy_bound x
  have hw := (div_lt_iff₀ hN).mp hW
  have hwp := mul_lt_mul_of_pos_left hw (show 0 < (4096:ℝ)*K by positivity)
  unfold eps at hwp
  have he : (4096:ℝ) * K * (1 / (4096 * K) * (↑(2^m : ℕ):ℝ)) = (2:ℝ)^m := by
    push_cast
    field_simp [hK.ne']
  rw [he] at hwp
  have hu : (((W ∪ heavy x).card:ℕ):ℝ) ≤ (W.card:ℝ) + ((heavy x).card:ℝ) := by
    exact_mod_cast card_union_le W (heavy x)
  have hut := mul_le_mul_of_nonneg_left hu (show 0 ≤ (2048:ℝ)*K by positivity)
  linarith

lemma rank_zero_mem {n : ℕ} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) (u : Fin n) (hu : u ∈ S) : rank E S u = 0 := by
  have he : next E S u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (mem_filter.mp hv).2.2.2.1 hu
  rw [rank_eq E S u, he]
  simp

lemma deletion_impossible {m L : ℕ} (x : Sample m)
    (hx : ∀ (s : Slot m) (v : V m), x s = some v → s.1 < v)
    (hi : ∀ S : Finset (V m), 2048*K*(S.card:ℝ) ≤ (2:ℝ)^m → countInc S x < 8*2^m)
    (hc : ∀ c : Code m, ¬ codeEvent (k := L+1) c x)
    (W : Finset (V m)) (hW : (W.card:ℝ) / (↑(2^m : ℕ):ℝ) < eps)
    (hpaths : ∀ p : List (V m), IsPath (edges x) W p → p.length < L) : False := by
  classical
  let S := W ∪ heavy x
  let E := edges x
  have hinc := hi S (small_union x W hW)
  have hr (u : V m) : rank E S u < L+1 := by
    by_cases hu : u ∈ S
    · rw [rank_zero_mem E S u hu]; omega
    · obtain ⟨p,hp,_,hlen⟩ := rank_path E S u hu
      have hpW : IsPath E W (u :: p) := ⟨hp.1, hp.2.1, fun v hv hvW => hp.2.2.1 v hv (mem_union_left _ hvW), hp.2.2.2⟩
      have hh := hpaths _ hpW
      omega
  let r (u : V m) : Fin (L+1) := ⟨rank E S u,hr u⟩
  have hcnt : countBad r x ≤ countInc S x := by
    apply card_le_card
    intro s hs
    have hb := (mem_filter.mp hs).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    cases h : x s with
    | none => exact (show False by simpa [bad,h] using hb).elim
    | some v =>
      simp only [bad,h] at hb
      simp only [incidence,h]
      by_contra! hh
      have hhs : s.1 ∉ heavy x := fun hm => hh.1 (mem_union_right _ hm)
      have hhv : v ∉ heavy x := fun hm => hh.2 (mem_union_right _ hm)
      have he : (s.1,v) ∈ E := mem_filter.mpr ⟨mem_univ _,hhs,hhv,s.2,h⟩
      have hn : v ∈ next E S s.1 := mem_filter.mpr ⟨mem_univ _,hx s v h,he,hh.1,hh.2⟩
      have hlt : r v < r s.1 := rank_gt E S hn
      exact (not_le_of_gt hlt) hb
  have choose_parent (u : V m) (hz : 0 < rank E S u) :
      ∃ (j : Fin K) (v : V m), x (u,j) = some v ∧ u < v ∧ rank E S u = rank E S v + 1 := by
    obtain ⟨v,hv,he⟩ := rank_witness E S hz
    have h := (mem_filter.mp hv).2
    obtain ⟨j,hj⟩ := (mem_filter.mp h.2.1).2.2.2
    exact ⟨j,v,hj,h.1,he⟩
  let c (u : V m) : Option (Fin K × V m) :=
    if hz : 0 < rank E S u then some ((choose_parent u hz).choose,(choose_parent u hz).choose_spec.choose) else none
  apply hc c
  refine ⟨?_,r,?_,hcnt.trans hinc.le⟩
  · intro s
    obtain ⟨u,i⟩ := s
    by_cases hz : 0 < rank E S u
    · by_cases hi : i = (choose_parent u hz).choose
      · simpa only [agrees, fixed, c, dif_pos hz, hi, if_pos, Prod.fst, Prod.snd] using (choose_parent u hz).choose_spec.choose_spec.1
      · simp [agrees,fixed,c,hz,hi]
    · simp [agrees,fixed,c,hz]
  · intro u
    by_cases hz : 0 < rank E S u
    · simpa only [c, dif_pos hz, r] using (choose_parent u hz).choose_spec.choose_spec.2
    · simpa only [c, dif_neg hz, r] using Nat.eq_zero_of_not_pos hz

end DAG309293

open DAG309293 in
/-- A finite independent-slot version of Fedja's counterexample to the question. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309293.main) := by
  intro h
  have he : 0 < eps := by norm_num [eps,K]
  obtain ⟨L,hL⟩ := h eps he D (by norm_num [D,K])
  let m := 128*(L+1)
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨x,hx,hi,hc⟩ := good_sample (k := L+1) hm (le_rfl : 128*(L+1) ≤ m)
  obtain ⟨W,hW,hpaths⟩ := hL (2^m) (by positivity) (edges x) (edges_forward x hx) (edges_degree x)
  exact deletion_impossible x hx hi hc W hW hpaths
