import OMAStatements.S_oeis_a087726
import Mathlib

namespace OMA.P087726

open Finset

variable {p K : ℕ} [hp : Fact p.Prime]

instance neZeroPow : NeZero (p ^ K) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

lemma dvd_natCast_iff {e : ℕ} (he : e ≤ K) (m : ℕ) :
    (p : ZMod (p ^ K)) ^ e ∣ (m : ZMod (p ^ K)) ↔ p ^ e ∣ m := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 : ((m : ℕ) : ZMod (p ^ K)) = ((p ^ e * c.val : ℕ) : ZMod (p ^ K)) := by
      rw [hc]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [ZMod.natCast_eq_natCast_iff] at h1
    exact (h1.dvd_iff (pow_dvd_pow p he)).mpr (dvd_mul_right _ _)
  · rintro ⟨c, rfl⟩
    exact ⟨(c : ZMod (p ^ K)), by push_cast; ring⟩

lemma dvd_iff_val {e : ℕ} (he : e ≤ K) (x : ZMod (p ^ K)) :
    (p : ZMod (p ^ K)) ^ e ∣ x ↔ p ^ e ∣ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact dvd_natCast_iff he _

lemma card_range_dvd {d N : ℕ} (hd : 0 < d) (hdN : d ∣ N) :
    ((range N).filter (fun n => d ∣ n)).card = N / d := by
  obtain ⟨q, rfl⟩ := hdN
  rw [Nat.mul_div_cancel_left _ hd]
  have : (range (d * q)).filter (fun n => d ∣ n) = (range q).image (fun i => d * i) := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hn, ⟨i, rfl⟩⟩
      exact ⟨i, by nlinarith, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by nlinarith, dvd_mul_right _ _⟩
  rw [this, card_image_of_injective _ (fun i j h => by simpa [hd.ne'] using h), card_range]

lemma card_filter_val (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter (fun x : ZMod (p ^ K) => P x.val)).card = ((range (p ^ K)).filter P).card := by
  apply card_bij (fun x _ => x.val)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_filter, mem_range]
    exact ⟨ZMod.val_lt x, hx⟩
  · intro x _ y _ h
    exact ZMod.val_injective _ h
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    refine ⟨(n : ZMod (p ^ K)), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1]; exact hn.2
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn.1]

lemma card_dvd {e : ℕ} (he : e ≤ K) :
    (univ.filter (fun x : ZMod (p ^ K) => (p : ZMod (p ^ K)) ^ e ∣ x)).card = p ^ (K - e) := by
  have hpos : 0 < p ^ e := pow_pos hp.out.pos _
  simp_rw [dvd_iff_val he]
  rw [card_filter_val (fun n => p ^ e ∣ n), card_range_dvd hpos (pow_dvd_pow p he),
    Nat.pow_div he hp.out.pos]

lemma isUnit_iff (hK : 1 ≤ K) (x : ZMod (p ^ K)) : IsUnit x ↔ ¬ (p : ZMod (p ^ K)) ∣ x := by
  have h1 : (p : ZMod (p ^ K)) ∣ x ↔ p ∣ x.val := by
    simpa using dvd_iff_val (e := 1) (by omega) x
  rw [h1, ← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val,
    Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.out.coprime_iff_not_dvd]

lemma card_units (hK : 1 ≤ K) :
    (univ.filter (fun x : ZMod (p ^ K) => IsUnit x)).card = p ^ K - p ^ (K - 1) := by
  have h := card_dvd (p := p) (K := K) (e := 1) hK
  simp only [pow_one] at h
  have hc : (univ.filter (fun x : ZMod (p ^ K) => IsUnit x)) =
      univ \ (univ.filter (fun x : ZMod (p ^ K) => (p : ZMod (p ^ K)) ∣ x)) := by
    ext x; simp [isUnit_iff hK x]
  rw [hc, card_univ_sdiff, h, ZMod.card]

lemma card_affine {e : ℕ} (he : e ≤ K) (c u : ZMod (p ^ K)) (hu : IsUnit u) :
    (univ.filter (fun z : ZMod (p ^ K) => (p : ZMod (p ^ K)) ^ e ∣ c + u * z)).card =
      p ^ (K - e) := by
  rw [← card_dvd he]
  apply card_bij (fun z _ => c + u * z)
  · intro z hz; simpa using hz
  · intro z₁ _ z₂ _ h
    have : u * z₁ = u * z₂ := add_left_cancel h
    exact hu.mul_left_cancel this
  · intro v hv
    refine ⟨hu.unit⁻¹ * (v - c), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢
      have : c + u * (hu.unit⁻¹ * (v - c)) = v := by
        rw [← mul_assoc]; simp
      rwa [this]
    · rw [← mul_assoc]; simp

lemma card_trans {e : ℕ} (he : e ≤ K) (c : ZMod (p ^ K)) :
    (univ.filter (fun w : ZMod (p ^ K) => (p : ZMod (p ^ K)) ^ e ∣ c + w)).card = p ^ (K - e) := by
  simpa using card_affine he c 1 isUnit_one

lemma dvd_of_dvd_mul_self (hK : 1 ≤ K) (x : ZMod (p ^ K)) :
    (p : ZMod (p ^ K)) ∣ x * x → (p : ZMod (p ^ K)) ∣ x := by
  intro h
  by_contra hx
  rw [← isUnit_iff hK] at hx
  exact (isUnit_iff hK _).mp (hx.mul hx) h

lemma dvd_p2_iff {e : ℕ} (he2 : 2 ≤ e) (he : e ≤ K) (x : ZMod (p ^ K)) :
    (p : ZMod (p ^ K)) ^ e ∣ (p : ZMod (p ^ K)) ^ 2 * x ↔ (p : ZMod (p ^ K)) ^ (e - 2) ∣ x := by
  have hx : (p : ZMod (p ^ K)) ^ 2 * x = ((p ^ 2 * x.val : ℕ) : ZMod (p ^ K)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hx, dvd_natCast_iff he, dvd_iff_val (by omega)]
  have : p ^ e = p ^ 2 * p ^ (e - 2) := by rw [← pow_add]; congr 1; omega
  rw [this, Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)]

lemma mul_p_eq_zero_iff (hK : 1 ≤ K) (t : ZMod (p ^ K)) :
    (p : ZMod (p ^ K)) * t = 0 ↔ (p : ZMod (p ^ K)) ^ (K - 1) ∣ t := by
  have h0 : (p : ZMod (p ^ K)) * t = ((p * t.val : ℕ) : ZMod (p ^ K)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h0, ZMod.natCast_eq_zero_iff, dvd_iff_val (by omega)]
  have key : ∀ m : ℕ, p ^ K ∣ p * m ↔ p ^ (K - 1) ∣ m := by
    intro m
    have : p ^ K = p * p ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, Nat.mul_dvd_mul_iff_left hp.out.pos]
  exact key _


/-! ## Counting matrices `[[x, y], [z, w]]` whose square vanishes modulo `p ^ e` -/

abbrev V (p K : ℕ) := ZMod (p ^ K) × ZMod (p ^ K) × ZMod (p ^ K) × ZMod (p ^ K)

/-- `p ^ e` divides every entry of `[[x, y], [z, w]] ^ 2`. -/
def Q (e : ℕ) (v : V p K) : Prop :=
  (p : ZMod (p ^ K)) ^ e ∣ v.1 * v.1 + v.2.1 * v.2.2.1 ∧
  (p : ZMod (p ^ K)) ^ e ∣ v.1 * v.2.1 + v.2.1 * v.2.2.2 ∧
  (p : ZMod (p ^ K)) ^ e ∣ v.2.2.1 * v.1 + v.2.2.2 * v.2.2.1 ∧
  (p : ZMod (p ^ K)) ^ e ∣ v.2.2.1 * v.2.1 + v.2.2.2 * v.2.2.2

instance (e : ℕ) : DecidablePred (Q (p := p) (K := K) e) := fun v => by
  unfold Q; infer_instance

lemma Q_iff_of_unit_y {e : ℕ} (v : V p K) (hy : IsUnit v.2.1) :
    Q e v ↔ ((p : ZMod (p ^ K)) ^ e ∣ v.1 + v.2.2.2 ∧
      (p : ZMod (p ^ K)) ^ e ∣ v.1 * v.1 + v.2.1 * v.2.2.1) := by
  have h2 : v.1 * v.2.1 + v.2.1 * v.2.2.2 = v.2.1 * (v.1 + v.2.2.2) := by ring
  have h3 : v.2.2.1 * v.1 + v.2.2.2 * v.2.2.1 = v.2.2.1 * (v.1 + v.2.2.2) := by ring
  have h4 : v.2.2.1 * v.2.1 + v.2.2.2 * v.2.2.2 =
      (v.1 * v.1 + v.2.1 * v.2.2.1) + (v.2.2.2 - v.1) * (v.1 + v.2.2.2) := by ring
  unfold Q
  rw [h2, h3, h4, hy.dvd_mul_left]
  constructor
  · rintro ⟨h1, h2, -, -⟩; exact ⟨h2, h1⟩
  · rintro ⟨hs, h1⟩
    exact ⟨h1, hs, dvd_mul_of_dvd_right hs _, dvd_add h1 (dvd_mul_of_dvd_right hs _)⟩

lemma Q_iff_of_unit_z {e : ℕ} (v : V p K) (hz : IsUnit v.2.2.1) :
    Q e v ↔ ((p : ZMod (p ^ K)) ^ e ∣ v.1 + v.2.2.2 ∧
      (p : ZMod (p ^ K)) ^ e ∣ v.1 * v.1 + v.2.1 * v.2.2.1) := by
  have h2 : v.1 * v.2.1 + v.2.1 * v.2.2.2 = v.2.1 * (v.1 + v.2.2.2) := by ring
  have h3 : v.2.2.1 * v.1 + v.2.2.2 * v.2.2.1 = v.2.2.1 * (v.1 + v.2.2.2) := by ring
  have h4 : v.2.2.1 * v.2.1 + v.2.2.2 * v.2.2.2 =
      (v.1 * v.1 + v.2.1 * v.2.2.1) + (v.2.2.2 - v.1) * (v.1 + v.2.2.2) := by ring
  unfold Q
  rw [h2, h3, h4, hz.dvd_mul_left]
  constructor
  · rintro ⟨h1, -, h3, -⟩; exact ⟨h3, h1⟩
  · rintro ⟨hs, h1⟩
    exact ⟨h1, dvd_mul_of_dvd_right hs _, hs, dvd_add h1 (dvd_mul_of_dvd_right hs _)⟩

/-- `∑ a, ∑ b, [P a ∧ R b] = #P * #R`. -/
lemma sum_sum_ite_and {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop) (R : β → Prop)
    [DecidablePred P] [DecidablePred R] :
    (∑ a, ∑ b, if P a ∧ R b then (1 : ℕ) else 0) =
      (univ.filter P).card * (univ.filter R).card := by
  rw [card_filter, card_filter, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : P a <;> by_cases hb : R b <;> simp [ha, hb]

lemma card_filter_V (P : V p K → Prop) [DecidablePred P] :
    (univ.filter P).card =
      ∑ x, ∑ y, ∑ z, ∑ w, if P (x, y, z, w) then (1 : ℕ) else 0 := by
  rw [card_filter]
  simp only [Fintype.sum_prod_type]

/-- Square-zero matrices modulo `p ^ e` with `y` a unit. -/
lemma card_A {e : ℕ} (he : e ≤ K) (hK : 1 ≤ K) :
    (univ.filter (fun v : V p K => Q e v ∧ IsUnit v.2.1)).card =
      p ^ K * (p ^ K - p ^ (K - 1)) * (p ^ (K - e) * p ^ (K - e)) := by
  rw [card_filter_V]
  have : ∀ x y : ZMod (p ^ K), (∑ z, ∑ w, if Q e (x, y, z, w) ∧ IsUnit y then (1 : ℕ) else 0) =
      if IsUnit y then p ^ (K - e) * p ^ (K - e) else 0 := by
    intro x y
    by_cases hy : IsUnit y
    · rw [if_pos hy]
      have h := sum_sum_ite_and
        (fun z : ZMod (p ^ K) => (p : ZMod (p ^ K)) ^ e ∣ x * x + y * z)
        (fun w : ZMod (p ^ K) => (p : ZMod (p ^ K)) ^ e ∣ x + w)
      rw [card_affine he _ _ hy, card_trans he] at h
      rw [← h]
      refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
      have := Q_iff_of_unit_y (e := e) (x, y, z, w) hy
      simp only at this
      by_cases h1 : (p : ZMod (p ^ K)) ^ e ∣ x + w <;>
        by_cases h2 : (p : ZMod (p ^ K)) ^ e ∣ x * x + y * z <;> simp_all
    · rw [if_neg hy]; simp [hy]
  simp_rw [this]
  rw [sum_const, card_univ, ZMod.card, smul_eq_mul, ← sum_filter, sum_const, card_units hK,
    smul_eq_mul]
  ring

/-- Square-zero matrices modulo `p ^ e` with `y` a non-unit and `z` a unit. -/
lemma card_B {e : ℕ} (he1 : 1 ≤ e) (he : e ≤ K) :
    (univ.filter (fun v : V p K => Q e v ∧ ¬ IsUnit v.2.1 ∧ IsUnit v.2.2.1)).card =
      p ^ (K - 1) * (p ^ K - p ^ (K - 1)) * (p ^ (K - e) * p ^ (K - e)) := by
  have hK : 1 ≤ K := by omega
  rw [card_filter_V]
  simp_rw [sum_comm (γ := ZMod (p ^ K)) (s := univ) (t := univ)
    (f := fun y z => ∑ w, if Q e (_, y, z, w) ∧ ¬ IsUnit y ∧ IsUnit z then (1 : ℕ) else 0)]
  have hY : ∀ x z : ZMod (p ^ K), IsUnit z →
      (univ.filter (fun y : ZMod (p ^ K) =>
        ¬ IsUnit y ∧ (p : ZMod (p ^ K)) ^ e ∣ x * x + y * z)).card =
        if (p : ZMod (p ^ K)) ∣ x then p ^ (K - e) else 0 := by
    intro x z hz
    have hpe : ∀ t : ZMod (p ^ K), (p : ZMod (p ^ K)) ^ e ∣ t → (p : ZMod (p ^ K)) ∣ t :=
      fun t ht => (dvd_pow_self _ (by omega)).trans ht
    by_cases hx : (p : ZMod (p ^ K)) ∣ x
    · rw [if_pos hx, ← card_affine he (x * x) z hz]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, mul_comm z y]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [isUnit_iff hK, not_not]
        have h1 : (p : ZMod (p ^ K)) ∣ y * z :=
          (dvd_add_right (dvd_mul_of_dvd_left hx x)).mp (hpe _ h)
        exact (hz.dvd_mul_right).mp h1
    · rw [if_neg hx, card_eq_zero, filter_eq_empty_iff]
      intro y _ ⟨hy, h⟩
      apply hx
      rw [isUnit_iff hK, not_not] at hy
      have h1 : (p : ZMod (p ^ K)) ∣ x * x := by
        have := hpe _ h
        exact (dvd_add_left (dvd_mul_of_dvd_left hy z)).mp this
      exact dvd_of_dvd_mul_self hK x h1
  have : ∀ x z : ZMod (p ^ K),
      (∑ y, ∑ w, if Q e (x, y, z, w) ∧ ¬ IsUnit y ∧ IsUnit z then (1 : ℕ) else 0) =
      if IsUnit z then (if (p : ZMod (p ^ K)) ∣ x then p ^ (K - e) else 0) * p ^ (K - e)
      else 0 := by
    intro x z
    by_cases hz : IsUnit z
    · rw [if_pos hz]
      have h := sum_sum_ite_and
        (fun y : ZMod (p ^ K) => ¬ IsUnit y ∧ (p : ZMod (p ^ K)) ^ e ∣ x * x + y * z)
        (fun w : ZMod (p ^ K) => (p : ZMod (p ^ K)) ^ e ∣ x + w)
      rw [hY x z hz, card_trans he] at h
      rw [← h]
      refine sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
      have := Q_iff_of_unit_z (e := e) (x, y, z, w) hz
      simp only at this
      by_cases h0 : IsUnit y <;>
      by_cases h1 : (p : ZMod (p ^ K)) ^ e ∣ x + w <;>
        by_cases h2 : (p : ZMod (p ^ K)) ^ e ∣ x * x + y * z <;> simp_all
    · rw [if_neg hz]; simp [hz]
  simp_rw [this]
  have hsplit : ∀ x : ZMod (p ^ K), (∑ z : ZMod (p ^ K), if IsUnit z then
      (if (p : ZMod (p ^ K)) ∣ x then p ^ (K - e) else 0) * p ^ (K - e) else 0) =
      (p ^ K - p ^ (K - 1)) * ((if (p : ZMod (p ^ K)) ∣ x then p ^ (K - e) else 0) * p ^ (K - e)) := by
    intro x
    rw [← sum_filter, sum_const, card_units hK, smul_eq_mul]
  simp_rw [hsplit]
  rw [← mul_sum]
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter, sum_const, smul_eq_mul]
  have hc := card_dvd (p := p) (K := K) (e := 1) hK
  simp only [pow_one] at hc
  rw [hc]
  ring


/-- Divisibility of all four coordinates by `p`. -/
def P4 (v : V p K) : Prop :=
  (p : ZMod (p ^ K)) ∣ v.1 ∧ (p : ZMod (p ^ K)) ∣ v.2.1 ∧ (p : ZMod (p ^ K)) ∣ v.2.2.1 ∧
    (p : ZMod (p ^ K)) ∣ v.2.2.2

instance : DecidablePred (P4 (p := p) (K := K)) := fun v => by unfold P4; infer_instance

lemma D_iff {e : ℕ} (he1 : 1 ≤ e) (hK : 1 ≤ K) (v : V p K) :
    (Q e v ∧ ¬ IsUnit v.2.1 ∧ ¬ IsUnit v.2.2.1) ↔ (Q e v ∧ P4 v) := by
  have hpe : ∀ t : ZMod (p ^ K), (p : ZMod (p ^ K)) ^ e ∣ t → (p : ZMod (p ^ K)) ∣ t :=
    fun t ht => (dvd_pow_self _ (by omega)).trans ht
  rw [isUnit_iff hK, isUnit_iff hK, not_not, not_not]
  constructor
  · rintro ⟨hQ, hy, hz⟩
    refine ⟨hQ, ?_, hy, hz, ?_⟩
    · apply dvd_of_dvd_mul_self hK
      exact (dvd_add_left (dvd_mul_of_dvd_left hy _)).mp (hpe _ hQ.1)
    · apply dvd_of_dvd_mul_self hK
      exact (dvd_add_right (dvd_mul_of_dvd_left hz _)).mp (hpe _ hQ.2.2.2)
  · rintro ⟨hQ, -, hy, hz, -⟩
    exact ⟨hQ, hy, hz⟩

lemma card_prod4 (P R S T : ZMod (p ^ K) → Prop) [DecidablePred P] [DecidablePred R]
    [DecidablePred S] [DecidablePred T] :
    (univ.filter (fun v : V p K => P v.1 ∧ R v.2.1 ∧ S v.2.2.1 ∧ T v.2.2.2)).card =
      (univ.filter P).card * (univ.filter R).card * (univ.filter S).card *
        (univ.filter T).card := by
  rw [card_filter_V, card_filter, card_filter, card_filter, card_filter]
  have : ∀ x y z w : ZMod (p ^ K),
      (if P x ∧ R y ∧ S z ∧ T w then (1 : ℕ) else 0) =
        (if P x then 1 else 0) * ((if R y then 1 else 0) * ((if S z then 1 else 0) *
          (if T w then 1 else 0))) := by
    intro x y z w
    by_cases h1 : P x <;> by_cases h2 : R y <;> by_cases h3 : S z <;> by_cases h4 : T w <;>
      simp [h1, h2, h3, h4]
  simp_rw [this, ← mul_sum, ← sum_mul]
  ring

lemma card_P4 (hK : 1 ≤ K) : (univ.filter (fun v : V p K => P4 v)).card = (p ^ (K - 1)) ^ 4 := by
  have hc := card_dvd (p := p) (K := K) (e := 1) hK
  simp only [pow_one] at hc
  unfold P4
  rw [card_prod4, hc]
  ring

lemma card_D1 (hK : 1 ≤ K) :
    (univ.filter (fun v : V p K => Q 1 v ∧ ¬ IsUnit v.2.1 ∧ ¬ IsUnit v.2.2.1)).card =
      (p ^ (K - 1)) ^ 4 := by
  rw [← card_P4 hK]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  rw [D_iff le_rfl hK]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨hx, hy, hz, hw⟩ := h
    unfold Q
    simp only [pow_one]
    exact ⟨dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _),
      dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _),
      dvd_add (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_left hw _),
      dvd_add (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_left hw _)⟩

/-- Scaling by `p`. -/
def scale (v : V p K) : V p K :=
  ((p : ZMod (p ^ K)) * v.1, (p : ZMod (p ^ K)) * v.2.1, (p : ZMod (p ^ K)) * v.2.2.1,
    (p : ZMod (p ^ K)) * v.2.2.2)

lemma Q_scale {e : ℕ} (he2 : 2 ≤ e) (he : e ≤ K) (v : V p K) :
    Q e (scale v) ↔ Q (e - 2) v := by
  unfold Q scale
  simp only
  have r : ∀ a b c d : ZMod (p ^ K), (p : ZMod (p ^ K)) * a * ((p : ZMod (p ^ K)) * b) +
      (p : ZMod (p ^ K)) * c * ((p : ZMod (p ^ K)) * d) = (p : ZMod (p ^ K)) ^ 2 * (a * b + c * d) := by
    intro a b c d; ring
  rw [r, r, r, r, dvd_p2_iff he2 he, dvd_p2_iff he2 he, dvd_p2_iff he2 he, dvd_p2_iff he2 he]

lemma card_mul_p_eq (hK : 1 ≤ K) (c : ZMod (p ^ K)) :
    (univ.filter (fun x : ZMod (p ^ K) => (p : ZMod (p ^ K)) * x = (p : ZMod (p ^ K)) * c)).card
      = p := by
  have h := card_trans (p := p) (K := K) (e := K - 1) (by omega) (-c)
  rw [show K - (K - 1) = 1 by omega, pow_one] at h
  refine Eq.trans ?_ h
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  rw [← sub_eq_zero, ← mul_sub, mul_p_eq_zero_iff hK, sub_eq_neg_add]

lemma card_fiber (hK : 1 ≤ K) (u : V p K) :
    (univ.filter (fun v : V p K => scale v = scale u)).card = p ^ 4 := by
  have : (univ.filter (fun v : V p K => scale v = scale u)) =
      univ.filter (fun v : V p K => (p : ZMod (p ^ K)) * v.1 = (p : ZMod (p ^ K)) * u.1 ∧
        (p : ZMod (p ^ K)) * v.2.1 = (p : ZMod (p ^ K)) * u.2.1 ∧
        (p : ZMod (p ^ K)) * v.2.2.1 = (p : ZMod (p ^ K)) * u.2.2.1 ∧
        (p : ZMod (p ^ K)) * v.2.2.2 = (p : ZMod (p ^ K)) * u.2.2.2) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, scale, Prod.mk.injEq]
  rw [this, card_prod4 (fun x => (p : ZMod (p ^ K)) * x = (p : ZMod (p ^ K)) * u.1)
    (fun x => (p : ZMod (p ^ K)) * x = (p : ZMod (p ^ K)) * u.2.1)
    (fun x => (p : ZMod (p ^ K)) * x = (p : ZMod (p ^ K)) * u.2.2.1)
    (fun x => (p : ZMod (p ^ K)) * x = (p : ZMod (p ^ K)) * u.2.2.2),
    card_mul_p_eq hK, card_mul_p_eq hK, card_mul_p_eq hK, card_mul_p_eq hK]
  ring

lemma card_D_scale {e : ℕ} (he2 : 2 ≤ e) (he : e ≤ K) :
    p ^ 4 * (univ.filter (fun v : V p K => Q e v ∧ ¬ IsUnit v.2.1 ∧ ¬ IsUnit v.2.2.1)).card =
      (univ.filter (fun v : V p K => Q (e - 2) v)).card := by
  have hK : 1 ≤ K := by omega
  have hset : (univ.filter (fun v : V p K => Q e v ∧ ¬ IsUnit v.2.1 ∧ ¬ IsUnit v.2.2.1)) =
      univ.filter (fun v : V p K => Q e v ∧ P4 v) := by
    ext v; simp only [mem_filter, mem_univ, true_and]; exact D_iff (by omega) hK v
  rw [hset]
  have hmaps : ((univ.filter (fun v : V p K => Q (e - 2) v)) : Set (V p K)).MapsTo scale
      (univ.filter (fun v : V p K => Q e v ∧ P4 v)) := by
    intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    refine ⟨(Q_scale he2 he v).mpr hv, ?_⟩
    unfold P4 scale
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ u ∈ univ.filter (fun v : V p K => Q e v ∧ P4 v),
      ((univ.filter (fun v : V p K => Q (e - 2) v)).filter (fun a => scale a = u)).card = p ^ 4 := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨hQ, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hu
    have hu' : u = scale (a, b, c, d) := by
      unfold scale; simp only; rw [← ha, ← hb, ← hc, ← hd]
    rw [filter_filter, hu', ← card_fiber hK (a, b, c, d)]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [← Q_scale he2 he, h, ← hu']
      exact hQ
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

lemma card_split (e : ℕ) :
    (univ.filter (fun v : V p K => Q e v)).card =
      (univ.filter (fun v : V p K => Q e v ∧ IsUnit v.2.1)).card +
      (univ.filter (fun v : V p K => Q e v ∧ ¬ IsUnit v.2.1 ∧ IsUnit v.2.2.1)).card +
      (univ.filter (fun v : V p K => Q e v ∧ ¬ IsUnit v.2.1 ∧ ¬ IsUnit v.2.2.1)).card := by
  have h1 := card_filter_add_card_filter_not (s := univ.filter (fun v : V p K => Q e v))
    (fun v => IsUnit v.2.1)
  have h2 := card_filter_add_card_filter_not
    (s := (univ.filter (fun v : V p K => Q e v)).filter (fun v => ¬ IsUnit v.2.1))
    (fun v => IsUnit v.2.2.1)
  simp only [filter_filter, and_assoc] at h1 h2
  omega

lemma card_Q0 : (univ.filter (fun v : V p K => Q 0 v)).card = p ^ (4 * K) := by
  have : univ.filter (fun v : V p K => Q 0 v) = univ := by
    ext v; simp [Q]
  rw [this, card_univ]
  simp only [Fintype.card_prod, ZMod.card]
  ring


/-- The closed form `N(e) = ⌈e/2⌉ (p² - 1) p^(2e-2) + p^(4⌊e/2⌋)` (and `N(0) = 1`). -/
def Nf (p e : ℕ) : ℕ :=
  if e = 0 then 1 else ((e + 1) / 2) * (p ^ 2 - 1) * p ^ (2 * e - 2) + p ^ (4 * (e / 2))

lemma Nf_rec (p e : ℕ) (he : 2 ≤ e) :
    Nf p e = (p ^ 2 - 1) * p ^ (2 * e - 2) + p ^ 4 * Nf p (e - 2) := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
  rcases f with _ | f
  · simp [Nf]
  · simp only [Nf, show f + 1 + 2 ≠ 0 by omega, show f + 1 + 2 - 2 = f + 1 by omega,
      show f + 1 ≠ 0 by omega, if_false]
    rw [show (f + 1 + 2 + 1) / 2 = (f + 1 + 1) / 2 + 1 by omega,
      show (f + 1 + 2) / 2 = (f + 1) / 2 + 1 by omega,
      show 2 * (f + 1 + 2) - 2 = (2 * (f + 1) - 2) + 4 by omega]
    ring

/-- `G e = #{v | p^e divides every entry of v^2}`. -/
abbrev G (p K e : ℕ) [Fact p.Prime] : ℕ := (univ.filter (fun v : V p K => Q e v)).card

lemma G_formula (hK : 1 ≤ K) : ∀ e, e ≤ K → G p K e * p ^ (4 * e) = p ^ (4 * K) * Nf p e := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hpK : p ^ K = p * p ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
  have hle : p ^ (K - 1) ≤ p ^ K := Nat.pow_le_pow_right hp1 (by omega)
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  -- A e + B e
  have hAB : ∀ e, 1 ≤ e → e ≤ K →
      (univ.filter (fun v : V p K => Q e v ∧ IsUnit v.2.1)).card +
        (univ.filter (fun v : V p K => Q e v ∧ ¬ IsUnit v.2.1 ∧ IsUnit v.2.2.1)).card =
        (p ^ 2 - 1) * (p ^ (K - 1) * p ^ (K - 1)) * (p ^ (K - e) * p ^ (K - e)) := by
    intro e he1 he
    rw [card_A he hK, card_B he1 he]
    have hpKz : (p : ℤ) ^ K = p * (p : ℤ) ^ (K - 1) := by exact_mod_cast hpK
    zify [hle, hp2]
    rw [hpKz]
    ring
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro he
    rcases Nat.lt_or_ge e 2 with h2 | h2
    · interval_cases e
      · simp [G, card_Q0, Nf]
      · simp only [G]
        rw [card_split, hAB 1 le_rfl he, card_D1 hK]
        have hNf1 : Nf p 1 = p ^ 2 := by simp [Nf]; omega
        have h4K : p ^ (4 * K) = (p ^ (K - 1)) ^ 4 * p ^ 4 := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hNf1, h4K]
        zify [hp2]
        ring
    · have ihe := ih (e - 2) (by omega) (by omega)
      have hD := card_D_scale (p := p) (K := K) h2 he
      simp only [G] at ihe ⊢
      rw [card_split, hAB e (by omega) he, Nf_rec p e h2]
      -- multiply out
      have hexp : (p ^ (K - 1) * p ^ (K - 1)) * (p ^ (K - e) * p ^ (K - e)) * p ^ (4 * e) =
          p ^ (4 * K) * p ^ (2 * e - 2) := by
        have hx : (K - 1) + (K - 1) + ((K - e) + (K - e)) + 4 * e = 4 * K + (2 * e - 2) := by
          omega
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hx, pow_add]
      have hexp2 : p ^ (4 * e) = p ^ 4 * p ^ (4 * (e - 2)) * p ^ 4 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc ((p ^ 2 - 1) * (p ^ (K - 1) * p ^ (K - 1)) * (p ^ (K - e) * p ^ (K - e)) +
            (univ.filter (fun v : V p K => Q e v ∧ ¬ IsUnit v.2.1 ∧ ¬ IsUnit v.2.2.1)).card) *
            p ^ (4 * e)
          = (p ^ 2 - 1) * ((p ^ (K - 1) * p ^ (K - 1)) * (p ^ (K - e) * p ^ (K - e)) *
              p ^ (4 * e)) +
            (p ^ 4 * (univ.filter (fun v : V p K =>
              Q e v ∧ ¬ IsUnit v.2.1 ∧ ¬ IsUnit v.2.2.1)).card) * p ^ (4 * (e - 2)) * p ^ 4 := by
            rw [hexp2]; ring
        _ = p ^ (4 * K) * ((p ^ 2 - 1) * p ^ (2 * e - 2) + p ^ 4 * Nf p (e - 2)) := by
            rw [hexp, hD, ihe]; ring

/-- Entrywise description of `M * M = 0` for `2 × 2` matrices. -/
lemma mul_self_eq_zero_iff {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * M = 0 ↔ (M 0 0 * M 0 0 + M 0 1 * M 1 0 = 0 ∧ M 0 0 * M 0 1 + M 0 1 * M 1 1 = 0 ∧
      M 1 0 * M 0 0 + M 1 1 * M 1 0 = 0 ∧ M 1 0 * M 0 1 + M 1 1 * M 1 1 = 0) := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  tauto

lemma dvd_top_iff (t : ZMod (p ^ K)) : (p : ZMod (p ^ K)) ^ K ∣ t ↔ t = 0 := by
  have h0 : (p : ZMod (p ^ K)) ^ K = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [h0, zero_dvd_iff]

lemma a_eq (hK : 1 ≤ K) :
    OMA.S_oeis_a087726.a (p ^ K) = (univ.filter (fun v : V p K => Q K v)).card := by
  unfold OMA.S_oeis_a087726.a
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact {
    toFun := fun M => ⟨(M.1 0 0, M.1 0 1, M.1 1 0, M.1 1 1), by
      have := (mul_self_eq_zero_iff M.1).mp M.2
      unfold Q; simp only [dvd_top_iff]; exact this⟩
    invFun := fun v => ⟨!![v.1.1, v.1.2.1; v.1.2.2.1, v.1.2.2.2], by
      rw [mul_self_eq_zero_iff]
      have := v.2
      unfold Q at this; simp only [dvd_top_iff] at this
      simpa using this⟩
    left_inv := fun M => by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    right_inv := fun v => by
      rfl }

lemma a_prime_pow (hK : 1 ≤ K) : OMA.S_oeis_a087726.a (p ^ K) = Nf p K := by
  have h := G_formula (p := p) hK K le_rfl
  rw [a_eq hK]
  have hpos : 0 < p ^ (4 * K) := pow_pos hp.out.pos _
  simp only [G] at h
  rw [mul_comm (p ^ (4 * K))] at h
  exact Nat.eq_of_mul_eq_mul_right hpos h

lemma israel (k : ℕ) (hk : 0 < k) :
    4 * (Nf p k : ℤ) = (1 + 3 * (p : ℤ) ^ 2 + 2 * k * ((p : ℤ) ^ 2 - 1) +
      (-1 : ℤ) ^ k * ((p : ℤ) ^ 2 - 1)) * (p : ℤ) ^ (2 * k - 2) := by
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  simp only [Nf, show k ≠ 0 by omega, if_false]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show (j + j + 1) / 2 = j by omega, show (j + j) / 2 = j by omega,
      show 4 * j = (2 * (j + j) - 2) + 2 by omega, pow_add]
    push_cast [Nat.cast_sub hp2]
    rw [Even.neg_one_pow ⟨j, rfl⟩]
    ring
  · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega,
      show 4 * j = 2 * (2 * j + 1) - 2 by omega]
    push_cast [Nat.cast_sub hp2]
    rw [Odd.neg_one_pow ⟨j, rfl⟩]
    ring


lemma Nf_ge {k : ℕ} (hk : 0 < k) :
    (p ^ k) ^ 2 ≤ Nf p k ∧ (Nf p k = (p ^ k) ^ 2 ↔ k = 1) := by
  have hp2 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
    nlinarith
  have hA : (0 : ℤ) < (p : ℤ) ^ (2 * k - 2) := pow_pos (by exact_mod_cast hp.out.pos) _
  have hsq : ((p : ℤ) ^ k) ^ 2 = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * k - 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have key : 4 * (Nf p k : ℤ) - 4 * ((p : ℤ) ^ k) ^ 2 =
      (2 * k - 1 + (-1 : ℤ) ^ k) * ((p : ℤ) ^ 2 - 1) * (p : ℤ) ^ (2 * k - 2) := by
    rw [israel k hk, hsq]; ring
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hP : (0 : ℤ) < ((p : ℤ) ^ 2 - 1) * (p : ℤ) ^ (2 * k - 2) := by
    apply mul_pos <;> linarith
  rcases neg_one_pow_eq_or ℤ k with hs | hs
  · rw [hs] at key
    have hpos : (0 : ℤ) < 4 * (Nf p k : ℤ) - 4 * ((p : ℤ) ^ k) ^ 2 := by
      rw [key, mul_assoc]; exact mul_pos (by linarith) hP
    refine ⟨?_, ?_⟩
    · have : ((p ^ k) ^ 2 : ℕ) < Nf p k := by exact_mod_cast (by linarith : ((p : ℤ) ^ k) ^ 2 < Nf p k)
      omega
    · constructor
      · intro h
        exfalso
        have : (Nf p k : ℤ) = ((p : ℤ) ^ k) ^ 2 := by exact_mod_cast h
        linarith
      · rintro rfl
        norm_num at hs
  · rw [hs] at key
    rcases Nat.lt_or_ge 1 k with hk1 | hk1
    · have hpos : (0 : ℤ) < 4 * (Nf p k : ℤ) - 4 * ((p : ℤ) ^ k) ^ 2 := by
        rw [key, mul_assoc]
        have : (1 : ℤ) < k := by exact_mod_cast hk1
        exact mul_pos (by linarith) hP
      refine ⟨?_, ?_⟩
      · have : ((p ^ k) ^ 2 : ℕ) < Nf p k := by
          exact_mod_cast (by linarith : ((p : ℤ) ^ k) ^ 2 < Nf p k)
        omega
      · constructor
        · intro h
          exfalso
          have : (Nf p k : ℤ) = ((p : ℤ) ^ k) ^ 2 := by exact_mod_cast h
          linarith
        · intro h; omega
    · have hk' : k = 1 := by omega
      subst hk'
      have : Nf p 1 = (p ^ 1) ^ 2 := by
        have h1 := Nat.one_le_pow 2 p hp.out.pos
        simp [Nf]; omega
      exact ⟨this.ge, ⟨fun _ => rfl, fun _ => this⟩⟩

/-! ## Multiplicativity via the Chinese remainder theorem -/

lemma a_mul {m n : ℕ} (hmn : m.Coprime n) :
    OMA.S_oeis_a087726.a (m * n) = OMA.S_oeis_a087726.a m * OMA.S_oeis_a087726.a n := by
  unfold OMA.S_oeis_a087726.a
  set ψ := ZMod.chineseRemainder hmn
  let f1 : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp ψ.toRingHom
  let f2 : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp ψ.toRingHom
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun M =>
      (⟨M.1.map f1, by rw [← Matrix.map_mul, M.2, Matrix.map_zero _ (map_zero f1)]⟩,
        ⟨M.1.map f2, by rw [← Matrix.map_mul, M.2, Matrix.map_zero _ (map_zero f2)]⟩)
    invFun := fun P => ⟨Matrix.of fun i j => ψ.symm (P.1.1 i j, P.2.1 i j), by
      set N : Matrix (Fin 2) (Fin 2) (ZMod (m * n)) :=
        Matrix.of fun i j => ψ.symm (P.1.1 i j, P.2.1 i j) with hN
      have h1 : N.map f1 = P.1.1 := by ext i j; simp [hN, f1]
      have h2 : N.map f2 = P.2.1 := by ext i j; simp [hN, f2]
      have e1 : (N * N).map f1 = 0 := by rw [Matrix.map_mul, h1, P.1.2]
      have e2 : (N * N).map f2 = 0 := by rw [Matrix.map_mul, h2, P.2.2]
      ext i j
      apply ψ.injective
      rw [Matrix.zero_apply, map_zero]
      have a1 := congrFun (congrFun e1 i) j
      have a2 := congrFun (congrFun e2 i) j
      simp only [Matrix.map_apply, Matrix.zero_apply] at a1 a2
      exact Prod.ext a1 a2⟩
    left_inv := fun M => by
      apply Subtype.ext
      ext i j
      simp [f1, f2]
    right_inv := fun P => by
      apply Prod.ext <;> apply Subtype.ext <;> ext i j <;> simp [f1, f2] }

lemma a_one : OMA.S_oeis_a087726.a 1 = 1 := by
  unfold OMA.S_oeis_a087726.a
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨0, by simp⟩⟩⟩
  ext i j
  exact Subsingleton.elim _ _

lemma key (n : ℕ) : 0 < n →
    (OMA.S_oeis_a087726.a n = n ^ 2 ↔ Squarefree n) ∧ n ^ 2 ≤ OMA.S_oeis_a087726.a n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow q k hq hk =>
    intro _
    have : Fact q.Prime := ⟨hq⟩
    rw [a_prime_pow (p := q) hk]
    obtain ⟨hle, hiff⟩ := Nf_ge (p := q) hk
    refine ⟨?_, hle⟩
    rw [hiff, Nat.squarefree_pow_iff hq.ne_one hk.ne']
    simp [(Nat.prime_iff.mp hq).squarefree]
  | zero => intro h; omega
  | one => intro _; rw [a_one]; simp
  | coprime a b ha hb hab iha ihb =>
    intro _
    obtain ⟨ha1, ha2⟩ := iha (by omega)
    obtain ⟨hb1, hb2⟩ := ihb (by omega)
    rw [a_mul hab, Nat.squarefree_mul_iff]
    have hA : 0 < a ^ 2 := by positivity
    have hB : 0 < b ^ 2 := by positivity
    refine ⟨?_, by rw [mul_pow]; exact Nat.mul_le_mul ha2 hb2⟩
    rw [mul_pow, ← ha1, ← hb1]
    constructor
    · intro h
      refine ⟨hab, ?_, ?_⟩
      · by_contra hne
        have hlt : a ^ 2 < OMA.S_oeis_a087726.a a := lt_of_le_of_ne ha2 (Ne.symm hne)
        have : a ^ 2 * b ^ 2 < OMA.S_oeis_a087726.a a * OMA.S_oeis_a087726.a b :=
          Nat.mul_lt_mul_of_lt_of_le hlt hb2 (lt_of_lt_of_le hB hb2)
        omega
      · by_contra hne
        have hlt : b ^ 2 < OMA.S_oeis_a087726.a b := lt_of_le_of_ne hb2 (Ne.symm hne)
        have : a ^ 2 * b ^ 2 < OMA.S_oeis_a087726.a a * OMA.S_oeis_a087726.a b :=
          Nat.mul_lt_mul_of_le_of_lt ha2 hlt (lt_of_lt_of_le hA ha2)
        omega
    · rintro ⟨-, h1, h2⟩
      rw [h1, h2]

end OMA.P087726

open OMA.P087726 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087726.main := by
  refine ⟨fun n hn => (key n hn).1, fun p k hp hk => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [a_prime_pow hk]
  exact israel k hk
