import OMAStatements.S_mo_391380
import Mathlib

open scoped BigOperators

namespace HarperStability

universe u

abbrev Word (A : Type*) (n : ℕ) := Fin n → A

theorem sum_words_succ {A : Type*} [Fintype A] {R : Type*} [AddCommMonoid R]
    {n : ℕ} (f : Word A (n + 1) → R) :
    (∑ w, f w) = ∑ a, ∑ x : Word A n, f (Fin.cons a x) := by
  let e : A × Word A n ≃ Word A (n + 1) :=
    ⟨fun p => Fin.cons p.1 p.2, fun w => (w 0, Fin.tail w),
      by rintro ⟨a, x⟩; simp,
      Fin.cons_self_tail⟩
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

structure FiniteLaw (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace FiniteLaw

variable {A B : Type*} [Fintype A] [Fintype B]

def mean (P : FiniteLaw A) (f : A → ℝ) : ℝ := ∑ a, P.mass a * f a

theorem mean_congr (P : FiniteLaw A) {f g : A → ℝ}
    (h : ∀ a, 0 < P.mass a → f a = g a) : P.mean f = P.mean g := by
  apply Finset.sum_congr rfl
  intro a _
  rcases (P.nonneg a).eq_or_lt with ha | ha
  · simp [← ha]
  · rw [h a ha]

theorem mean_add (P : FiniteLaw A) (f g : A → ℝ) :
    P.mean (fun a => f a + g a) = P.mean f + P.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_mul_left (P : FiniteLaw A) (c : ℝ) (f : A → ℝ) :
    P.mean (fun a => c * f a) = c * P.mean f := by
  simp only [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem mean_const (P : FiniteLaw A) (c : ℝ) : P.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, P.total, one_mul]

theorem mean_mono (P : FiniteLaw A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    P.mean f ≤ P.mean g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg a)

theorem mass_le_one (P : FiniteLaw A) (a : A) : P.mass a ≤ 1 :=
  P.total ▸ Finset.single_le_sum (s := Finset.univ) (fun b _ => P.nonneg b) (Finset.mem_univ a)

noncomputable def point (a : A) : FiniteLaw A := by
  classical
  exact ⟨fun x => if x = a then 1 else 0, fun x => by split <;> positivity, by simp⟩

theorem point_mean (a : A) (f : A → ℝ) : (point a).mean f = f a := by
  classical
  simp [point, mean, ite_mul]

noncomputable def map (P : FiniteLaw A) (g : A → B) : FiniteLaw B := by
  classical
  refine ⟨fun b => ∑ a, if g a = b then P.mass a else 0, fun b => ?_, ?_⟩
  · exact Finset.sum_nonneg fun a _ => by split <;> first | exact P.nonneg a | positivity
  · rw [Finset.sum_comm]
    simpa using P.total

theorem map_mass (P : FiniteLaw A) (g : A → B) (b : B) :
    (P.map g).mass b = (by classical exact ∑ a, if g a = b then P.mass a else 0) := by
  classical
  rfl

theorem map_mean (P : FiniteLaw A) (g : A → B) (f : B → ℝ) :
    (P.map g).mean f = P.mean (f ∘ g) := by
  classical
  simp only [mean, map_mass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [eq_comm]

noncomputable def entropy (P : FiniteLaw A) : ℝ := P.mean fun a => - Real.log (P.mass a)

private theorem law_ext {P Q : FiniteLaw A} (h : ∀ a, P.mass a = Q.mass a) : P = Q := by
  cases P
  cases Q
  congr
  funext a
  exact h a

theorem ext_mass {P Q : FiniteLaw A} (h : ∀ a, P.mass a = Q.mass a) : P = Q :=
  law_ext h

noncomputable def joinWord {n : ℕ} (P : FiniteLaw A)
    (Q : A → FiniteLaw (Word A n)) : FiniteLaw (Word A (n + 1)) :=
  ⟨fun w => P.mass (w 0) * (Q (w 0)).mass (Fin.tail w),
    fun w => mul_nonneg (P.nonneg _) ((Q _).nonneg _),
    by
      rw [sum_words_succ]
      simp only [Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, total, mul_one]⟩

theorem joinWord_mass {n : ℕ} (P : FiniteLaw A) (Q : A → FiniteLaw (Word A n))
    (a : A) (x : Word A n) :
    (P.joinWord Q).mass (Fin.cons a x) = P.mass a * (Q a).mass x := by
  simp [joinWord]

theorem joinWord_mean {n : ℕ} (P : FiniteLaw A) (Q : A → FiniteLaw (Word A n))
    (f : Word A (n + 1) → ℝ) :
    (P.joinWord Q).mean f = P.mean (fun a => (Q a).mean fun x => f (Fin.cons a x)) := by
  rw [mean, sum_words_succ]
  simp only [joinWord_mass, mean, mul_assoc, Finset.mul_sum]

noncomputable def headLaw {n : ℕ} (P : FiniteLaw (Word A (n + 1))) : FiniteLaw A :=
  ⟨fun a => ∑ x : Word A n, P.mass (Fin.cons a x),
    fun a => Finset.sum_nonneg fun _ _ => P.nonneg _,
    by rw [← sum_words_succ]; exact P.total⟩

noncomputable def tailLaw [Inhabited A] {n : ℕ}
    (P : FiniteLaw (Word A (n + 1))) (a : A) : FiniteLaw (Word A n) := by
  classical
  exact if h : P.headLaw.mass a = 0 then point default else
    ⟨fun x => P.mass (Fin.cons a x) / P.headLaw.mass a,
      fun x => div_nonneg (P.nonneg _) (P.headLaw.nonneg _),
      by rw [← Finset.sum_div]; change P.headLaw.mass a / _ = _; exact div_self h⟩

theorem rejoin [Inhabited A] {n : ℕ} (P : FiniteLaw (Word A (n + 1))) :
    P.headLaw.joinWord P.tailLaw = P := by
  classical
  apply ext_mass
  intro w
  let a := w 0
  let x := Fin.tail w
  have hw : Fin.cons a x = w := Fin.cons_self_tail w
  rw [← hw, joinWord_mass]
  by_cases ha : P.headLaw.mass a = 0
  · have hx : P.mass (Fin.cons a x) ≤ P.headLaw.mass a :=
      Finset.single_le_sum (s := Finset.univ) (fun x _ => P.nonneg (Fin.cons a x))
        (Finset.mem_univ x)
    rw [ha, zero_mul]
    exact le_antisymm (P.nonneg _) (hx.trans_eq ha)
  · rw [tailLaw, dif_neg ha]
    change P.headLaw.mass a * (P.mass (Fin.cons a x) / P.headLaw.mass a) = _
    field_simp

theorem tailLaw_pos [Inhabited A] {n : ℕ} (P : FiniteLaw (Word A (n + 1)))
    {a : A} {x : Word A n} (h : 0 < P.mass (Fin.cons a x)) :
    0 < P.headLaw.mass a ∧ 0 < (P.tailLaw a).mass x := by
  have heq : P.headLaw.mass a * (P.tailLaw a).mass x = P.mass (Fin.cons a x) := by
    rw [← joinWord_mass, rejoin]
  have hp : 0 < P.headLaw.mass a * (P.tailLaw a).mass x := heq ▸ h
  exact ⟨pos_of_mul_pos_left hp ((P.tailLaw a).nonneg x), 
    pos_of_mul_pos_right hp (P.headLaw.nonneg a)⟩

theorem joinWord_entropy {n : ℕ} (P : FiniteLaw A) (Q : A → FiniteLaw (Word A n)) :
    (P.joinWord Q).entropy = P.entropy + P.mean (fun a => (Q a).entropy) := by
  simp only [entropy, joinWord_mean]
  rw [← mean_add]
  apply mean_congr
  intro a ha
  rw [← mean_const (Q a) (-Real.log (P.mass a)), ← mean_add]
  apply mean_congr
  intro x hx
  rw [joinWord_mass, Real.log_mul ha.ne' hx.ne']
  ring

end FiniteLaw

/-- A probability tree for words of a fixed length. Branches of zero mass
still carry a normalized law so the recursive operations are total. -/
def LawTree (A : Type u) [Fintype A] : ℕ → Type u
  | 0 => PUnit
  | n + 1 => FiniteLaw A × (A → LawTree A n)

namespace LawTree

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def law : {n : ℕ} → LawTree A n → FiniteLaw (Word A n)
  | 0, _ => FiniteLaw.point Fin.elim0
  | _ + 1, T => T.1.joinWord fun a => law (T.2 a)

noncomputable def ofLaw [Inhabited A] : {n : ℕ} → FiniteLaw (Word A n) → LawTree A n
  | 0, _ => PUnit.unit
  | _ + 1, P => (P.headLaw, fun a => ofLaw (P.tailLaw a))

theorem law_ofLaw [Inhabited A] {n : ℕ} (P : FiniteLaw (Word A n)) :
    (ofLaw P).law = P := by
  induction n with
  | zero =>
    apply FiniteLaw.ext_mass
    intro w
    classical
    have he : w = Fin.elim0 := Subsingleton.elim _ _
    have huni : (Finset.univ : Finset (Word A 0)) = {w} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    have h := P.total
    rw [huni, Finset.sum_singleton] at h
    simpa only [law, FiniteLaw.point, he, if_true] using h.symm
  | succ n ih =>
    change P.headLaw.joinWord (fun a => (ofLaw (P.tailLaw a)).law) = P
    simp only [ih, FiniteLaw.rejoin]

/-- Add the value of a local statistic along the realized branch. -/
noncomputable def pathSum (f : FiniteLaw A → A → ℝ) :
    {n : ℕ} → LawTree A n → Word A n → ℝ
  | 0, _, _ => 0
  | _ + 1, T, w => f T.1 (w 0) + pathSum f (T.2 (w 0)) (Fin.tail w)

theorem pathSum_cons (f : FiniteLaw A → A → ℝ) {n : ℕ} (P : FiniteLaw A)
    (Q : A → LawTree A n) (a : A) (x : Word A n) :
    pathSum f (n := n + 1) (P, Q) (Fin.cons a x) = f P a + pathSum f (Q a) x := by
  let y : Word A (n + 1) := Fin.cons a x
  change f P (y 0) + pathSum f (Q (y 0)) (Fin.tail y) = _
  simp only [y, Fin.cons_zero, Fin.tail_cons]

theorem pathSum_zero_mean_and_second (f : FiniteLaw A → A → ℝ) {V : ℝ}
    (hmean : ∀ P : FiniteLaw A, P.mean (f P) = 0)
    (hV : ∀ P : FiniteLaw A, P.mean (fun a => (f P a) ^ 2) ≤ V)
    {n : ℕ} (T : LawTree A n) :
    T.law.mean (pathSum f T) = 0 ∧
      T.law.mean (fun x => (pathSum f T x) ^ 2) ≤ (n : ℝ) * V := by
  induction n with
  | zero =>
    simp [pathSum, law, FiniteLaw.mean_const]
  | succ n ih =>
    rcases T with ⟨P, Q⟩
    change (P.joinWord fun a => (Q a).law).mean (pathSum f (n := n + 1) (P, Q)) = 0 ∧
      (P.joinWord fun a => (Q a).law).mean (fun x => (pathSum f (n := n + 1) (P, Q) x) ^ 2) ≤ _
    simp only [FiniteLaw.joinWord_mean, pathSum_cons]
    constructor
    · simp only [FiniteLaw.mean_add, FiniteLaw.mean_const, fun a => (ih (Q a)).1, add_zero]
      exact hmean P
    · have hadd (a : A) :
        (Q a).law.mean (fun x => (f P a + pathSum f (Q a) x) ^ 2) =
          (f P a) ^ 2 + (Q a).law.mean (fun x => (pathSum f (Q a) x) ^ 2) := by
        simp only [add_sq, FiniteLaw.mean_add, FiniteLaw.mean_const,
          FiniteLaw.mean_mul_left, (ih (Q a)).1, mul_zero, add_zero]
      simp only [hadd, FiniteLaw.mean_add]
      have hle := P.mean_mono (fun a => (ih (Q a)).2)
      rw [FiniteLaw.mean_const] at hle
      push_cast
      linarith [hV P]

/-- The sum of surprises is the negative log of the word mass on its support. -/
theorem pathSum_surprise {n : ℕ} (T : LawTree A n) (x : Word A n)
    (hx : 0 < T.law.mass x) :
    pathSum (fun P a => -Real.log (P.mass a)) T x = -Real.log (T.law.mass x) := by
  induction n with
  | zero =>
    classical
    have he : x = Fin.elim0 := Subsingleton.elim _ _
    simp [pathSum, law, FiniteLaw.point, he]
  | succ n ih =>
    rcases T with ⟨P, Q⟩
    let a := x 0
    let z := Fin.tail x
    have hcons : Fin.cons a z = x := Fin.cons_self_tail x
    rw [← hcons] at hx ⊢
    change 0 < (P.joinWord fun a => (Q a).law).mass (Fin.cons a z) at hx
    rw [FiniteLaw.joinWord_mass] at hx
    have hp : 0 < P.mass a := pos_of_mul_pos_left hx ((Q a).law.nonneg z)
    have hq : 0 < (Q a).law.mass z := pos_of_mul_pos_right hx (P.nonneg a)
    rw [pathSum_cons, ih (Q a) z hq]
    change -Real.log (P.mass a) + -Real.log ((Q a).law.mass z) =
      -Real.log ((P.joinWord fun a => (Q a).law).mass (Fin.cons a z))
    rw [FiniteLaw.joinWord_mass, Real.log_mul hp.ne' hq.ne']
    ring

end LawTree
end HarperStability

open scoped BigOperators

namespace HarperStability

namespace FiniteLaw

theorem bool_mass_add (P : FiniteLaw Bool) (a : Bool) : P.mass a + P.mass (!a) = 1 := by
  have h := P.total
  rw [Fintype.sum_bool] at h
  cases a <;> simp_all [add_comm]

noncomputable def minority (P : FiniteLaw Bool) : ℝ := min (P.mass false) (P.mass true)

theorem minority_mem (P : FiniteLaw Bool) : P.minority ∈ Set.Icc 0 (1 / 2) := by
  refine ⟨le_min (P.nonneg _) (P.nonneg _), ?_⟩
  have h := P.bool_mass_add false
  change P.mass false + P.mass true = 1 at h
  change min (P.mass false) (P.mass true) ≤ _
  linarith [min_le_left (P.mass false) (P.mass true),
    min_le_right (P.mass false) (P.mass true)]

theorem bool_entropy (P : FiniteLaw Bool) (a : Bool) :
    P.entropy = Real.binEntropy (P.mass a) := by
  have h := P.bool_mass_add a
  have h' : P.mass (!a) = 1 - P.mass a := by linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← h']
  unfold entropy mean Real.negMulLog
  rw [Fintype.sum_bool]
  cases a <;> simp [add_comm]

theorem minority_entropy (P : FiniteLaw Bool) : P.entropy = Real.binEntropy P.minority := by
  rcases le_total (P.mass false) (P.mass true) with h | h
  · rw [minority, min_eq_left h]
    exact P.bool_entropy false
  · rw [minority, min_eq_right h]
    exact P.bool_entropy true

private theorem mass_log_sq_le {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    x * (Real.log x) ^ 2 ≤ 4 := by
  rcases hx.eq_or_lt with hzero | hx
  · simp [← hzero]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hs₁ : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx₁
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt hx.le] at hlog
  have hm := mul_le_mul_of_nonneg_right hlog hs.le
  rw [sub_mul, inv_mul_cancel₀ hs.ne', one_mul] at hm
  have hbound : -(Real.log x * Real.sqrt x) ≤ 2 := by nlinarith
  have hpos : 0 ≤ -(Real.log x * Real.sqrt x) :=
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx.le hx₁) hs.le)
  have hsq := sq_le_sq' (show -2 ≤ -(Real.log x * Real.sqrt x) by linarith) hbound
  rw [neg_sq, mul_pow, Real.sq_sqrt hx.le] at hsq
  nlinarith

theorem bool_surprise_second (P : FiniteLaw Bool) :
    P.mean (fun a => (-Real.log (P.mass a) - P.entropy) ^ 2) ≤ 8 := by
  have hraw : P.mean (fun a => (-Real.log (P.mass a)) ^ 2) ≤ 8 := by
    rw [mean, Fintype.sum_bool]
    simp only [neg_sq]
    linarith [mass_log_sq_le (P.nonneg true) (P.mass_le_one true),
      mass_log_sq_le (P.nonneg false) (P.mass_le_one false)]
  simp only [sub_eq_add_neg, add_sq, mean_add, mean_const]
  have hent : P.mean (fun a => -Real.log (P.mass a) * -P.entropy) =
      -P.entropy * P.entropy := by
    simp only [mul_comm (-Real.log _) (-P.entropy), mean_mul_left]
    rfl
  have hcross : P.mean (fun a => 2 * -Real.log (P.mass a) * -P.entropy) =
      2 * (-P.entropy * P.entropy) := by
    simp only [mul_assoc, mean_mul_left, hent]
  rw [hcross, neg_sq]
  nlinarith [sq_nonneg P.entropy]

end FiniteLaw

abbrev BitPair := Bool × Bool

private noncomputable def flipMass (b : ℝ) (P : FiniteLaw Bool) (a : Bool) : ℝ :=
  b * max 0 (P.mass a - P.mass (!a))

private theorem flipMass_spec {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2))
    (P : FiniteLaw Bool) (a : Bool) : flipMass b P a ∈ Set.Icc 0 (P.mass a) := by
  have hmax : max 0 (P.mass a - P.mass (!a)) ≤ P.mass a :=
    max_le (P.nonneg a) (sub_le_self _ (P.nonneg (!a)))
  have hb₁ : b ≤ 1 := hb.2.trans (by norm_num)
  exact ⟨mul_nonneg hb.1 (le_max_left _ _),
    (mul_le_mul_of_nonneg_left hmax hb.1).trans
      (by simpa using mul_le_mul_of_nonneg_right hb₁ (P.nonneg a))⟩

/-- Joint distribution of a source bit and an output bit after a majority-only flip. -/
noncomputable def bitCoupling {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2))
    (P : FiniteLaw Bool) : FiniteLaw BitPair :=
  ⟨fun ab => if ab.1 = ab.2 then P.mass ab.1 - flipMass b P ab.1 else flipMass b P ab.1,
    fun ab => by
      split
      · exact sub_nonneg.mpr (flipMass_spec hb P ab.1).2
      · exact (flipMass_spec hb P ab.1).1,
    by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp
      simpa using P.bool_mass_add true⟩

theorem bitCoupling_row {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2)) (P : FiniteLaw Bool)
    (a : Bool) : (∑ y, (bitCoupling hb P).mass (a, y)) = P.mass a := by
  rw [Fintype.sum_bool]
  cases a <;> simp [bitCoupling]

theorem bitCoupling_first {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2)) (P : FiniteLaw Bool)
    (f : Bool → ℝ) : (bitCoupling hb P).mean (fun ab => f ab.1) = P.mean f := by
  rw [FiniteLaw.mean, Fintype.sum_prod_type, FiniteLaw.mean]
  simp_rw [← Finset.sum_mul, bitCoupling_row]

def flipIndicator (ab : BitPair) : ℝ := if ab.1 = ab.2 then 0 else 1

theorem flipIndicator_mem (ab : BitPair) : flipIndicator ab ∈ Set.Icc 0 1 := by
  unfold flipIndicator
  split <;> constructor <;> norm_num

theorem bitCoupling_flip_mean {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2)) (P : FiniteLaw Bool) :
    (bitCoupling hb P).mean flipIndicator = b * (1 - 2 * P.minority) := by
  have h := P.bool_mass_add false
  change P.mass false + P.mass true = 1 at h
  rw [FiniteLaw.mean, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [bitCoupling, flipIndicator, Bool.true_eq_false, Bool.false_eq_true,
    ↓reduceIte, mul_zero, zero_add, mul_one, add_zero, flipMass, Bool.not_true, Bool.not_false]
  rcases le_total (P.mass false) (P.mass true) with hle | hle
  · simp only [max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle),
      FiniteLaw.minority, min_eq_left hle, mul_zero, add_zero]
    congr 1
    linarith
  · simp only [max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle),
      FiniteLaw.minority, min_eq_right hle, mul_zero, zero_add]
    congr 1
    linarith

theorem bitCoupling_second_entropy {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2))
    (P : FiniteLaw Bool) :
    ((bitCoupling hb P).map Prod.snd).entropy =
      Real.binEntropy (b + (1 - 2 * b) * P.minority) := by
  have h := P.bool_mass_add false
  change P.mass false + P.mass true = 1 at h
  let Q := (bitCoupling hb P).map Prod.snd
  have hQ (a : Bool) : Q.mass a = P.mass a - flipMass b P a + flipMass b P (!a) := by
    classical
    rw [FiniteLaw.map_mass, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    cases a <;> simp [bitCoupling, add_comm]
  rcases le_total (P.mass false) (P.mass true) with hle | hle
  · rw [Q.bool_entropy false, hQ]
    simp only [flipMass, Bool.not_true, Bool.not_false, max_eq_left (sub_nonpos.mpr hle),
      max_eq_right (sub_nonneg.mpr hle), FiniteLaw.minority, min_eq_left hle, mul_zero, sub_zero]
    congr 1
    nlinarith [congrArg (b * ·) h]
  · rw [Q.bool_entropy true, hQ]
    simp only [flipMass, Bool.not_true, Bool.not_false, max_eq_left (sub_nonpos.mpr hle),
      max_eq_right (sub_nonneg.mpr hle), FiniteLaw.minority, min_eq_right hle, mul_zero, sub_zero]
    congr 1
    nlinarith [congrArg (b * ·) h]

namespace LawTree

noncomputable def couple {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2)) :
    {n : ℕ} → LawTree Bool n → LawTree BitPair n
  | 0, _ => PUnit.unit
  | _ + 1, T => (bitCoupling hb T.1, fun xy => couple hb (T.2 xy.1))

theorem cons_map {A B : Type*} {n : ℕ} (g : A → B) (a : A) (x : Word A n) :
    (g ∘ (Fin.cons a x : Word A (n + 1))) = Fin.cons (g a) (g ∘ x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

theorem couple_first_mean {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2))
    {n : ℕ} (T : LawTree Bool n) (f : Word Bool n → ℝ) :
    (T.couple hb).law.mean (fun w => f (Prod.fst ∘ w)) = T.law.mean f := by
  induction n with
  | zero =>
    simp only [law, FiniteLaw.point_mean]
    congr
    exact Subsingleton.elim _ _
  | succ n ih =>
    rcases T with ⟨P, Q⟩
    simp only [couple, law, FiniteLaw.joinWord_mean]
    have h (xy : BitPair) : ((Q xy.1).couple hb).law.mean
          (fun w => f (Prod.fst ∘ Fin.cons xy w)) =
        (Q xy.1).law.mean (fun w => f (Fin.cons xy.1 w)) := by
      simp only [cons_map]
      exact ih (Q xy.1) (fun w => f (Fin.cons xy.1 w))
    simp only [h]
    exact bitCoupling_first hb P (fun a => (Q a).law.mean fun x => f (Fin.cons a x))

end LawTree
end HarperStability

open scoped BigOperators

namespace HarperStability

private theorem log_ratio_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  rw [Real.log_div hq.ne' hp.ne'] at h
  have hmul : p * (q / p - 1) = q - p := by
    field_simp
  rwa [hmul] at h

/-- The unnormalized finite log-sum inequality, including zero masses. -/
theorem logSum {Ω : Type*} (s : Finset Ω) (p q : Ω → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hdom : ∀ x ∈ s, 0 < p x → 0 < q x) :
    (∑ x ∈ s, p x) * (Real.log (∑ x ∈ s, p x) - Real.log (∑ x ∈ s, q x)) ≤
      ∑ x ∈ s, p x * (Real.log (p x) - Real.log (q x)) := by
  classical
  let P := ∑ x ∈ s, p x
  let Q := ∑ x ∈ s, q x
  have hP : 0 ≤ P := Finset.sum_nonneg hp
  rcases hP.eq_or_lt with hP0 | hPpos
  · have hz : ∀ x ∈ s, p x = 0 := by
      intro x hx
      have hle : p x ≤ P := Finset.single_le_sum hp hx
      linarith [hp x hx]
    have hsum : (∑ x ∈ s, p x * (Real.log (p x) - Real.log (q x))) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]
    change P * (Real.log P - Real.log Q) ≤ _
    rw [← hP0, zero_mul, hsum]
  have hQpos : 0 < Q := by
    by_contra! hQ
    have hz : ∀ x ∈ s, p x = 0 := by
      intro x hx
      have hqle : q x ≤ Q := Finset.single_le_sum hq hx
      by_contra! hne
      have hp' : 0 < p x := lt_of_le_of_ne (hp x hx) (Ne.symm hne)
      linarith [hdom x hx hp']
    have hsum : P = 0 := by simpa [P] using Finset.sum_eq_zero hz
    linarith
  let R := P / Q
  have hR : 0 < R := div_pos hPpos hQpos
  have hlogR : Real.log R = Real.log P - Real.log Q := Real.log_div hPpos.ne' hQpos.ne'
  have hterm (x) (hx : x ∈ s) :
      p x * (Real.log R - (Real.log (p x) - Real.log (q x))) ≤ R * q x - p x := by
    rcases (hp x hx).eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul, sub_zero]
      exact mul_nonneg hR.le (hq x hx)
    · have hqx := hdom x hx hpos
      have ht := log_ratio_le hpos (mul_pos hR hqx)
      rw [Real.log_mul hR.ne' hqx.ne'] at ht
      linarith
  have ht : P * Real.log R - (∑ x ∈ s, p x * (Real.log (p x) - Real.log (q x))) ≤
      R * Q - P := by
    simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      using Finset.sum_le_sum hterm
  rw [div_mul_cancel₀ P hQpos.ne'] at ht
  rw [hlogR] at ht
  change P * (Real.log P - Real.log Q) ≤ _
  linarith

/-- Entropy of a finite distribution supported on a given finite set is at most its log-cardinality. -/
theorem entropy_le_log_card {Ω : Type*} (s : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hs : ∑ x ∈ s, p x = 1) :
    -(∑ x ∈ s, p x * Real.log (p x)) ≤ Real.log (s.card : ℝ) := by
  have h := logSum s p (fun _ => 1) hp (fun _ _ => zero_le_one)
    (fun _ _ _ => zero_lt_one)
  simp [hs] at h
  linarith

/-- The entropy chain rule with conditional masses written as quotients.
A zero-mass fiber contributes zero. -/
theorem entropy_chain {A B : Type*} [Fintype A] [Fintype B] (p : A → B → ℝ)
    (hp : ∀ a b, 0 ≤ p a b) :
    let m : A → ℝ := fun a => ∑ b, p a b;
    -(∑ a, ∑ b, p a b * Real.log (p a b)) =
      -(∑ a, m a * Real.log (m a)) +
        (∑ a, m a * (-(∑ b, (p a b / m a) * Real.log (p a b / m a)))) := by
  classical
  dsimp only
  let m := fun a => ∑ b, p a b
  change -(∑ a, ∑ b, p a b * Real.log (p a b)) =
    -(∑ a, m a * Real.log (m a)) +
      (∑ a, m a * (-(∑ b, (p a b / m a) * Real.log (p a b / m a))))
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  try simp only [Finset.sum_neg_distrib]
  have hm : 0 ≤ m a := Finset.sum_nonneg fun b _ => hp a b
  rcases hm.eq_or_lt with ha | ha
  · have hz : ∀ b, p a b = 0 := by
      intro b
      have hle : p a b ≤ m a := Finset.single_le_sum (fun b _ => hp a b) (Finset.mem_univ b)
      linarith [hp a b]
    simp [hz, ← ha]
  · have hterm (b : B) :
        p a b * Real.log (p a b) =
          p a b * Real.log (m a) + (p a b / m a) * Real.log (p a b / m a) * m a := by
      rcases (hp a b).eq_or_lt with hb | hb
      · simp [← hb]
      · rw [Real.log_div hb.ne' ha.ne']
        field_simp [ha.ne']
        ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    change -(m a * Real.log (m a) +
      (∑ b, (p a b / m a) * Real.log (p a b / m a)) * m a) = _
    ring

/-- The probability of an event remains small under a law of sublinear relative entropy
when the reference law assigns exponentially small mass to that event. -/
theorem event_log_bound {Ω : Type*} [Fintype Ω] (s : Finset Ω) (p q : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (hdom : ∀ x, 0 < p x → 0 < q x)
    (hqpos : 0 < ∑ x ∈ s, q x) (hqsmall : ∑ x ∈ s, q x < 1) :
    (∑ x ∈ s, p x) * (-Real.log (∑ x ∈ s, q x)) ≤
      (∑ x, p x * (Real.log (p x) - Real.log (q x))) + Real.log 2 := by
  classical
  let P := ∑ x ∈ s, p x
  let Q := ∑ x ∈ s, q x
  let term := fun x => p x * (Real.log (p x) - Real.log (q x))
  have hpc : (∑ x ∈ sᶜ, p x) = 1 - P := by
    have h := Finset.sum_add_sum_compl s p
    rw [hp₁] at h
    linarith [show P = ∑ x ∈ s, p x from rfl]
  have hqc : (∑ x ∈ sᶜ, q x) = 1 - Q := by
    have h := Finset.sum_add_sum_compl s q
    rw [hq₁] at h
    linarith [show Q = ∑ x ∈ s, q x from rfl]
  have hsP₁ : 0 ≤ 1 - P := hpc ▸ Finset.sum_nonneg fun x _ => hp x
  have hq' : Real.log (1 - Q) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.mpr hqsmall.le) (by linarith)
  have he := logSum s p q (fun x _ => hp x) (fun x _ => hq x) (fun x _ => hdom x)
  have hc := logSum sᶜ p q (fun x _ => hp x) (fun x _ => hq x) (fun x _ => hdom x)
  rw [hpc, hqc] at hc
  change P * (Real.log P - Real.log Q) ≤ ∑ x ∈ s, term x at he
  change (1 - P) * (Real.log (1 - P) - Real.log (1 - Q)) ≤ ∑ x ∈ sᶜ, term x at hc
  have htotal := add_le_add he hc
  rw [Finset.sum_add_sum_compl] at htotal
  have hentropy := Real.binEntropy_le_log_two (p := P)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog] at hentropy
  change P * (-Real.log Q) ≤ ∑ x, term x + Real.log 2
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hsP₁ hq']





end HarperStability

open scoped BigOperators

namespace HarperStability

namespace FiniteLaw

variable {A B : Type*} [Fintype A] [Fintype B]

theorem mean_sub (P : FiniteLaw A) (f g : A → ℝ) :
    P.mean (fun a => f a - g a) = P.mean f - P.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem entropy_eq (P : FiniteLaw A) :
    P.entropy = -(∑ a, P.mass a * Real.log (P.mass a)) := by
  simp [entropy, mean]

/-- Forgetting part of the first letter blends the conditional laws of the
tail. The log-sum inequality controls the entropy of that blend. -/
theorem projected_join_entropy {n : ℕ} (P : FiniteLaw A)
    (Q : A → FiniteLaw (Word A n)) (g : A → B) :
    ((P.joinWord Q).map (fun w => g ∘ w)).entropy ≥
      (P.map g).entropy + P.mean (fun a => ((Q a).map (fun w => g ∘ w)).entropy) := by
  classical
  let L := (P.joinWord Q).map (fun w => g ∘ w)
  let M := P.map g
  let Z := fun a => (Q a).map (fun w => g ∘ w)
  let I := fun b a => if g a = b then P.mass a else 0
  have hI (b : B) (a : A) : 0 ≤ I b a := by
    unfold I
    split <;> first | exact P.nonneg a | positivity
  have hM (b : B) : (∑ a, I b a) = M.mass b := (P.map_mass g b).symm
  have hL (b : B) (w : Word B n) :
      L.mass (Fin.cons b w) = ∑ a, I b a * (Z a).mass w := by
    rw [map_mass, sum_words_succ]
    apply Finset.sum_congr rfl
    intro a _
    have he (v : Word A n) :
        (g ∘ Fin.cons a v) = Fin.cons b w ↔ g a = b ∧ (g ∘ v) = w := by
      rw [LawTree.cons_map]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using congrFun h 0
        · simpa using congrArg Fin.tail h
      · rintro ⟨ha, hv⟩
        simp [ha, hv]
    simp only [he, joinWord_mass, Z, map_mass, I]
    by_cases ha : g a = b
    · simp only [ha, true_and, if_true, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split <;> simp_all
    · simp [ha]
  have htail (b : B) : (∑ w : Word B n, L.mass (Fin.cons b w)) = M.mass b := by
    simp only [hL]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, total, mul_one] using hM b
  have hlog (b : B) (w : Word B n) :
      L.mass (Fin.cons b w) * (Real.log (L.mass (Fin.cons b w)) - Real.log (M.mass b)) ≤
        ∑ a, I b a * ((Z a).mass w * Real.log ((Z a).mass w)) := by
    have h := logSum Finset.univ (fun a => I b a * (Z a).mass w) (I b)
      (fun a _ => mul_nonneg (hI b a) ((Z a).nonneg w))
      (fun a _ => hI b a)
      (fun a _ ha => pos_of_mul_pos_left ha ((Z a).nonneg w))
    rw [← hL, hM] at h
    apply h.trans_eq
    apply Finset.sum_congr rfl
    intro a _
    rcases (hI b a).eq_or_lt with hi | hi
    · simp [← hi]
    rcases ((Z a).nonneg w).eq_or_lt with hw | hw
    · simp [← hw]
    rw [Real.log_mul hi.ne' hw.ne']
    ring
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => Finset.sum_le_sum (s := Finset.univ) (fun w _ => hlog b w))
  have hleft :
      (∑ b, ∑ w : Word B n,
        L.mass (Fin.cons b w) * (Real.log (L.mass (Fin.cons b w)) - Real.log (M.mass b))) =
        -L.entropy + M.entropy := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htail, entropy_eq]
    rw [sum_words_succ]
    ring
  have hright :
      (∑ b, ∑ w : Word B n, ∑ a, I b a * ((Z a).mass w * Real.log ((Z a).mass w))) =
        -P.mean (fun a => (Z a).entropy) := by
    simp only [mean, entropy_eq, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp_rw [Finset.sum_comm (f := fun w a => I _ a * ((Z a).mass w * Real.log ((Z a).mass w))),
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [I, ite_mul, eq_comm]
  rw [hleft, hright] at ht
  change M.entropy + P.mean (fun a => (Z a).entropy) ≤ L.entropy
  linarith

end FiniteLaw

namespace LawTree

variable {A B : Type*} [Fintype A] [Fintype B]

theorem pathSum_add (f g : FiniteLaw A → A → ℝ)
    {n : ℕ} (T : LawTree A n) (x : Word A n) :
    pathSum (fun P a => f P a + g P a) T x = pathSum f T x + pathSum g T x := by
  induction n with
  | zero => simp [pathSum]
  | succ n ih =>
    simp only [pathSum, ih]
    ring

theorem pathSum_sub (f g : FiniteLaw A → A → ℝ)
    {n : ℕ} (T : LawTree A n) (x : Word A n) :
    pathSum (fun P a => f P a - g P a) T x = pathSum f T x - pathSum g T x := by
  induction n with
  | zero => simp [pathSum]
  | succ n ih =>
    simp only [pathSum, ih]
    ring

theorem pathSum_const (c : ℝ) {n : ℕ} (T : LawTree A n) (x : Word A n) :
    pathSum (fun _ _ => c) T x = (n : ℝ) * c := by
  induction n with
  | zero => simp [pathSum]
  | succ n ih =>
    simp only [pathSum, ih, Nat.cast_succ]
    ring

theorem pathSum_mul_left (c : ℝ) (f : FiniteLaw A → A → ℝ)
    {n : ℕ} (T : LawTree A n) (x : Word A n) :
    pathSum (fun P a => c * f P a) T x = c * pathSum f T x := by
  induction n with
  | zero => simp [pathSum]
  | succ n ih =>
    simp only [pathSum, ih, mul_add]

theorem pathSum_entropy_map_le (g : A → B) :
    ∀ {n : ℕ} (T : LawTree A n),
      T.law.mean (pathSum (fun P _ => (P.map g).entropy) T) ≤
        (T.law.map (fun w => g ∘ w)).entropy
  | 0, T => by
    rw [show pathSum (fun P _ => (P.map g).entropy) T = (fun _ => 0) by rfl,
      FiniteLaw.mean_const, FiniteLaw.entropy]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (FiniteLaw.nonneg _ w)
      (neg_nonneg.mpr (Real.log_nonpos (FiniteLaw.nonneg _ w) (FiniteLaw.mass_le_one _ w)))
  | _ + 1, (P, Q) => by
    simp only [law, FiniteLaw.joinWord_mean, pathSum_cons,
      FiniteLaw.mean_add, FiniteLaw.mean_const]
    exact (add_le_add le_rfl (P.mean_mono (fun a => pathSum_entropy_map_le g (Q a)))).trans
      (P.projected_join_entropy (fun a => (Q a).law) g)

theorem surprise_concentration {n : ℕ} (T : LawTree Bool n) :
    T.law.mean (fun x => (-Real.log (T.law.mass x) -
      pathSum (fun P _ => Real.binEntropy P.minority) T x) ^ 2) ≤ (n : ℝ) * 8 := by
  let D := fun (P : FiniteLaw Bool) a => -Real.log (P.mass a) - P.entropy
  have hD (P : FiniteLaw Bool) : P.mean (D P) = 0 := by
    rw [show D P = (fun a => -Real.log (P.mass a) - P.entropy) by rfl,
      FiniteLaw.mean_sub, FiniteLaw.mean_const]
    exact sub_self _
  have hv := (T.pathSum_zero_mean_and_second D hD FiniteLaw.bool_surprise_second).2
  refine le_trans ?_ hv
  apply le_of_eq
  apply T.law.mean_congr
  intro x hx
  rw [← T.pathSum_surprise x hx]
  simp only [D, pathSum_sub, FiniteLaw.minority_entropy]

theorem couple_pathSum_lift {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2))
    (f : FiniteLaw Bool → Bool → ℝ) (g : FiniteLaw BitPair → BitPair → ℝ)
    (h : ∀ P a y, g (bitCoupling hb P) (a, y) = f P a)
    {n : ℕ} (T : LawTree Bool n) (w : Word BitPair n) :
    pathSum g (T.couple hb) w = pathSum f T (Prod.fst ∘ w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases T with ⟨P, Q⟩
    simp only [couple, pathSum, Function.comp_apply]
    have hw : g (bitCoupling hb P) (w 0) = f P (w 0).1 := h P (w 0).1 (w 0).2
    rw [hw, ih (Q (w 0).1) (Fin.tail w)]
    rfl

theorem output_entropy_lower {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2))
    {n : ℕ} (T : LawTree Bool n) :
    T.law.mean (pathSum (fun P _ => Real.binEntropy (b + (1 - 2 * b) * P.minority)) T) ≤
      ((T.couple hb).law.map (fun w => Prod.snd ∘ w)).entropy := by
  refine le_trans ?_ (pathSum_entropy_map_le Prod.snd (T.couple hb))
  apply le_of_eq
  rw [← couple_first_mean hb]
  apply FiniteLaw.mean_congr
  intro w _
  symm
  exact couple_pathSum_lift hb _ _ (fun P _ _ => bitCoupling_second_entropy hb P) T w

end LawTree
end HarperStability

open scoped BigOperators

namespace HarperStability

namespace FiniteLaw

variable {A : Type*} [Fintype A]

theorem centered_second_le_one (P : FiniteLaw A) (f : A → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc 0 1) :
    P.mean (fun a => (f a - P.mean f) ^ 2) ≤ 1 := by
  have hzero : 0 ≤ P.mean f := by
    simpa only [mean_const] using P.mean_mono (fun a => (hf a).1)
  have hone : P.mean f ≤ 1 := by
    simpa only [mean_const] using P.mean_mono (fun a => (hf a).2)
  suffices h : P.mean (fun a => (f a - P.mean f) ^ 2) ≤ P.mean (fun _ => 1) by
    simpa only [mean_const] using h
  apply P.mean_mono
  intro a
  simpa only [one_pow] using
    sq_le_sq' (by linarith [(hf a).1] : -1 ≤ f a - P.mean f) (by linarith [(hf a).2])

/-- A finite-law version of the two-sided Chebyshev bound. -/
theorem event_mul_le_second (P : FiniteLaw A) (f : A → ℝ) (s : Finset A)
    {d : ℝ} (hs : ∀ a ∈ s, d ^ 2 ≤ (f a) ^ 2) :
    (∑ a ∈ s, P.mass a) * d ^ 2 ≤ P.mean (fun a => (f a) ^ 2) := by
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (hs a ha) (P.nonneg a))).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun a _ _ => mul_nonneg (P.nonneg a) (sq_nonneg _))

/-- A finite-law entropy bound from the size and mass of a nonempty typical set. -/
theorem entropy_le_typical (P : FiniteLaw A) (s : Finset A) (hs : s.Nonempty) :
    P.entropy ≤ Real.log (s.card : ℝ) + Real.log 2 +
      (1 - ∑ a ∈ s, P.mass a) * Real.log (Fintype.card A : ℝ) := by
  classical
  let p := ∑ a ∈ s, P.mass a
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun a _ => P.nonneg a
  have hp1 : p ≤ 1 := P.total ▸ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ s) (fun a _ _ => P.nonneg a)
  have hpc : (∑ a ∈ sᶜ, P.mass a) = 1 - p := by
    have h := Finset.sum_add_sum_compl s P.mass
    rw [P.total] at h
    exact eq_sub_of_add_eq (by simpa [p, add_comm] using h)
  have hsplit : P.entropy = -(∑ a ∈ s, P.mass a * Real.log (P.mass a)) -
      ∑ a ∈ sᶜ, P.mass a * Real.log (P.mass a) := by
    rw [entropy_eq, ← Finset.sum_add_sum_compl s]
    ring
  have hbound (t : Finset A) :
      -(∑ a ∈ t, P.mass a * Real.log (P.mass a)) ≤
        (∑ a ∈ t, P.mass a) * Real.log (t.card : ℝ) -
          (∑ a ∈ t, P.mass a) * Real.log (∑ a ∈ t, P.mass a) := by
    have h := logSum t P.mass (fun _ => 1) (fun a _ => P.nonneg a) (by simp) (by simp)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Real.log_one, sub_zero, mul_sub] at h
    linarith
  have hs' : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have he := hbound s
  change -(∑ a ∈ s, P.mass a * Real.log (P.mass a)) ≤
    p * Real.log (s.card : ℝ) - p * Real.log p at he
  have hcard : p * Real.log (s.card : ℝ) ≤ Real.log (s.card : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp1 (Real.log_nonneg hs')
  have hcomp := hbound sᶜ
  rw [hpc] at hcomp
  have hcomp_card :
      (1 - p) * Real.log (sᶜ.card : ℝ) ≤ (1 - p) * Real.log (Fintype.card A : ℝ) := by
    by_cases hc : sᶜ.Nonempty
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp1)
      exact Real.log_le_log (by exact_mod_cast hc.card_pos)
        (by exact_mod_cast Finset.card_le_univ sᶜ)
    · have hzero : sᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
      have hp' : 1 - p = 0 := by simpa [hzero] using hpc.symm
      simp [hp']
  have hbin := Real.binEntropy_le_log_two (p := p)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog] at hbin
  change P.entropy ≤ _ + _ + (1 - p) * _
  rw [hsplit]
  linarith

end FiniteLaw

namespace LawTree

theorem pathSum_flip_dist {n : ℕ} (T : LawTree BitPair n) (w : Word BitPair n) :
    pathSum (fun _ => flipIndicator) T w =
      (hammingDist (Prod.fst ∘ w) (Prod.snd ∘ w) : ℝ) := by
  classical
  induction n with
  | zero => simp [pathSum, hammingDist]
  | succ n ih =>
    simp only [pathSum, ih]
    have hdist : (hammingDist (Prod.fst ∘ w) (Prod.snd ∘ w) : ℝ) =
        flipIndicator (w 0) + (hammingDist (Prod.fst ∘ Fin.tail w) (Prod.snd ∘ Fin.tail w) : ℝ) := by
      simp only [hammingDist]
      simp_rw [Finset.card_filter, Nat.cast_sum, Fin.sum_univ_succ]
      simp [flipIndicator, Fin.tail, apply_ite]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : (w i.succ).1 = (w i.succ).2 <;> simp [h]
    rw [hdist]

theorem flip_concentration {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2))
    {n : ℕ} (T : LawTree Bool n) :
    (T.couple hb).law.mean (fun w =>
      ((hammingDist (Prod.fst ∘ w) (Prod.snd ∘ w) : ℝ) -
        b * ((n : ℝ) - 2 * pathSum (fun P _ => P.minority) T (Prod.fst ∘ w))) ^ 2) ≤ n := by
  let D := fun (P : FiniteLaw BitPair) a => flipIndicator a - P.mean flipIndicator
  have hmean (P : FiniteLaw BitPair) : P.mean (D P) = 0 := by
    simp [D, FiniteLaw.mean_sub, FiniteLaw.mean_const]
  have hv (P : FiniteLaw BitPair) : P.mean (fun a => (D P a) ^ 2) ≤ 1 :=
    P.centered_second_le_one flipIndicator flipIndicator_mem
  have h := ((T.couple hb).pathSum_zero_mean_and_second D hmean hv).2
  rw [mul_one] at h
  refine le_trans (le_of_eq ?_) h
  apply FiniteLaw.mean_congr
  intro w _
  have hLift := couple_pathSum_lift hb (fun P _ => b * (1 - 2 * P.minority))
    (fun P _ => P.mean flipIndicator) (fun P _ _ => bitCoupling_flip_mean hb P) T w
  simp only [D, pathSum_sub, pathSum_flip_dist, hLift, pathSum_mul_left, pathSum_const, mul_one]

end LawTree
end HarperStability

open Set

namespace HarperStability

noncomputable def biasMix (b p : ℝ) : ℝ := b + (1 - 2 * b) * p

noncomputable def entropySlope (p : ℝ) : ℝ := Real.log (1 - p) - Real.log p

private theorem mix_interior {b p : ℝ} (hb : b ∈ Ioo 0 (1 / 2))
    (hp : p ∈ Ioo 0 (1 / 2)) : biasMix b p ∈ Ioo 0 (1 / 2) := by
  have hb' : 0 < 1 - 2 * b := by linarith [hb.2]
  constructor
  · unfold biasMix
    exact add_pos hb.1 (mul_pos hb' hp.1)
  · unfold biasMix
    nlinarith [mul_pos hb' (sub_pos.mpr hp.2)]

private theorem mix_half (b : ℝ) : biasMix b (1 / 2) = 1 / 2 := by
  unfold biasMix
  ring

private theorem slope_pos {p : ℝ} (hp : p ∈ Ioo 0 (1 / 2)) : 0 < entropySlope p := by
  unfold entropySlope
  exact sub_pos.mpr (Real.strictMonoOn_log
    (show p ∈ Ioi (0 : ℝ) from hp.1)
    (show 1 - p ∈ Ioi (0 : ℝ) from by change 0 < 1 - p; linarith [hp.2])
    (by linarith [hp.2]))

private theorem slope_half : entropySlope (1 / 2) = 0 := by
  unfold entropySlope
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, sub_self]

private theorem slope_deriv {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt entropySlope (-1 / (p * (1 - p))) p := by
  have h₁ : 1 - p ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp.2)
  have h₂ : p ≠ 0 := ne_of_gt hp.1
  have hd := (((Real.hasDerivAt_log h₁).comp p
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))).sub (Real.hasDerivAt_log h₂))
  convert hd using 1
  all_goals first | rfl | (field_simp; ring)

private theorem slope_continuous {p q : ℝ} (hp : 0 < p) (hq : q < 1) :
    ContinuousOn entropySlope (Icc p q) := by
  intro x hx
  have hx' : x ∈ Ioo 0 1 := ⟨lt_of_lt_of_le hp hx.1, lt_of_le_of_lt hx.2 hq⟩
  exact (slope_deriv hx').continuousAt.continuousWithinAt

private theorem mix_deriv (b p : ℝ) : HasDerivAt (biasMix b) (1 - 2 * b) p := by
  unfold biasMix
  convert ((hasDerivAt_id p).const_mul (1 - 2 * b)).const_add b using 1 <;>
    first | rfl | ring

private theorem mixed_slope_deriv {b p : ℝ} (hb : b ∈ Ioo 0 (1 / 2))
    (hp : p ∈ Ioo 0 (1 / 2)) :
    HasDerivAt (fun x => entropySlope (biasMix b x))
      (-(1 - 2 * b) / (biasMix b p * (1 - biasMix b p))) p := by
  have hq := mix_interior hb hp
  convert (slope_deriv (p := biasMix b p) ⟨hq.1, by linarith [hq.2]⟩).comp p (mix_deriv b p)
    using 1 <;> first | rfl | ring

private theorem mix_continuous (b : ℝ) : Continuous (biasMix b) :=
  continuous_iff_continuousAt.mpr fun p => (mix_deriv b p).continuousAt

private theorem product_mix (b p : ℝ) :
    biasMix b p * (1 - biasMix b p) =
      b * (1 - b) + (1 - 2 * b) ^ 2 * (p * (1 - p)) := by
  unfold biasMix
  ring

private theorem variance_ratio_strict {b x y : ℝ} (hb : b ∈ Ioo 0 (1 / 2))
    (hx : x ∈ Ioo 0 (1 / 2)) (hy : y ∈ Ioo 0 (1 / 2)) (hxy : x < y) :
    (1 - 2 * b) * (x * (1 - x)) / (biasMix b x * (1 - biasMix b x)) <
      (1 - 2 * b) * (y * (1 - y)) / (biasMix b y * (1 - biasMix b y)) := by
  have h₁ := mix_interior hb hx
  have h₂ := mix_interior hb hy
  have hxden : 0 < biasMix b x * (1 - biasMix b x) :=
    mul_pos h₁.1 (by linarith [h₁.2])
  have hyden : 0 < biasMix b y * (1 - biasMix b y) :=
    mul_pos h₂.1 (by linarith [h₂.2])
  apply (div_lt_div_iff₀ hxden hyden).mpr
  rw [product_mix b x, product_mix b y]
  have hab : 0 < (1 - 2 * b) * (b * (1 - b)) :=
    mul_pos (by linarith [hb.2]) (mul_pos hb.1 (by linarith [hb.2]))
  have hinc : 0 < y * (1 - y) - x * (1 - x) := by
    nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < 1 - x - y by linarith [hx.2, hy.2])]
  nlinarith [mul_pos hab hinc]

/-- The log-odds ratio is strictly increasing on the smaller half of the unit interval. -/
theorem slope_ratio_strictMono {b : ℝ} (hb : b ∈ Ioo 0 (1 / 2)) :
    StrictMonoOn (fun p => entropySlope (biasMix b p) / entropySlope p)
      (Ioo 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx
    have hxb := mix_interior hb hx
    exact ((mixed_slope_deriv hb hx).div
      (slope_deriv (p := x) ⟨hx.1, by linarith [hx.2]⟩)
        (ne_of_gt (slope_pos hx))).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioo] at hp
    have hq := mix_interior hb hp
    have hden : 0 < biasMix b p * (1 - biasMix b p) :=
      mul_pos hq.1 (by linarith [hq.2])
    have hpden : 0 < p * (1 - p) := mul_pos hp.1 (by linarith [hp.2])
    have hs := slope_pos hp
    have hmc : ContinuousOn (fun x => entropySlope (biasMix b x)) (Icc p (1 / 2)) := by
      apply (slope_continuous (p := biasMix b p) (q := 1 / 2) hq.1 (by norm_num)).comp
        (mix_continuous b).continuousOn
      intro x hx
      have hb' : 0 ≤ 1 - 2 * b := by linarith [hb.2]
      have hu : biasMix b x ≤ biasMix b (1 / 2) := by
        unfold biasMix
        exact add_le_add_right (mul_le_mul_of_nonneg_left hx.2 hb') _
      exact ⟨by unfold biasMix; exact add_le_add_right (mul_le_mul_of_nonneg_left hx.1 hb') _,
        (mix_half b) ▸ hu⟩
    obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hp.2 hmc
      (fun x hx => mixed_slope_deriv hb ⟨hp.1.trans hx.1, hx.2⟩) _ _
      (slope_continuous hp.1 (by norm_num))
      (fun x hx => slope_deriv ⟨hp.1.trans hx.1, by linarith [hx.2]⟩)
    rw [mix_half, slope_half, zero_sub, zero_sub] at heq
    have hc' : c ∈ Ioo 0 (1 / 2) := ⟨hp.1.trans hc.1, hc.2⟩
    have hcb := mix_interior hb hc'
    have hcden : 0 < c * (1 - c) := mul_pos hc'.1 (by linarith [hc'.2])
    have hcbden : 0 < biasMix b c * (1 - biasMix b c) :=
      mul_pos hcb.1 (by linarith [hcb.2])
    have hratio :
        entropySlope (biasMix b p) / entropySlope p =
          (1 - 2 * b) * (c * (1 - c)) / (biasMix b c * (1 - biasMix b c)) := by
      apply (div_eq_div_iff (ne_of_gt hs) (ne_of_gt hcbden)).mpr
      field_simp [ne_of_gt hcden, ne_of_gt hcbden] at heq
      have heq' := (div_eq_div_iff (ne_of_gt hcbden) (ne_of_gt hcden)).mp heq
      linear_combination -heq'
    have hlt := variance_ratio_strict hb hp hc' hc.1
    rw [← hratio] at hlt
    have hder := ((mixed_slope_deriv hb hp).div
      (slope_deriv (p := p) ⟨hp.1, by linarith [hp.2]⟩) (ne_of_gt hs)).deriv
    change 0 < deriv ((fun x => entropySlope (biasMix b x)) / entropySlope) p
    rw [hder]
    apply div_pos _ (sq_pos_of_pos hs)
    have hcross := (div_lt_div_iff₀ hden hs).mp hlt
    have hscaled : (1 - 2 * b) * entropySlope p / (biasMix b p * (1 - biasMix b p)) <
        entropySlope (biasMix b p) / (p * (1 - p)) :=
      (div_lt_div_iff₀ hden hpden).mpr (by linear_combination hcross)
    convert sub_pos.mpr hscaled using 1 <;> first | rfl | ring

private theorem entropy_deriv {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt Real.binEntropy (entropySlope p) p := by
  exact Real.hasDerivAt_binEntropy (ne_of_gt hp.1) (ne_of_lt hp.2)

/-- Strict convexity in the entropy parameter, expressed through three secant points. -/
theorem mixed_entropy_secant_lt {b x y z : ℝ}
    (hb : b ∈ Ioo 0 (1 / 2)) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1 / 2) :
    (Real.binEntropy (biasMix b y) - Real.binEntropy (biasMix b x)) /
        (Real.binEntropy y - Real.binEntropy x) <
      (Real.binEntropy (biasMix b z) - Real.binEntropy (biasMix b y)) /
        (Real.binEntropy z - Real.binEntropy y) := by
  have hmix : ∀ p ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun t => Real.binEntropy (biasMix b t))
        ((1 - 2 * b) * entropySlope (biasMix b p)) p := by
    intro p hp
    have hq := mix_interior hb hp
    convert (entropy_deriv (p := biasMix b p) ⟨hq.1, by linarith [hq.2]⟩).comp p (mix_deriv b p)
      using 1 <;> first | rfl | ring
  have hent : ∀ p ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt Real.binEntropy (entropySlope p) p :=
    fun p hp => entropy_deriv ⟨hp.1, by linarith [hp.2]⟩
  have hcont := Real.binEntropy_continuous.comp (mix_continuous b)
  obtain ⟨c, hc, hcEq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hxy
    hcont.continuousOn
    (fun p hp => hmix p ⟨lt_of_le_of_lt hx hp.1, by linarith [hp.2, hz]⟩) _ _
    Real.binEntropy_continuous.continuousOn
    (fun p hp => hent p ⟨lt_of_le_of_lt hx hp.1, by linarith [hp.2, hz]⟩)
  obtain ⟨d, hd, hdEq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hyz
    hcont.continuousOn
    (fun p hp => hmix p ⟨by linarith [hp.1], hp.2.trans_le hz⟩) _ _
    Real.binEntropy_continuous.continuousOn
    (fun p hp => hent p ⟨by linarith [hp.1], hp.2.trans_le hz⟩)
  have hc' : c ∈ Ioo 0 (1 / 2) := ⟨lt_of_le_of_lt hx hc.1, by linarith [hc.2, hz]⟩
  have hd' : d ∈ Ioo 0 (1 / 2) := ⟨by linarith [hd.1], hd.2.trans_le hz⟩
  have hx' : x ∈ Icc 0 (2⁻¹ : ℝ) := ⟨hx, by linarith⟩
  have hy' : y ∈ Icc 0 (2⁻¹ : ℝ) := ⟨by linarith, by linarith⟩
  have hz' : z ∈ Icc 0 (2⁻¹ : ℝ) := ⟨by linarith, by linarith⟩
  have hleft :
      (Real.binEntropy (biasMix b y) - Real.binEntropy (biasMix b x)) /
        (Real.binEntropy y - Real.binEntropy x) =
        (1 - 2 * b) * entropySlope (biasMix b c) / entropySlope c := by
    apply (div_eq_div_iff
      (ne_of_gt (sub_pos.mpr (Real.binEntropy_strictMonoOn hx' hy' hxy)))
      (ne_of_gt (slope_pos hc'))).mpr
    dsimp only [Function.comp_apply] at hcEq
    linear_combination -hcEq
  have hright :
      (Real.binEntropy (biasMix b z) - Real.binEntropy (biasMix b y)) /
        (Real.binEntropy z - Real.binEntropy y) =
        (1 - 2 * b) * entropySlope (biasMix b d) / entropySlope d := by
    apply (div_eq_div_iff
      (ne_of_gt (sub_pos.mpr (Real.binEntropy_strictMonoOn hy' hz' hyz)))
      (ne_of_gt (slope_pos hd'))).mpr
    dsimp only [Function.comp_apply] at hdEq
    linear_combination -hdEq
  rw [hleft, hright, mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_left (slope_ratio_strictMono hb hc' hd' (hc.2.trans hd.1))
    (by linarith [hb.2])

/-- Binary entropy has a unique inverse in the smaller half of the unit interval. -/
noncomputable def inverseEntropy (x : ℝ) : ℝ :=
  Function.invFunOn Real.binEntropy (Icc 0 (2⁻¹ : ℝ)) x

theorem inverseEntropy_spec {x : ℝ} (hx : x ∈ Icc 0 (Real.log 2)) :
    inverseEntropy x ∈ Icc 0 (2⁻¹ : ℝ) ∧ Real.binEntropy (inverseEntropy x) = x := by
  have himage : x ∈ Real.binEntropy '' Icc 0 (2⁻¹ : ℝ) := by
    apply intermediate_value_Icc (by norm_num) Real.binEntropy_continuous.continuousOn
    simpa only [Real.binEntropy_zero, Real.binEntropy_two_inv] using hx
  exact Function.invFunOn_pos himage

private theorem inverseEntropy_strictMono :
    StrictMonoOn inverseEntropy (Icc 0 (Real.log 2)) := by
  intro x hx y hy hxy
  have hx' := inverseEntropy_spec hx
  have hy' := inverseEntropy_spec hy
  by_contra! h
  have h' := Real.binEntropy_strictMonoOn.monotoneOn hy'.1 hx'.1 h
  rw [hx'.2, hy'.2] at h'
  exact (not_le.mpr hxy) h'

noncomputable def mixedEntropy (b x : ℝ) : ℝ :=
  Real.binEntropy (biasMix b (inverseEntropy x))

/-- Strict form of the binary entropy inequality for a nontrivial mixing parameter. -/
theorem mixedEntropy_strictConvex {b : ℝ} (hb : b ∈ Ioo 0 (1 / 2)) :
    StrictConvexOn ℝ (Icc 0 (Real.log 2)) (mixedEntropy b) := by
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Icc _ _)
  intro x y z hx hz hxy hyz
  have hy : y ∈ Icc 0 (Real.log 2) := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
  have ⟨hx', hxx⟩ := inverseEntropy_spec hx
  have ⟨_, hyy⟩ := inverseEntropy_spec hy
  have ⟨hz', hzz⟩ := inverseEntropy_spec hz
  have h := mixed_entropy_secant_lt hb hx'.1
    (inverseEntropy_strictMono hx hy hxy) (inverseEntropy_strictMono hy hz hyz)
    (show inverseEntropy z ≤ 1 / 2 by simpa only [one_div] using hz'.2)
  simpa only [hxx, hyy, hzz, mixedEntropy] using h

/-- The Jensen gap bounds the average midpoint gap of two independent samples. -/
theorem midpoint_jensen_gap {Ω : Type*} [Fintype Ω]
    (p X : Ω → ℝ) {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hX : ∀ i, X i ∈ s) :
    (∑ ij : Ω × Ω, (p ij.1 * p ij.2) *
        ((f (X ij.1) + f (X ij.2)) / 2 - f ((X ij.1 + X ij.2) / 2))) ≤
      (∑ i, p i * f (X i)) - f (∑ i, p i * X i) := by
  classical
  let w : Ω × Ω → ℝ := fun ij => p ij.1 * p ij.2
  let mid : Ω × Ω → ℝ := fun ij => (X ij.1 + X ij.2) / 2
  have hleft (g : Ω → ℝ) : (∑ ij : Ω × Ω, w ij * g ij.1) = ∑ i, p i * g i := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ j, w (i, j) * g i) = ∑ j, p j * (p i * g i) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [w]
        ring
      _ = p i * g i := by rw [← Finset.sum_mul, hp₁, one_mul]
  have hright (g : Ω → ℝ) : (∑ ij : Ω × Ω, w ij * g ij.2) = ∑ i, p i * g i := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [w, mul_assoc, ← Finset.sum_mul, hp₁, one_mul]
  have hsum : ∑ ij, w ij = 1 := by
    simpa only [mul_one, hp₁] using hleft (fun _ => 1)
  have havg (g : Ω → ℝ) :
      (∑ ij : Ω × Ω, w ij * ((g ij.1 + g ij.2) / 2)) = ∑ i, p i * g i := by
    simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib, hleft, hright]
    ring
  have hmid (ij : Ω × Ω) : mid ij ∈ s := by
    have h := hf.1 (hX ij.1) (hX ij.2)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hid : mid ij = (1 / 2 : ℝ) • X ij.1 + (1 / 2 : ℝ) • X ij.2 := by
      simp [mid, smul_eq_mul]
      ring
    rwa [hid]
  have hJ := hf.map_sum_le (t := Finset.univ) (w := w) (p := mid)
    (fun ij _ => mul_nonneg (hp ij.1) (hp ij.2)) hsum (fun ij _ => hmid ij)
  simp only [smul_eq_mul] at hJ
  change f (∑ ij : Ω × Ω, w ij * ((X ij.1 + X ij.2) / 2)) ≤ _ at hJ
  rw [havg X] at hJ
  change (∑ ij : Ω × Ω, w ij *
    ((f (X ij.1) + f (X ij.2)) / 2 - f (mid ij))) ≤ _
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [havg (fun i => f (X i))]
  linarith





end HarperStability

open Set
open scoped BigOperators

namespace HarperStability
namespace LawTree

variable {A : Type*} [Fintype A]

/-- The local law encountered at step i on the path of a given word. -/
noncomputable def nodeLaw : {n : ℕ} → LawTree A n → Word A n → Fin n → FiniteLaw A
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, T, w, i => Fin.cases T.1 (fun j => nodeLaw (T.2 (w 0)) (Fin.tail w) j) i

theorem pathSum_eq_sum (f : FiniteLaw A → A → ℝ)
    {n : ℕ} (T : LawTree A n) (w : Word A n) :
    pathSum f T w = ∑ i, f (nodeLaw T w i) (w i) := by
  induction n with
  | zero => simp [pathSum]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change f T.1 (w 0) + pathSum f (T.2 (w 0)) (Fin.tail w) =
      f T.1 (w 0) + ∑ i : Fin n, f (nodeLaw (T.2 (w 0)) (Fin.tail w) i) (Fin.tail w i)
    rw [ih]

theorem mean_conditionalEntropy {n : ℕ} (T : LawTree A n) :
    T.law.mean (pathSum (fun P _ => P.entropy) T) = T.law.entropy := by
  induction n with
  | zero =>
    simp only [pathSum, law, FiniteLaw.mean_const, FiniteLaw.entropy, FiniteLaw.point_mean]
    classical
    simp [FiniteLaw.point]
  | succ n ih =>
    rcases T with ⟨P, Q⟩
    simp only [law, FiniteLaw.joinWord_mean, pathSum_cons, FiniteLaw.mean_add,
      FiniteLaw.mean_const, ih, FiniteLaw.joinWord_entropy]

/-- The distribution obtained by drawing a path and then choosing one of its
steps uniformly. Its local entropies average to the entropy per letter. -/
noncomputable def nodeSample {n : ℕ} (T : LawTree A n) (hn : 0 < n) :
    FiniteLaw (Word A n × Fin n) :=
  ⟨fun wi => T.law.mass wi.1 / n, fun wi => div_nonneg (T.law.nonneg wi.1) (by positivity),
    by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hn', FiniteLaw.total]⟩

theorem nodeSample_mean {n : ℕ} (T : LawTree A n) (hn : 0 < n)
    (f : FiniteLaw A → A → ℝ) :
    (T.nodeSample hn).mean (fun wi => f (T.nodeLaw wi.1 wi.2) (wi.1 wi.2)) =
      T.law.mean (pathSum f T) / n := by
  simp only [FiniteLaw.mean, nodeSample, Fintype.sum_prod_type, Finset.sum_div,
    pathSum_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem binaryEntropy_mem {p : ℝ} (hp : p ∈ Icc 0 (1 / 2)) :
    Real.binEntropy p ∈ Icc 0 (Real.log 2) :=
  ⟨Real.binEntropy_nonneg hp.1 (hp.2.trans (by norm_num)), Real.binEntropy_le_log_two⟩

theorem entropy_per_letter_mem {n : ℕ} (T : LawTree Bool n) (hn : 0 < n) :
    T.law.entropy / (n : ℝ) ∈ Icc 0 (Real.log 2) := by
  rw [← mean_conditionalEntropy, ← nodeSample_mean T hn]
  constructor
  · rw [← (T.nodeSample hn).mean_const 0]
    exact (T.nodeSample hn).mean_mono fun wi => by
      rw [FiniteLaw.minority_entropy]
      exact (binaryEntropy_mem ((T.nodeLaw wi.1 wi.2).minority_mem)).1
  · rw [← (T.nodeSample hn).mean_const (Real.log 2)]
    exact (T.nodeSample hn).mean_mono fun _ => by
      rw [FiniteLaw.minority_entropy]
      exact Real.binEntropy_le_log_two

theorem inverseEntropy_binEntropy {p : ℝ} (hp : p ∈ Icc 0 (1 / 2)) :
    inverseEntropy (Real.binEntropy p) = p := by
  have h := inverseEntropy_spec (binaryEntropy_mem hp)
  exact Real.binEntropy_strictMonoOn.injOn h.1 (by simpa only [one_div] using hp) h.2

theorem path_mean_minority_ge {n : ℕ} (T : LawTree Bool n) (hn : 0 < n) (x : Word Bool n) :
    inverseEntropy (pathSum (fun P _ => Real.binEntropy P.minority) T x / (n : ℝ)) ≤
      pathSum (fun P _ => P.minority) T x / (n : ℝ) := by
  let w : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  let p := fun i => (T.nodeLaw x i).minority
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : (∑ i, w i) = 1 := by simp [w, nsmul_eq_mul, hnR.ne']
  have hI (i : Fin n) : p i ∈ Icc 0 (1 / 2) := (T.nodeLaw x i).minority_mem
  have hl (i : Fin n) : 0 ≤ w i := inv_nonneg.mpr hnR.le
  have hw_le (f : Fin n → ℝ) {l r : ℝ} (hf : ∀ i, f i ∈ Icc l r) :
      (∑ i, w i * f i) ∈ Icc l r := by
    constructor
    · calc
        l = ∑ i, w i * l := by rw [← Finset.sum_mul, hw, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).1 (hl i)
    · calc
        _ ≤ ∑ i, w i * r := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (hl i)
        _ = r := by rw [← Finset.sum_mul, hw, one_mul]
  have hp := hw_le p hI
  have he := hw_le (Real.binEntropy ∘ p) fun i => binaryEntropy_mem (hI i)
  have hj := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := Finset.univ)
    (fun i _ => hl i) hw (fun i _ => ⟨(hI i).1, (hI i).2.trans (by norm_num)⟩)
  have he' := inverseEntropy_spec he
  have hple : inverseEntropy (∑ i, w i * Real.binEntropy (p i)) ≤ ∑ i, w i * p i := by
    by_contra! h
    have hc := Real.binEntropy_strictMonoOn
      (show (∑ i, w i * p i) ∈ Icc 0 (2 : ℝ)⁻¹ by simpa only [one_div] using hp) he'.1 h
    rw [he'.2] at hc
    exact (not_lt_of_ge hj) hc
  simpa only [p, w, ← Finset.mul_sum, div_eq_inv_mul, pathSum_eq_sum] using hple

theorem mixed_entropy_jensen {b : ℝ} (hb : b ∈ Ioo 0 (1 / 2))
    {n : ℕ} (T : LawTree Bool n) (hn : 0 < n) :
    mixedEntropy b (T.law.entropy / (n : ℝ)) ≤
      T.law.mean (pathSum (fun P _ => Real.binEntropy (biasMix b P.minority)) T) / n := by
  let P := T.nodeSample hn
  let e := fun wi : Word Bool n × Fin n => (T.nodeLaw wi.1 wi.2).entropy
  have he (wi) : e wi ∈ Icc 0 (Real.log 2) := by
    change (T.nodeLaw wi.1 wi.2).entropy ∈ _
    rw [FiniteLaw.minority_entropy]
    exact binaryEntropy_mem ((T.nodeLaw wi.1 wi.2).minority_mem)
  have h := (mixedEntropy_strictConvex hb).convexOn.map_sum_le
    (t := Finset.univ) (fun wi _ => P.nonneg wi) P.total (fun wi _ => he wi)
  change mixedEntropy b (P.mean e) ≤ P.mean (mixedEntropy b ∘ e) at h
  have hc : P.mean e = T.law.entropy / (n : ℝ) := by
    change (T.nodeSample hn).mean (fun wi => (T.nodeLaw wi.1 wi.2).entropy) = _
    rw [nodeSample_mean T hn (fun P _ => P.entropy), mean_conditionalEntropy]
  rw [hc] at h
  refine le_trans h (le_of_eq ?_)
  rw [← nodeSample_mean T hn (fun Q _ => Real.binEntropy (biasMix b Q.minority))]
  apply P.mean_congr
  intro wi _
  change mixedEntropy b (T.nodeLaw wi.1 wi.2).entropy =
    Real.binEntropy (biasMix b (T.nodeLaw wi.1 wi.2).minority)
  rw [FiniteLaw.minority_entropy, mixedEntropy, inverseEntropy_binEntropy
    (T.nodeLaw wi.1 wi.2).minority_mem]

end LawTree
end HarperStability

open scoped BigOperators

namespace HarperStability.FiniteLaw

variable {A : Type*} [Fintype A]

/-- The uniform law supported on a nonempty finite set. -/
noncomputable def uniformSet {s : Finset A} (hs : s.Nonempty) : FiniteLaw A := by
  classical
  refine ⟨fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0, ?_, ?_⟩
  · intro a
    split <;> positivity
  · have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_inv_cancel₀ hc]

theorem uniformSet_mass {s : Finset A} (hs : s.Nonempty) (a : A) :
    (uniformSet hs).mass a = (by classical exact if a ∈ s then (s.card : ℝ)⁻¹ else 0) := by
  classical
  rfl

theorem uniformSet_mass_pos {s : Finset A} (hs : s.Nonempty) (a : A) :
    0 < (uniformSet hs).mass a ↔ a ∈ s := by
  classical
  rw [uniformSet_mass]
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  by_cases ha : a ∈ s <;> simp [ha, hc]

theorem uniformSet_surprise {s : Finset A} (hs : s.Nonempty) {a : A}
    (ha : 0 < (uniformSet hs).mass a) :
    -Real.log ((uniformSet hs).mass a) = Real.log (s.card : ℝ) := by
  classical
  rw [uniformSet_mass, if_pos ((uniformSet_mass_pos hs a).mp ha), Real.log_inv, neg_neg]

theorem uniformSet_entropy {s : Finset A} (hs : s.Nonempty) :
    (uniformSet hs).entropy = Real.log (s.card : ℝ) := by
  rw [entropy, ← (uniformSet hs).mean_const (Real.log (s.card : ℝ))]
  exact (uniformSet hs).mean_congr fun _ h => uniformSet_surprise hs h

theorem uniformSet_event {s : Finset A} (hs : s.Nonempty) (t : Finset A) :
    (∑ a ∈ t, (uniformSet hs).mass a) =
      (by classical exact ((t ∩ s).card : ℝ) / s.card) := by
  classical
  have h : (∑ a ∈ t, (uniformSet hs).mass a) =
      ∑ _a ∈ t.filter (· ∈ s), (s.card : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ s <;> simp [uniformSet_mass, ha]
  rw [h]
  simp [Finset.filter_mem_eq_inter, nsmul_eq_mul, div_eq_mul_inv]

end HarperStability.FiniteLaw

open Filter
open scoped Asymptotics

namespace OMA.S_mo_391380

theorem mem_hammingBall_iff {n : ℕ} {x y : Cube n} {r : ℕ} :
    y ∈ hammingBall x r ↔ hammingDist x y ≤ r := by
  simp [hammingBall]

theorem mem_neighborhood_iff {n : ℕ} {S : Finset (Cube n)} {y : Cube n} {r : ℕ} :
    y ∈ neighborhood S r ↔ ∃ x ∈ S, hammingDist x y ≤ r := by
  simp [neighborhood, mem_hammingBall_iff]

theorem subset_neighborhood {n : ℕ} (S : Finset (Cube n)) (r : ℕ) :
    S ⊆ neighborhood S r := by
  intro x hx
  exact mem_neighborhood_iff.mpr ⟨x, hx, by simp⟩

theorem neighborhood_subset_ball {n : ℕ} {x : Cube n} {R r : ℕ}
    {T : Finset (Cube n)} (hT : T ⊆ hammingBall x R) :
    neighborhood T r ⊆ hammingBall x (R + r) := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := mem_neighborhood_iff.mp hz
  have hxy := mem_hammingBall_iff.mp (hT hy)
  exact mem_hammingBall_iff.mpr <|
    (hammingDist_triangle x y z).trans (Nat.add_le_add hxy hyz)

theorem minimumNeighborhood_le_ball {n k R r : ℕ} {x : Cube n}
    (hk : k ≤ (hammingBall x R).card) :
    minimumNeighborhood n k r ≤ (hammingBall x (R + r)).card := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hk
  apply le_trans _ (Finset.card_le_card (neighborhood_subset_ball (r := r) hT))
  exact Nat.sInf_le ⟨T, hcard, rfl⟩

theorem minimumBallRadius_spec {n k : ℕ} (hk : k ≤ Fintype.card (Cube n)) :
    k ≤ (hammingBall (fun _ : Fin n => false) (minimumBallRadius n k)).card := by
  change minimumBallRadius n k ∈ {r : ℕ | k ≤ (hammingBall (fun _ : Fin n => false) r).card}
  apply Nat.sInf_mem
  refine ⟨n, ?_⟩
  have hball : hammingBall (fun _ : Fin n => false) n = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    apply mem_hammingBall_iff.mpr
    unfold hammingDist
    simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => false ≠ y i)
  change k ≤ (hammingBall (fun _ : Fin n => false) n).card
  simpa only [hball, Finset.card_univ] using hk

/-- A single natural budget bounds both the number of centers and the excess radius. -/
def CoverAt {n : ℕ} (S : Finset (Cube n)) (b : ℕ) : Prop :=
  ∃ C : Finset (Cube n), C.card ≤ 2 ^ b ∧
    99 * S.card ≤
      100 * (S ∩ neighborhood C (minimumBallRadius n S.card + b)).card

/-- Given the observed bits on J, keep those bits and predict every other bit. -/
def modalCenter {n : ℕ} (J : Finset (Fin n)) (predict : (J → Bool) → Cube n)
    (z : J → Bool) : Cube n :=
  fun i => if hi : i ∈ J then z ⟨i, hi⟩ else predict z i

theorem coverAt_of_modalCenters {n b : ℕ} (S : Finset (Cube n)) (J : Finset (Fin n))
    (predict : (J → Bool) → Cube n) (hJ : J.card ≤ b)
    (hgood : 99 * S.card ≤ 100 * (S.filter fun x =>
      hammingDist (modalCenter J predict (fun i => x i)) x ≤
        minimumBallRadius n S.card + b).card) :
    CoverAt S b := by
  classical
  let C : Finset (Cube n) := Finset.univ.image (modalCenter J predict)
  refine ⟨C, ?_, ?_⟩
  · have hcard : C.card ≤ Fintype.card (J → Bool) :=
      Finset.card_image_le.trans_eq Finset.card_univ
    have hbound : 2 ^ J.card ≤ 2 ^ b := by
      gcongr
      decide
    exact hcard.trans (by simpa [Fintype.card_fun] using hbound)
  · apply hgood.trans (Nat.mul_le_mul_left 100 (Finset.card_le_card ?_))
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_inter.mpr ⟨hx'.1, mem_neighborhood_iff.mpr
      ⟨modalCenter J predict (fun i => x i), Finset.mem_image.mpr
        ⟨(fun i => x i), Finset.mem_univ _, rfl⟩, hx'.2⟩⟩

theorem coverAt_card {n : ℕ} (S : Finset (Cube n)) : CoverAt S S.card := by
  have hpow : ∀ d : ℕ, d < 2 ^ d := by
    intro d
    induction d with
    | zero => decide
    | succ d ih => rw [pow_succ]; omega
  refine ⟨S, (hpow S.card).le, ?_⟩
  rw [Finset.inter_eq_left.mpr (subset_neighborhood S _)]
  omega

noncomputable def coverBudget {n : ℕ} (S : Finset (Cube n)) : ℕ := by
  classical
  exact Nat.find ⟨S.card, coverAt_card S⟩

theorem coverBudget_spec {n : ℕ} (S : Finset (Cube n)) : CoverAt S (coverBudget S) := by
  classical
  exact Nat.find_spec ⟨S.card, coverAt_card S⟩

theorem coverBudget_le {n b : ℕ} {S : Finset (Cube n)} (h : CoverAt S b) :
    coverBudget S ≤ b := by
  classical
  exact Nat.find_min' ⟨S.card, coverAt_card S⟩ h

/-- Eventual covers for each fixed fractional budget give the simultaneous little-o witnesses. -/
theorem coverAsymptotic {S : (n : ℕ) → Finset (Cube n)}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop,
      ∃ b : ℕ, (b : ℝ) ≤ ε * (n : ℝ) ∧ CoverAt (S n) b) :
    ∃ (centers : (n : ℕ) → Finset (Cube n)) (exponent radiusSlack : ℕ → ℕ),
      ((fun n => (exponent n : ℝ)) =o[atTop] (fun n => (n : ℝ))) ∧
      ((fun n => (radiusSlack n : ℝ)) =o[atTop] (fun n => (n : ℝ))) ∧
      ∀ᶠ n in atTop,
        (centers n).card ≤ 2 ^ exponent n ∧
        99 * (S n).card ≤
          100 * ((S n) ∩ neighborhood (centers n)
            (minimumBallRadius n (S n).card + radiusSlack n)).card := by
  classical
  choose C hcard hinter using fun n => coverBudget_spec (S n)
  have ho : ((fun n => (coverBudget (S n) : ℝ)) =o[atTop] (fun n => (n : ℝ))) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    filter_upwards [h ε hε] with n hn
    obtain ⟨b, hb, hcover⟩ := hn
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (coverBudget (S n))),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact (Nat.cast_le.mpr (coverBudget_le hcover)).trans hb
  exact ⟨C, _, _, ho, ho, Eventually.of_forall fun n => ⟨hcard n, hinter n⟩⟩






end OMA.S_mo_391380

open scoped BigOperators

namespace HarperStability

open OMA.S_mo_391380

theorem FiniteLaw.mean_indicator {A : Type*} [Fintype A] [DecidableEq A]
    (P : FiniteLaw A) (s : Finset A) :
    P.mean (fun a => if a ∈ s then 1 else 0) =
      ∑ a ∈ s, P.mass a := by
  classical
  simp only [FiniteLaw.mean, mul_ite, mul_one, mul_zero]
  have h := Finset.sum_filter (s := Finset.univ) (p := (· ∈ s)) (f := P.mass)
  simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using h.symm

theorem LawTree.couple_first_law {b : ℝ} (hb : b ∈ Set.Icc 0 (1 / 2))
    {n : ℕ} (T : LawTree Bool n) :
    ((T.couple hb).law.map (fun w => Prod.fst ∘ w)) = T.law := by
  classical
  apply FiniteLaw.ext_mass
  intro x
  let f : Word Bool n → ℝ := fun y => if y = x then 1 else 0
  have h := T.couple_first_mean hb f
  change ((T.couple hb).law.mean (f ∘ (fun w => Prod.fst ∘ w))) = _ at h
  rw [← FiniteLaw.map_mean] at h
  simpa [f, FiniteLaw.mean, mul_ite] using h

theorem LawTree.path_entropy_fraction_mem {n : ℕ} (hn : 0 < n)
    (T : LawTree Bool n) (x : Word Bool n) :
    (pathSum (fun P _ => Real.binEntropy P.minority) T x / (n : ℝ)) ∈
      Set.Icc 0 (Real.log 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [pathSum_eq_sum]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => Real.binEntropy_nonneg
      ((T.nodeLaw x i).minority_mem).1
      (((T.nodeLaw x i).minority_mem).2.trans (by norm_num))) hnR.le
  · apply (div_le_iff₀ hnR).mpr
    calc
      _ ≤ ∑ _i : Fin n, Real.log 2 :=
        Finset.sum_le_sum fun _ _ => Real.binEntropy_le_log_two
      _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem LawTree.uniform_surprise_concentration {n : ℕ} {S : Finset (Cube n)} (hs : S.Nonempty) :
    let P := FiniteLaw.uniformSet hs
    let T := ofLaw P
    T.law.mean (fun x => (Real.log (S.card : ℝ) -
      pathSum (fun Q _ => Real.binEntropy Q.minority) T x) ^ 2) ≤ (n : ℝ) * 8 := by
  dsimp only
  let P := FiniteLaw.uniformSet hs
  let T := ofLaw P
  refine (le_of_eq ?_).trans T.surprise_concentration
  apply T.law.mean_congr
  intro x hx
  have hP : T.law = P := law_ofLaw P
  have hx' : 0 < P.mass x := by rwa [← hP]
  rw [hP, FiniteLaw.uniformSet_surprise hs hx']

/-- When the concentration bounds keep almost all of a coupled law inside
the neighborhood, the neighborhood log-cardinality bounds the average
mixed conditional entropy up to the explicit exceptional mass term. -/
theorem neighborhood_entropy_bound {n r : ℕ} (hn : 0 < n)
    {S : Finset (Cube n)} (hs : S.Nonempty) {a b d e : ℝ}
    (hb : b ∈ Set.Icc 0 (1 / 2)) (hd : 0 < d) (he : 0 < e)
    (h_inv : ∀ t ∈ Set.Icc 0 (Real.log 2),
      |t - Real.log (S.card : ℝ) / n| ≤ d → a - e ≤ inverseEntropy t)
    (hr : (n : ℝ) * (b * (1 - 2 * (a - e)) + e) ≤ r) :
    let T := LawTree.ofLaw (FiniteLaw.uniformSet hs)
    let G := neighborhood S r
    T.law.mean (LawTree.pathSum (fun Q _ => Real.binEntropy (biasMix b Q.minority)) T) ≤
      Real.log (G.card : ℝ) + Real.log 2 +
        ((n : ℝ) * 8 / ((n : ℝ) * d) ^ 2 + n / ((n : ℝ) * e) ^ 2) *
          Real.log (Fintype.card (Cube n) : ℝ) := by
  classical
  dsimp only
  let P := FiniteLaw.uniformSet hs
  let T := LawTree.ofLaw P
  let L := (T.couple hb).law
  let x : Word BitPair n → Cube n := fun w => Prod.fst ∘ w
  let y : Word BitPair n → Cube n := fun w => Prod.snd ∘ w
  let G := neighborhood S r
  let u := fun w =>
    Real.log (S.card : ℝ) - LawTree.pathSum (fun Q _ => Real.binEntropy Q.minority) T (x w)
  let v := fun w => (hammingDist (x w) (y w) : ℝ) -
    b * ((n : ℝ) - 2 * LawTree.pathSum (fun Q _ => Q.minority) T (x w))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : L.map x = P := (T.couple_first_law hb).trans (LawTree.law_ofLaw P)
  have hxs (w) (hw : 0 < L.mass w) : x w ∈ S := by
    apply (FiniteLaw.uniformSet_mass_pos hs _).mp
    change 0 < P.mass (x w)
    rw [← hP, FiniteLaw.map_mass]
    let F : Word BitPair n → ℝ := fun w' =>
      @ite ℝ (x w' = x w) (Classical.propDecidable _) (L.mass w') 0
    change 0 < ∑ w', F w'
    have hle := Finset.single_le_sum (f := F) (s := Finset.univ)
      (fun w' _ => by unfold F; split <;> first | exact L.nonneg w' | positivity) (Finset.mem_univ w)
    have heq : F w = L.mass w := by unfold F; exact if_pos rfl
    rw [heq] at hle
    exact hw.trans_le hle
  have hdiv : ∀ z {c : ℝ}, 0 < c → c < |z| → 1 ≤ z ^ 2 / c ^ 2 := by
    intro z c hc hz
    apply (le_div_iff₀ (sq_pos_of_pos hc)).2
    rw [one_mul, ← sq_abs z]
    gcongr
  have hpoint (w) (hw : 0 < L.mass w) :
      (if y w ∈ G then 0 else 1) ≤
        u w ^ 2 / ((n : ℝ) * d) ^ 2 + v w ^ 2 / ((n : ℝ) * e) ^ 2 := by
    have huv : 0 ≤ u w ^ 2 / ((n : ℝ) * d) ^ 2 := by positivity
    have hvv : 0 ≤ v w ^ 2 / ((n : ℝ) * e) ^ 2 := by positivity
    by_cases hy : y w ∈ G
    · simp [hy, add_nonneg huv hvv]
    rw [if_neg hy]
    by_cases hu : |u w| ≤ (n : ℝ) * d
    · by_cases hv : |v w| ≤ (n : ℝ) * e
      · let h := LawTree.pathSum (fun Q _ => Real.binEntropy Q.minority) T (x w)
        let p := LawTree.pathSum (fun Q _ => Q.minority) T (x w)
        have ht : |h / (n : ℝ) - Real.log (S.card : ℝ) / n| ≤ d := by
          have heq : h / (n : ℝ) - Real.log (S.card : ℝ) / n = -(u w) / n := by
            change h / (n : ℝ) - Real.log (S.card : ℝ) / n =
              -(Real.log (S.card : ℝ) - h) / n
            ring
          rw [heq, abs_div, abs_neg, abs_of_pos hnR, div_le_iff₀ hnR]
          simpa only [mul_comm] using hu
        have ha := (h_inv _ (T.path_entropy_fraction_mem hn (x w)) ht).trans
          (T.path_mean_minority_ge hn (x w))
        have ha' : (a - e) * n ≤ p := (le_div_iff₀ hnR).mp ha
        have hd' : (hammingDist (x w) (y w) : ℝ) ≤ r := by
          have haux := (abs_le.mp hv).2
          change (hammingDist (x w) (y w) : ℝ) - b * (n - 2 * p) ≤ n * e at haux
          nlinarith [mul_le_mul_of_nonneg_left ha' hb.1]
        exact (hy (mem_neighborhood_iff.mpr ⟨x w, hxs w hw, by exact_mod_cast hd'⟩)).elim
      · exact (hdiv (v w) (mul_pos hnR he) (lt_of_not_ge hv)).trans (le_add_of_nonneg_left huv)
    · exact (hdiv (u w) (mul_pos hnR hd) (lt_of_not_ge hu)).trans (le_add_of_nonneg_right hvv)
  have hout : L.mean (fun w => if y w ∈ G then 0 else 1) ≤
      (n : ℝ) * 8 / ((n : ℝ) * d) ^ 2 + n / ((n : ℝ) * e) ^ 2 := by
    have hle : L.mean (fun w => if y w ∈ G then 0 else 1) ≤
      L.mean (fun w => u w ^ 2 / ((n : ℝ) * d) ^ 2 + v w ^ 2 / ((n : ℝ) * e) ^ 2) := by
      apply Finset.sum_le_sum
      intro w _
      rcases (L.nonneg w).eq_or_lt with hz | hw
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (hpoint w hw) hw.le
    refine hle.trans ?_
    have hu : L.mean (fun w => u w ^ 2) ≤ (n : ℝ) * 8 := by
      let f := fun z =>
        (Real.log (S.card : ℝ) - LawTree.pathSum (fun Q _ => Real.binEntropy Q.minority) T z) ^ 2
      change L.mean (f ∘ x) ≤ _
      rw [← FiniteLaw.map_mean, hP]
      have h := LawTree.uniform_surprise_concentration (n := n) hs
      change T.law.mean f ≤ _ at h
      change P.mean f ≤ _
      rwa [show T.law = P from LawTree.law_ofLaw P] at h
    have hv : L.mean (fun w => v w ^ 2) ≤ n := T.flip_concentration hb
    have hmean_div (f : Word BitPair n → ℝ) (c : ℝ) :
        L.mean (fun w => f w / c) = L.mean f / c := by
      simp only [FiniteLaw.mean, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    rw [FiniteLaw.mean_add, hmean_div, hmean_div]
    exact add_le_add (div_le_div_of_nonneg_right hu (sq_nonneg _))
      (div_le_div_of_nonneg_right hv (sq_nonneg _))
  let Y := L.map y
  have hy : 1 - ∑ z ∈ G, Y.mass z = L.mean (fun w => if y w ∈ G then 0 else 1) := by
    have hm : Y.mean (fun z => (1 : ℝ) - (if z ∈ G then 1 else 0)) =
        1 - ∑ z ∈ G, Y.mass z := by
      rw [FiniteLaw.mean_sub, FiniteLaw.mean_const, FiniteLaw.mean_indicator]
    rw [← hm]
    change (L.map y).mean _ = _
    rw [FiniteLaw.map_mean]
    apply L.mean_congr
    intro w _
    by_cases hm : y w ∈ G <;> simp [Function.comp_apply, hm]
  have hG := Y.entropy_le_typical G (hs.mono (subset_neighborhood S r))
  rw [hy] at hG
  have hnon : 0 ≤ Real.log (Fintype.card (Cube n) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (Nat.succ_le_iff.mpr (Fintype.card_pos (α := Cube n)))
  refine (T.output_entropy_lower hb).trans (hG.trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hout hnon)

end HarperStability

namespace HarperStability

noncomputable def typeMass (n : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)

private theorem typeMass_nonneg {n i : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ typeMass n p i := by
  unfold typeMass
  positivity

private theorem sum_typeMass (n : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (n + 1), typeMass n p i = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  unfold typeMass
  ring

private theorem succ_typeMass {n i : ℕ} (hi : i < n) (p : ℝ) :
    ((i : ℝ) + 1) * (1 - p) * typeMass n p (i + 1) =
      (n - i : ℝ) * p * typeMass n p i := by
  have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n i)
  push_cast [hi.le] at h
  unfold typeMass
  rw [show n - i = (n - (i + 1)) + 1 by omega, pow_succ p i, pow_succ (1 - p)]
  linear_combination (p ^ i * p * (1 - p) ^ (n - (i + 1)) * (1 - p)) * h

private theorem typeMass_mode {n k : ℕ} (hk₀ : 0 < k) (hk₁ : k < n) (i : ℕ)
    (hi : i ≤ n) : typeMass n ((k : ℝ) / n) i ≤ typeMass n ((k : ℝ) / n) k := by
  let p : ℝ := (k : ℝ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast hk₀.trans hk₁
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p < 1 := (div_lt_one hn).mpr (by exact_mod_cast hk₁)
  have hpn : p * n = k := div_mul_cancel₀ (k : ℝ) hn.ne'
  have hs (j : ℕ) (hj : j < n) :
      (((j : ℝ) + 1) * (1 - p)) * typeMass n p (j + 1) =
        ((n - j : ℝ) * p) * typeMass n p j :=
    succ_typeMass hj p
  have hd (j : ℕ) : 0 < ((j : ℝ) + 1) * (1 - p) := by positivity
  have hc (j : ℕ) :
      (((j : ℝ) + 1) * (1 - p) - (n - j : ℝ) * p) * n =
        ((j : ℝ) + 1) * n - ((n : ℝ) + 1) * k := by
    linear_combination -((n : ℝ) + 1) * hpn
  have hup (j : ℕ) (hj : j < k) : typeMass n p j ≤ typeMass n p (j + 1) := by
    have hcost : ((j : ℝ) + 1) * (1 - p) ≤ (n - j : ℝ) * p := by
      have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      have h := mul_le_mul_of_nonneg_right hj' hn.le
      have hh := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ n + 1 by linarith)
        (show (0 : ℝ) ≤ k by positivity)
      have hh' := h.trans (by simpa only [mul_comm (k : ℝ)] using hh)
      have hres : (((j : ℝ) + 1) * (1 - p) - (n - j : ℝ) * p) * n ≤ 0 := by
        rw [hc]
        linarith
      by_contra! hnot
      exact (not_lt_of_ge hres) (mul_pos (sub_pos.mpr hnot) hn)
    apply (mul_le_mul_iff_of_pos_left (hd j)).mp
    rw [hs j (hj.trans hk₁)]
    exact mul_le_mul_of_nonneg_right hcost (typeMass_nonneg hp₀ hp₁.le)
  have hdown (j : ℕ) (hkj : k ≤ j) (hjn : j < n) :
      typeMass n p (j + 1) ≤ typeMass n p j := by
    have hcost : (n - j : ℝ) * p ≤ ((j : ℝ) + 1) * (1 - p) := by
      have hj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk₁.le
      have hh := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ j + 1 by linarith) hn.le
      have hres : 0 ≤ (((j : ℝ) + 1) * (1 - p) - (n - j : ℝ) * p) * n := by
        rw [hc]
        nlinarith
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hn).mp hres)
    apply (mul_le_mul_iff_of_pos_left (hd j)).mp
    rw [hs j hjn]
    exact mul_le_mul_of_nonneg_right hcost (typeMass_nonneg hp₀ hp₁.le)
  rcases le_total i k with hik | hki
  · have hmono : ∀ j, i ≤ j → j ≤ k → typeMass n p i ≤ typeMass n p j := by
      intro j
      induction j with
      | zero =>
        intro hij _
        rw [show i = 0 by omega]
      | succ j ih =>
        intro hij hjk
        by_cases h : i ≤ j
        · exact (ih h (by omega)).trans (hup j (by omega))
        · rw [show i = j + 1 by omega]
    exact hmono k hik le_rfl
  · have hanti : ∀ j, k ≤ j → j ≤ n → typeMass n p j ≤ typeMass n p k := by
      intro j
      induction j with
      | zero =>
        intro hj _
        rw [show k = 0 by omega]
      | succ j ih =>
        intro hkj hjn
        by_cases h : k ≤ j
        · exact (hdown j h (by omega)).trans (ih h (by omega))
        · rw [show k = j + 1 by omega]
    exact hanti i hki hi

/-- The binomial mass at the matching type is between one over the number of
types and one. This is the combinatorial part of the entropy estimate. -/
theorem typeMass_at_matching_type {n k : ℕ} (hk₀ : 0 < k) (hk₁ : k < n) :
    (1 : ℝ) / (n + 1) ≤ typeMass n ((k : ℝ) / n) k ∧
      typeMass n ((k : ℝ) / n) k ≤ 1 := by
  let p : ℝ := (k : ℝ) / n
  let s := Finset.range (n + 1)
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast hk₀.trans hk₁
  have hp₁ : p ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hk₁.le)
  have hsum : (∑ i ∈ s, typeMass n p i) = 1 := sum_typeMass n p
  constructor
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
    calc
      1 = ∑ i ∈ s, typeMass n p i := hsum.symm
      _ ≤ ∑ _i ∈ s, typeMass n p k :=
        Finset.sum_le_sum fun i hi => typeMass_mode hk₀ hk₁ i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = typeMass n p k * (n + 1) := by simp [s, mul_comm]
  · rw [← hsum]
    exact Finset.single_le_sum (f := typeMass n p) (s := s)
      (fun _ _ => typeMass_nonneg hp₀ hp₁)
      (Finset.mem_range.mpr (hk₁.trans n.lt_succ_self))



end HarperStability

open scoped BigOperators

namespace HarperStability

open OMA.S_mo_391380

private def support (x : Cube n) : Finset (Fin n) := Finset.univ.filter (fun i => x i)

private theorem support_card (x : Cube n) :
    (support x).card = hammingDist (fun _ => false) x := by
  unfold support hammingDist
  congr 1
  ext i
  cases h : x i <;> simp [h]

private theorem support_injective : Function.Injective (support : Cube n → _) := by
  intro x y h
  funext i
  have hmem : i ∈ support x ↔ i ∈ support y := by rw [h]
  simpa [support] using hmem

private theorem support_surjective : Function.Surjective (support : Cube n → _) := by
  intro s
  classical
  refine ⟨fun i => decide (i ∈ s), ?_⟩
  ext i
  simp [support]

theorem weight_slice_card (n k : ℕ) :
    (Finset.univ.filter fun x : Cube n => hammingDist (fun _ => false) x = k).card =
      n.choose k := by
  classical
  let s : Finset (Cube n) :=
    Finset.univ.filter fun x => hammingDist (fun _ => false) x = k
  let t : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have h : s.card = t.card := by
    apply Finset.card_bij (fun x _ => support x)
    · intro x hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        simpa [s, support_card] using hx⟩
    · intro x _ y _ hxy
      exact support_injective hxy
    · intro a ha
      obtain ⟨x, hx⟩ := support_surjective a
      refine ⟨x, ?_, hx⟩
      have hk := (Finset.mem_powersetCard.mp ha).2
      simpa [s, ← support_card, hx] using hk
  change s.card = _
  rw [h]
  simp [t, Finset.card_powersetCard]

theorem zero_ball_card (n r : ℕ) :
    (hammingBall (fun _ : Fin n => false) r).card = ∑ k ∈ Finset.range (r + 1), n.choose k := by
  classical
  let f := fun x : Cube n => hammingDist (fun _ => false) x
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Cube n))
    (Finset.range (r + 1)) f
  convert h.symm using 1
  · simp [hammingBall, f]
  · exact Finset.sum_congr rfl fun i _ => (weight_slice_card n i).symm

theorem half_cube_ball (n : ℕ) :
    2 ^ n ≤ 2 * (hammingBall (fun _ : Fin n => false) (n / 2)).card := by
  classical
  let B := hammingBall (fun _ : Fin n => false) (n / 2)
  let flip := fun x : Cube n => fun i => !(x i)
  have hfold (x : Cube n) : flip (flip x) = x := by
    funext i
    simp [flip]
  have hsum (x : Cube n) : (support x).card + (support (flip x)).card = n := by
    have heq : support (flip x) = (support x)ᶜ := by
      ext i
      cases hi : x i <;> simp [support, flip, hi]
    have hsize : (support x).card ≤ n := by simpa using Finset.card_le_univ (support x)
    simp [heq, Finset.card_compl, Nat.add_sub_of_le hsize]
  have hall : (Finset.univ : Finset (Cube n)) ⊆ B ∪ B.image flip := by
    intro x _
    by_cases hx : (support x).card ≤ n / 2
    · exact Finset.mem_union_left _ (by simpa [B, hammingBall, support_card] using hx)
    · have hfx : (support (flip x)).card ≤ n / 2 := by have h := hsum x; omega
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨flip x, by simpa [B, hammingBall, support_card] using hfx, hfold x⟩)
  calc
    2 ^ n = (Finset.univ : Finset (Cube n)).card := by simp
    _ ≤ (B ∪ B.image flip).card := Finset.card_le_card hall
    _ ≤ B.card + (B.image flip).card := Finset.card_union_le _ _
    _ ≤ 2 * B.card := by linarith [Finset.card_image_le (s := B) (f := flip)]

private theorem log_choose_entropy {n k : ℕ} (hk₀ : 0 < k) (hk₁ : k < n) :
    Real.log (typeMass n ((k : ℝ) / n) k) =
      Real.log (n.choose k : ℝ) - (n : ℝ) * Real.binEntropy ((k : ℝ) / n) := by
  let p : ℝ := (k : ℝ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast (hk₀.trans hk₁)
  have hp₀ : 0 < p := div_pos (by exact_mod_cast hk₀) hn
  have hp₁ : p < 1 := (div_lt_one hn).2 (by exact_mod_cast hk₁)
  have hm : (n : ℝ) * p = k := by rw [mul_comm]; exact div_mul_cancel₀ _ hn.ne'
  have hs : (n : ℝ) * (1 - p) = (n - k : ℕ) := by push_cast [hk₁.le]; linarith
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk₁.le
  change Real.log (typeMass n p k) = Real.log (n.choose k : ℝ) - n * Real.binEntropy p
  unfold typeMass
  rw [Real.log_mul (mul_pos hc (pow_pos hp₀ _)).ne' (pow_pos (sub_pos.mpr hp₁) _).ne',
    Real.log_mul hc.ne' (pow_pos hp₀ _).ne', Real.log_pow, Real.log_pow,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [show (n : ℝ) * (-p * Real.log p + -(1 - p) * Real.log (1 - p)) =
      -(n * p) * Real.log p - (n * (1 - p)) * Real.log (1 - p) by ring, hm, hs]
  ring

private theorem log_choose_bounds {n k : ℕ} (hk : k < n) :
    (n : ℝ) * Real.binEntropy ((k : ℝ) / n) - Real.log (n + 1) ≤
      Real.log (n.choose k : ℝ) ∧
      Real.log (n.choose k : ℝ) ≤ (n : ℝ) * Real.binEntropy ((k : ℝ) / n) := by
  rcases k.eq_zero_or_pos with rfl | hp
  · have ht : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa using Real.log_nonneg ht
  have ⟨hlo, hhi⟩ := typeMass_at_matching_type hp hk
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hlog := log_choose_entropy hp hk
  have h₁ := Real.log_le_log (div_pos zero_lt_one hn) hlo
  have h₂ := Real.log_nonpos ((div_pos zero_lt_one hn).le.trans hlo) hhi
  rw [one_div, Real.log_inv, hlog] at h₁
  rw [hlog] at h₂
  exact ⟨by linarith, by linarith⟩

/-- The logarithm of a Hamming-ball cardinality differs from the matching
binary-entropy prediction by at most the logarithm of the number of types. -/
theorem zero_ball_log_bounds {n r : ℕ} (hn : 0 < n) (hr : 2 * r ≤ n) :
    let H := (n : ℝ) * Real.binEntropy ((r : ℝ) / n)
    let L := Real.log ((hammingBall (fun _ : Fin n => false) r).card : ℝ)
    H - Real.log (n + 1) ≤ L ∧ L ≤ H + Real.log (n + 1) := by
  let H := (n : ℝ) * Real.binEntropy ((r : ℝ) / n)
  let V := (hammingBall (fun _ : Fin n => false) r).card
  have hV : V = ∑ k ∈ Finset.range (r + 1), n.choose k := zero_ball_card n r
  have hrn : r < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hIf (k : ℕ) (hk : k ≤ r) : (k : ℝ) / n ∈ Set.Icc 0 (2 : ℝ)⁻¹ := by
    refine ⟨by positivity, (div_le_iff₀ hnR).2 ?_⟩
    have h : ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * k ≤ n by omega)
    push_cast at h
    linarith
  have hterm (k : ℕ) (hk : k ≤ r) : (n.choose k : ℝ) ≤ Real.exp H := by
    have hmono := Real.binEntropy_strictMonoOn.monotoneOn (hIf k hk) (hIf r le_rfl)
      (div_le_div_of_nonneg_right (by exact_mod_cast hk) hnR.le)
    have hb := (log_choose_bounds (hk.trans_lt hrn)).2
    have hpos : 0 < (n.choose k : ℝ) := by exact_mod_cast (Nat.choose_pos (hk.trans hrn.le))
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (hb.trans (mul_le_mul_of_nonneg_left hmono hnR.le))
  have hvlo : n.choose r ≤ V := by
    rw [hV]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr r.lt_succ_self)
  have hvhi : (V : ℝ) ≤ ((n : ℝ) + 1) * Real.exp H := by
    rw [hV, Nat.cast_sum]
    calc
      _ ≤ ∑ k ∈ Finset.range (r + 1), Real.exp H :=
        Finset.sum_le_sum fun k hk => hterm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      _ ≤ ((n : ℝ) + 1) * Real.exp H := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.add_le_add_right hrn.le 1))
          (Real.exp_pos H).le
  have hc : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn.le
  have hvloR : (n.choose r : ℝ) ≤ V := by exact_mod_cast hvlo
  have hVpos : 0 < (V : ℝ) := hc.trans_le hvloR
  have hlow := (log_choose_bounds hrn).1.trans (Real.log_le_log hc hvloR)
  have hhigh := Real.log_le_log hVpos hvhi
  rw [Real.log_mul (by positivity) (Real.exp_pos H).ne', Real.log_exp] at hhigh
  exact ⟨hlow, by linarith⟩

end HarperStability

open Set

namespace HarperStability

open OMA.S_mo_391380

/-- The entropy per letter of a set lies between the estimates at its least
enclosing ball radius by cardinality and at the preceding radius. -/
theorem minimum_radius_entropy {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hkhalf : k ≤ (hammingBall (fun _ : Fin n => false) (n / 2)).card) :
    let R := minimumBallRadius n k
    2 * R ≤ n ∧
    (n : ℝ) * Real.binEntropy (((R - 1 : ℕ) : ℝ) / n) - Real.log (n + 1) ≤
      Real.log (k : ℝ) ∧
    Real.log (k : ℝ) ≤ (n : ℝ) * Real.binEntropy ((R : ℝ) / n) + Real.log (n + 1) := by
  let R := minimumBallRadius n k
  have hR : R ≤ n / 2 := Nat.sInf_le hkhalf
  have hRhalf : 2 * R ≤ n := by omega
  have hsize : k ≤ Fintype.card (Cube n) :=
    hkhalf.trans (Finset.card_le_univ _)
  have hball := minimumBallRadius_spec hsize
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog := Real.log_le_log hkR (by exact_mod_cast hball :
    (k : ℝ) ≤ ((hammingBall (fun _ : Fin n => false) R).card : ℝ))
  refine ⟨hRhalf, ?_, hlog.trans (zero_ball_log_bounds hn hRhalf).2⟩
  by_cases hz : R = 0
  · have hlog0 := Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ k)
    have hlogn := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      (1 : ℝ) ≤ (n : ℝ) + 1)
    have hsub : R - 1 = 0 := by omega
    change (n : ℝ) * Real.binEntropy (((R - 1 : ℕ) : ℝ) / n) - Real.log (n + 1) ≤ _
    simpa [hsub, neg_le_iff_add_nonneg] using add_nonneg hlog0 hlogn
  have hsmall : (hammingBall (fun _ : Fin n => false) (R - 1)).card < k := by
    by_contra! h
    have hlt : R ≤ R - 1 := Nat.sInf_le h
    omega
  have hballpos : 0 < (hammingBall (fun _ : Fin n => false) (R - 1)).card := by
    apply Finset.card_pos.mpr
    exact ⟨fun _ => false, mem_hammingBall_iff.mpr (by simp)⟩
  have hlogsmall := Real.log_le_log (by exact_mod_cast hballpos :
    (0 : ℝ) < ((hammingBall (fun _ : Fin n => false) (R - 1)).card : ℝ))
    (by exact_mod_cast hsmall.le : ((hammingBall (fun _ : Fin n => false) (R - 1)).card : ℝ) ≤ k)
  exact (zero_ball_log_bounds hn (show 2 * (R - 1) ≤ n by omega)).1.trans hlogsmall


/-- The exact polynomial expansion hypothesis bounds the log-cardinality
by the entropy of the comparison ball and an explicit logarithmic error. -/
theorem expansion_log_upper {n r : ℕ} (hn : 0 < n) {S : Finset (Cube n)}
    (hs : S.Nonempty) {C : ℝ} (hC : 0 < C) (d : ℕ)
    (hnear : ((neighborhood S r).card : ℝ) ≤
      C * (n : ℝ) ^ d * (minimumNeighborhood n S.card r : ℝ))
    (hhalf : 2 * (minimumBallRadius n S.card + r) ≤ n) :
    let R := minimumBallRadius n S.card + r
    Real.log ((neighborhood S r).card : ℝ) ≤
      (n : ℝ) * Real.binEntropy ((R : ℝ) / n) +
        (Real.log C + (d : ℝ) * Real.log n + Real.log (n + 1)) := by
  let R := minimumBallRadius n S.card
  let B := hammingBall (fun _ : Fin n => false) (R + r)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : S.card ≤ Fintype.card (Cube n) := Finset.card_le_univ S
  have hB : minimumNeighborhood n S.card r ≤ B.card :=
    minimumNeighborhood_le_ball (minimumBallRadius_spec hS)
  have hBpos : 0 < (B.card : ℝ) := by
    have hmem : (fun _ : Fin n => false) ∈ B := mem_hammingBall_iff.mpr (by simp)
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  have hGpos : 0 < ((neighborhood S r).card : ℝ) := by
    exact_mod_cast (hs.mono (subset_neighborhood S r)).card_pos
  have hle : ((neighborhood S r).card : ℝ) ≤ C * (n : ℝ) ^ d * (B.card : ℝ) := by
    exact hnear.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (by positivity))
  have hlog := Real.log_le_log hGpos hle
  rw [Real.log_mul (mul_pos hC (pow_pos hnR d)).ne' hBpos.ne',
    Real.log_mul hC.ne' (pow_pos hnR d).ne', Real.log_pow] at hlog
  have hbound := (zero_ball_log_bounds hn hhalf).2
  change Real.log (B.card : ℝ) ≤ _ at hbound
  change Real.log ((neighborhood S r).card : ℝ) ≤ _ + _
  linarith

end HarperStability

open Set
open scoped BigOperators

namespace HarperStability

abbrev EntropyRange : Set ℝ := Set.Icc 0 (Real.log 2)

theorem inverseEntropy_continuousOn : ContinuousOn inverseEntropy EntropyRange := by
  let b : ℝ := (2 : ℝ)⁻¹
  have hb : b ≤ 1 := by norm_num [b]
  let _ : CompactSpace (Icc (0 : ℝ) b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc (0 : ℝ) b ≃ EntropyRange :=
    { toFun := fun p => ⟨Real.binEntropy p,
        Real.binEntropy_nonneg p.2.1 (p.2.2.trans hb), Real.binEntropy_le_log_two⟩
      invFun := fun x => ⟨inverseEntropy x, (inverseEntropy_spec x.2).1⟩
      left_inv := fun p => Subtype.ext (LawTree.inverseEntropy_binEntropy
        (by simpa only [b, one_div] using p.2))
      right_inv := fun x => Subtype.ext (inverseEntropy_spec x.2).2 }
  have he : Continuous e :=
    (Real.binEntropy_continuous.comp continuous_subtype_val).subtype_mk _
  have hi : Continuous e.symm := he.continuous_symm_of_equiv_compact_to_t2
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hi)

theorem entropy_uniform_inverse : UniformContinuousOn inverseEntropy EntropyRange :=
  isCompact_Icc.uniformContinuousOn_of_continuous inverseEntropy_continuousOn

noncomputable def midpointGap (b x y : ℝ) : ℝ :=
  (mixedEntropy b x + mixedEntropy b y) / 2 - mixedEntropy b ((x + y) / 2)

theorem midpointGap_pos {b x y : ℝ} (hb : b ∈ Ioo 0 (1 / 2))
    (hx : x ∈ EntropyRange) (hy : y ∈ EntropyRange) (hxy : x ≠ y) :
    0 < midpointGap b x y := by
  have h := (mixedEntropy_strictConvex hb).2 hx hy hxy
    (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * x + 1 / 2 * y = (x + y) / 2 by ring] at h
  unfold midpointGap
  linarith

theorem midpointGap_nonneg {b x y : ℝ} (hb : b ∈ Ioo 0 (1 / 2))
    (hx : x ∈ EntropyRange) (hy : y ∈ EntropyRange) :
    0 ≤ midpointGap b x y := by
  by_cases h : x = y
  · subst y
    simp [midpointGap, show (x + x) / 2 = x by ring,
      show (mixedEntropy b x + mixedEntropy b x) / 2 = mixedEntropy b x by ring]
  · exact (midpointGap_pos hb hx hy h).le

/-- A fixed separation of entropy values gives a uniform strictly positive
midpoint gap when the noise parameter stays in a compact subinterval. -/
theorem midpointGap_uniform {lo hi η : ℝ}
    (hlo : 0 < lo) (hhi : hi < 1 / 2) (hη : 0 < η) :
    ∃ k : ℝ, 0 < k ∧
      ∀ b ∈ Icc lo hi, ∀ x ∈ EntropyRange, ∀ y ∈ EntropyRange,
        η ≤ |x - y| → k ≤ midpointGap b x y := by
  let K := Icc lo hi ×ˢ (EntropyRange ×ˢ EntropyRange)
  let s := K ∩ {p : ℝ × ℝ × ℝ | η ≤ |p.2.1 - p.2.2|}
  let G := fun p : ℝ × ℝ × ℝ => midpointGap p.1 p.2.1 p.2.2
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hs : IsCompact s := hK.inter_right (isClosed_le continuous_const
    ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).abs)
  have hmcont (f : ℝ × ℝ × ℝ → ℝ) (hf : ContinuousOn f K) (hv : MapsTo f K EntropyRange) :
      ContinuousOn (fun p : ℝ × ℝ × ℝ => mixedEntropy p.1 (f p)) K := by
    have hh := inverseEntropy_continuousOn.comp hf hv
    exact Real.binEntropy_continuous.comp_continuousOn
      (continuous_fst.continuousOn.add ((continuous_const.sub (continuous_const.mul
        continuous_fst)).continuousOn.mul hh))
  have hleft := hmcont (fun p => p.2.1)
    (continuous_fst.comp continuous_snd).continuousOn (fun _ hp => hp.2.1)
  have hright := hmcont (fun p => p.2.2)
    (continuous_snd.comp continuous_snd).continuousOn (fun _ hp => hp.2.2)
  have hav : MapsTo (fun p : ℝ × ℝ × ℝ => (p.2.1 + p.2.2) / 2) K EntropyRange := by
    intro p hp
    exact ⟨by linarith [hp.2.1.1, hp.2.2.1], by linarith [hp.2.1.2, hp.2.2.2]⟩
  have hmid := hmcont (fun p => (p.2.1 + p.2.2) / 2)
    ((((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)).div_const
      2).continuousOn) hav
  have hG : ContinuousOn G K := ((hleft.add hright).div_const 2).sub hmid
  by_cases hs' : s.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hs.exists_isMinOn hs' (hG.mono inter_subset_left)
    have hb : p.1 ∈ Ioo 0 (1 / 2) :=
      ⟨hlo.trans_le hp.1.1.1, hp.1.1.2.trans_lt hhi⟩
    have hne : p.2.1 ≠ p.2.2 := by
      intro he
      have h := hp.2
      change η ≤ |p.2.1 - p.2.2| at h
      simp [he] at h
      linarith
    refine ⟨G p, midpointGap_pos hb hp.1.2.1 hp.1.2.2 hne, ?_⟩
    intro b hb x hx y hy hxy
    exact hmin (show (b, x, y) ∈ s from ⟨⟨hb, hx, hy⟩, hxy⟩)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro b hb x hx y hy hxy
    exact (hs' ⟨(b, x, y), ⟨⟨hb, hx, hy⟩, hxy⟩⟩).elim

end HarperStability

open scoped BigOperators

namespace HarperStability.FiniteLaw

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- Conditional expectation on a finite partition, with value zero on empty
fibers. The zero convention disappears from all weighted identities. -/
noncomputable def conditionalMean (P : FiniteLaw A) (g : A → B) (f : A → ℝ)
    (b : B) : ℝ := by
  classical
  exact (∑ a, if g a = b then P.mass a * f a else 0) / (P.map g).mass b

private theorem conditionalMean_mul_mass (P : FiniteLaw A) (g : A → B) (f : A → ℝ)
    (b : B) :
    (P.map g).mass b * P.conditionalMean g f b =
      (by classical exact ∑ a, if g a = b then P.mass a * f a else 0) := by
  classical
  by_cases h : (P.map g).mass b = 0
  · have hz : ∀ a, g a = b → P.mass a = 0 := by
      intro a ha
      have hle : (if g a = b then P.mass a else 0) ≤
          ∑ x, if g x = b then P.mass x else 0 :=
        Finset.single_le_sum (f := fun x => if g x = b then P.mass x else 0)
          (fun x _ => by split <;> first | exact P.nonneg x | positivity)
          (Finset.mem_univ a)
      rw [← map_mass, h, if_pos ha] at hle
      exact hle.antisymm (P.nonneg a)
    rw [h, zero_mul]
    symm
    exact Finset.sum_eq_zero fun a _ => by
      by_cases ha : g a = b <;> simp [ha, hz]
  · simp only [conditionalMean]
    field_simp

theorem conditionalMean_pull (P : FiniteLaw A) (g : A → B) (f : A → ℝ) (k : B → ℝ) :
    P.mean (fun a => k (g a) * f a) =
      (P.map g).mean (fun b => k b * P.conditionalMean g f b) := by
  classical
  simp only [mean]
  calc
    (∑ a, P.mass a * (k (g a) * f a)) =
        ∑ a, ∑ b, if g a = b then k b * (P.mass a * f a) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      simp [eq_comm, mul_left_comm]
    _ = ∑ b, k b * (∑ a, if g a = b then P.mass a * f a else 0) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, mul_ite, mul_zero]
    _ = ∑ b, (P.map g).mass b * (k b * P.conditionalMean g f b) := by
      simp only [← conditionalMean_mul_mass, mul_left_comm]

theorem conditionalMean_test (P : FiniteLaw A) (g : A → B) (f : A → ℝ) (k : B → ℝ) :
    P.mean (fun a => k (g a) * f a) =
      P.mean (fun a => k (g a) * P.conditionalMean g f (g a)) := by
  rw [P.conditionalMean_pull g f k, map_mean]
  rfl

theorem conditionalMean_mem (P : FiniteLaw A) (g : A → B) {f : A → ℝ}
    (hf : ∀ a, f a ∈ Set.Icc 0 1) (b : B) :
    P.conditionalMean g f b ∈ Set.Icc 0 1 := by
  classical
  have hz : ∀ a, 0 ≤ (if g a = b then P.mass a * f a else 0) := by
    intro a
    split
    · exact mul_nonneg (P.nonneg a) (hf a).1
    · exact le_rfl
  have hle : (∑ a, if g a = b then P.mass a * f a else 0) ≤ (P.map g).mass b := by
    rw [map_mass]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : g a = b
    · simpa [ha] using mul_le_mul_of_nonneg_left (hf a).2 (P.nonneg a)
    · simp [ha]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun a _ => hz a) ((P.map g).nonneg b)
  · rcases ((P.map g).nonneg b).eq_or_lt with hb | hb
    · simp [conditionalMean, ← hb]
    · exact (div_le_one hb).2 hle

/-- Revealing extra information increases the squared conditional mean by
the mean square of the change. -/
theorem conditionalMean_energy_increment (P : FiniteLaw A) (g : A → B) (h : B → C)
    (f : A → ℝ) :
    P.mean (fun a => (P.conditionalMean g f (g a) -
      P.conditionalMean (h ∘ g) f (h (g a))) ^ 2) =
      P.mean (fun a => (P.conditionalMean g f (g a)) ^ 2) -
        P.mean (fun a => (P.conditionalMean (h ∘ g) f (h (g a))) ^ 2) := by
  let u := fun a => P.conditionalMean g f (g a)
  let v := fun a => P.conditionalMean (h ∘ g) f (h (g a))
  have h₁ : P.mean (fun a => v a * f a) = P.mean (fun a => v a * u a) :=
    P.conditionalMean_test g f (fun b => P.conditionalMean (h ∘ g) f (h b))
  have h₂ : P.mean (fun a => v a * f a) = P.mean (fun a => v a * v a) :=
    P.conditionalMean_test (h ∘ g) f (P.conditionalMean (h ∘ g) f)
  have huv : P.mean (fun a => v a * u a) = P.mean (fun a => (v a) ^ 2) := by
    simpa only [pow_two] using h₁.symm.trans h₂
  change P.mean (fun a => (u a - v a) ^ 2) = _
  have hexpand : (fun a => (u a - v a) ^ 2) =
      fun a => (u a) ^ 2 - 2 * (v a * u a) + (v a) ^ 2 := by
    funext a
    ring
  rw [hexpand, mean_add, show P.mean (fun a => (u a) ^ 2 - 2 * (v a * u a)) =
    P.mean (fun a => (u a) ^ 2) - P.mean (fun a => 2 * (v a * u a)) by
    simp only [mean, mul_sub, Finset.sum_sub_distrib], mean_mul_left, huv]
  change _ = P.mean (fun a => (u a) ^ 2) - P.mean (fun a => (v a) ^ 2)
  ring

end HarperStability.FiniteLaw

open scoped BigOperators

namespace HarperStability.FiniteLaw

variable {A B : Type*} [Fintype A] [Fintype B]

private theorem mean_sub' (P : FiniteLaw A) (f g : A → ℝ) :
    P.mean (fun a => f a - g a) = P.mean f - P.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_nonneg (P : FiniteLaw A) (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) : 0 ≤ P.mean f := by
  simpa only [mean_const] using P.mean_mono (f := fun _ => 0) hf

theorem abs_mean_le_mean_abs (P : FiniteLaw A) (f : A → ℝ) :
    |P.mean f| ≤ P.mean (fun a => |f a|) := by
  simp only [mean]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro a _
  rw [abs_mul, abs_of_nonneg (P.nonneg a)]

theorem mean_abs_le_sqrt_second (P : FiniteLaw A) (f : A → ℝ) :
    P.mean (fun a => |f a|) ≤ Real.sqrt (P.mean (fun a => (f a) ^ 2)) := by
  let c := P.mean (fun a => |f a|)
  have hc : 0 ≤ c := P.mean_nonneg _ (fun a => abs_nonneg _)
  have h := P.mean_nonneg (fun a => (|f a| - c) ^ 2) (fun a => sq_nonneg _)
  have hx : (fun a => (|f a| - c) ^ 2) =
      fun a => (f a) ^ 2 - (2 * c) * |f a| + c ^ 2 := by
    funext a
    rw [sub_sq, sq_abs]
    ring
  rw [hx, mean_add, mean_sub', mean_const, mean_mul_left] at h
  have hle : c ^ 2 ≤ P.mean (fun a => (f a) ^ 2) := by
    change 0 ≤ _ - (2 * c) * c + c ^ 2 at h
    linarith
  simpa only [Real.sqrt_sq hc] using Real.sqrt_le_sqrt hle

def bitValue (a : Bool) : ℝ := if a then 1 else 0

theorem bitValue_mem (a : Bool) : bitValue a ∈ Set.Icc 0 1 := by
  cases a <;> simp [bitValue]

/-- A conditional covariance term is controlled by the increase in
prediction energy when the first of its two bits is revealed. -/
theorem covariance_le_prediction_change (P : FiniteLaw A) (g : A → B)
    (x y : A → Bool) (sx sy : B → ℝ)
    (hsx : ∀ b, |sx b| ≤ 1) (hsy : ∀ b, |sy b| ≤ 1) :
    let a₀ := fun z => P.conditionalMean g (bitValue ∘ x) (g z)
    let b₀ := fun z => P.conditionalMean g (bitValue ∘ y) (g z)
    let k := fun z => (g z, x z)
    let b₁ := fun z => P.conditionalMean k (bitValue ∘ y) (k z)
    |P.mean (fun z => sx (g z) * (bitValue (x z) - a₀ z) *
        (sy (g z) * (bitValue (y z) - b₀ z)))| ≤
      Real.sqrt (P.mean (fun z => (b₁ z - b₀ z) ^ 2)) := by
  dsimp only
  let f := fun z => bitValue (y z)
  let k := fun z => (g z, x z)
  let a₀ := fun z => P.conditionalMean g (bitValue ∘ x) (g z)
  let b₀ := fun z => P.conditionalMean g f (g z)
  let b₁ := fun z => P.conditionalMean k f (k z)
  let F : B × Bool → ℝ :=
    fun b => sx b.1 * (bitValue b.2 - P.conditionalMean g (bitValue ∘ x) b.1) * sy b.1
  have heq : (fun z => sx (g z) * (bitValue (x z) - a₀ z) *
          (sy (g z) * (bitValue (y z) - b₀ z))) =
        fun z => F (k z) * (f z - b₀ z) := by
    funext z
    dsimp [a₀, F, k, f]
    ring
  change |P.mean (fun z => sx (g z) * (bitValue (x z) - a₀ z) *
    (sy (g z) * (bitValue (y z) - b₀ z)))| ≤
      Real.sqrt (P.mean (fun z => (b₁ z - b₀ z) ^ 2))
  rw [heq]
  have htest : P.mean (fun z => F (k z) * (f z - b₀ z)) =
      P.mean (fun z => F (k z) * (b₁ z - b₀ z)) := by
    simp only [mul_sub, mean_sub']
    rw [P.conditionalMean_test k f F]
  rw [htest]
  apply (P.abs_mean_le_mean_abs _).trans
  refine (P.mean_mono ?_).trans (P.mean_abs_le_sqrt_second (fun z => b₁ z - b₀ z))
  intro z
  rw [abs_mul]
  have ha := P.conditionalMean_mem g (fun z => bitValue_mem (x z)) (g z)
  have hx := bitValue_mem (x z)
  have hcenter : |bitValue (x z) - a₀ z| ≤ 1 := by
    change P.conditionalMean g (bitValue ∘ x) (g z) ∈ Set.Icc 0 1 at ha
    change |bitValue (x z) - P.conditionalMean g (bitValue ∘ x) (g z)| ≤ 1
    exact abs_le.mpr ⟨by linarith [ha.2, hx.1], by linarith [ha.1, hx.2]⟩
  have hF : |F (k z)| ≤ 1 := by
    change |sx (g z) * (bitValue (x z) - a₀ z) * sy (g z)| ≤ 1
    simp only [abs_mul]
    have hpair := mul_le_mul (hsx (g z)) hcenter (abs_nonneg _) zero_le_one
    have h := mul_le_mul hpair (hsy (g z)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
    simpa using h
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hF (abs_nonneg (b₁ z - b₀ z))

end HarperStability.FiniteLaw

open Set
open scoped BigOperators

namespace HarperStability

universe u

variable {A : Type*} [Fintype A]

theorem mean_centered_absolute_le_pairwise (P : FiniteLaw A) (f : A → ℝ) :
    P.mean (fun x => |f x - P.mean f|) ≤
      P.mean (fun x => P.mean (fun y => |f x - f y|)) := by
  apply P.mean_mono
  intro x
  have h : P.mean (fun y => f x - f y) = f x - P.mean f := by
    rw [FiniteLaw.mean_sub, FiniteLaw.mean_const]
  rw [← h]
  exact P.abs_mean_le_mean_abs _

/-- A strict Jensen gap controls the average distance of the entropy values
from their mean. The coefficient is uniform for the specified noise range. -/
theorem entropy_dispersion_bound {lo hi η : ℝ}
    (hlo : 0 < lo) (hhi : hi < 1 / 2) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : Type u} [Fintype A] (b : ℝ), b ∈ Icc lo hi →
      ∀ (P : FiniteLaw A) (f : A → ℝ), (∀ x, f x ∈ EntropyRange) →
      P.mean (fun x => |f x - P.mean f|) ≤
        η + C * (P.mean (mixedEntropy b ∘ f) - mixedEntropy b (P.mean f)) := by
  obtain ⟨k, hk, hsep⟩ := midpointGap_uniform hlo hhi hη
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := Real.log 2 / k
  have hC : 0 < C := div_pos hlog hk
  refine ⟨C, hC, ?_⟩
  intro A _ b hb P f hf
  have hb' : b ∈ Ioo 0 (1 / 2) := ⟨hlo.trans_le hb.1, hb.2.trans_lt hhi⟩
  have hpt (x y : A) : |f x - f y| ≤ η + C * midpointGap b (f x) (f y) := by
    have hgap := midpointGap_nonneg hb' (hf x) (hf y)
    by_cases h : η ≤ |f x - f y|
    · have habs : |f x - f y| ≤ Real.log 2 :=
        abs_le.mpr ⟨by linarith [(hf x).1, (hf y).2], by linarith [(hf x).2, (hf y).1]⟩
      have hsep' := mul_le_mul_of_nonneg_left (hsep b hb (f x) (hf x) (f y) (hf y) h) hC.le
      have hCk : C * k = Real.log 2 := div_mul_cancel₀ _ hk.ne'
      rw [hCk] at hsep'
      linarith
    · linarith [mul_nonneg hC.le hgap]
  have hg := midpoint_jensen_gap P.mass f (mixedEntropy_strictConvex hb').convexOn P.nonneg P.total hf
  have hgap :
      P.mean (fun x => P.mean (fun y => midpointGap b (f x) (f y))) ≤
      P.mean (mixedEntropy b ∘ f) - mixedEntropy b (P.mean f) := by
    simpa only [Fintype.sum_prod_type, FiniteLaw.mean, Finset.mul_sum,
      mul_assoc, midpointGap, Function.comp_apply] using hg
  refine (mean_centered_absolute_le_pairwise P f).trans ?_
  have h := P.mean_mono (fun x => P.mean_mono (hpt x))
  simp only [FiniteLaw.mean_add, FiniteLaw.mean_const, FiniteLaw.mean_mul_left] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgap hC.le))

end HarperStability

open Filter Set
open scoped BigOperators Topology

namespace HarperStability

open OMA.S_mo_391380

private theorem log_cube_card (n : ℕ) :
    Real.log (Fintype.card (Cube n) : ℝ) = (n : ℝ) * Real.log 2 := by
  simp [Real.log_pow]

private theorem log_neighborhood_cap {n r : ℕ} {S : Finset (Cube n)}
    (hs : S.Nonempty)
    (hcap : ((neighborhood S r).card : ℝ) ≤ (2 : ℝ) ^ ((99 / 100 : ℝ) * n)) :
    Real.log ((neighborhood S r).card : ℝ) ≤ (99 / 100 : ℝ) * n * Real.log 2 := by
  have hg : 0 < ((neighborhood S r).card : ℝ) := by
    exact_mod_cast (hs.mono (subset_neighborhood S r)).card_pos
  simpa only [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] using Real.log_le_log hg hcap

private theorem binEntropy_abs_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ y ∈ Icc (0 : ℝ) (1 / 2),
      |x - y| ≤ d → |Real.binEntropy x - Real.binEntropy y| ≤ ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (Real.binEntropy_continuous.continuousOn :
      ContinuousOn Real.binEntropy (Icc (0 : ℝ) (1 / 2)))
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨d / 2, by positivity, ?_⟩
  intro x hx y hy hxy
  have hdist := h x hx y hy (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at hdist
  exact hdist.le

private theorem inverseEntropy_abs_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ x ∈ EntropyRange, ∀ y ∈ EntropyRange,
      |x - y| ≤ d → |inverseEntropy x - inverseEntropy y| ≤ ε := by
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.mp entropy_uniform_inverse ε hε
  refine ⟨d / 2, by positivity, ?_⟩
  intro x hx y hy hxy
  have hdist := h x hx y hy (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at hdist
  exact hdist.le

private theorem eventually_log_error (C : ℝ) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Real.log C + (d : ℝ) * Real.log n + Real.log (n + 1)) / n < ε := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := hlog.comp hn
  have hC : Tendsto (fun n : ℕ => (Real.log C + Real.log 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hD : Tendsto (fun _ : ℕ => (d : ℝ) + 1) atTop (𝓝 ((d : ℝ) + 1)) := tendsto_const_nhds
  have h := hC.add (hD.mul hL)
  simp only [mul_zero, add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℕ)] with n hh hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  change (Real.log C + Real.log 2) / n + ((d : ℝ) + 1) * (Real.log n / n) < ε at hh
  refine lt_of_le_of_lt ?_ hh
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hn0.le
  have hlog' := Real.log_le_log (show 0 < (n : ℝ) + 1 by positivity)
    (show (n : ℝ) + 1 ≤ 2 * n by linarith)
  rw [Real.log_mul (by norm_num) hn0.ne'] at hlog'
  linarith

private theorem eventually_half_card {S : (n : ℕ) → Finset (Cube n)} {r : ℕ → ℕ}
    (hcap : ∀ᶠ n in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
      (2 : ℝ) ^ ((99 / 100 : ℝ) * n)) :
    ∀ᶠ n in atTop, (S n).card ≤ (hammingBall (fun _ : Fin n => false) (n / 2)).card := by
  filter_upwards [hcap, eventually_ge_atTop (100 : ℕ)] with n hcap hn
  have hcard := Finset.card_le_card (subset_neighborhood (S n) (r n))
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ ((99 / 100 : ℝ) * n) ≤ 2 ^ ((n : ℝ) - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hhalf : (2 : ℝ) ^ n ≤
      2 * ((hammingBall (fun _ : Fin n => false) (n / 2)).card : ℝ) := by
    exact_mod_cast half_cube_ball n
  have heq : (2 : ℝ) ^ ((n : ℝ) - 1) = 2 ^ n / 2 := by
    rw [Real.rpow_sub (by norm_num : 0 < (2 : ℝ)), Real.rpow_one, Real.rpow_natCast]
  rw [heq] at hpow
  exact_mod_cast (by
    have hcard' : ((S n).card : ℝ) ≤ ((neighborhood (S n) (r n)).card : ℝ) := by
      exact_mod_cast hcard
    linarith [hcard'.trans (hcap.trans hpow)] :
    ((S n).card : ℝ) ≤ ((hammingBall (fun _ : Fin n => false) (n / 2)).card : ℝ))

theorem eventually_radius_close {S : (n : ℕ) → Finset (Cube n)} {r : ℕ → ℕ}
    (hcap : ∀ᶠ n in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
      (2 : ℝ) ^ ((99 / 100 : ℝ) * n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (S n).Nonempty →
      |(minimumBallRadius n (S n).card : ℝ) / n -
        inverseEntropy (Real.log ((S n).card : ℝ) / n)| ≤ ε := by
  obtain ⟨d, hd, hinv⟩ := inverseEntropy_abs_uniform hε
  obtain ⟨s, hs, hbin⟩ := binEntropy_abs_uniform (show 0 < d / 2 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / s)
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 1) / n < d / 2 := by
    simpa using eventually_log_error 1 0 (show 0 < d / 2 by positivity)
  filter_upwards [eventually_half_card hcap, hlog, eventually_ge_atTop N,
    eventually_gt_atTop (0 : ℕ)] with n hhalf hlog hn hn0 hS
  let R := minimumBallRadius n (S n).card
  let H := Real.log ((S n).card : ℝ) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨hR, hlow, hupp⟩ := minimum_radius_entropy hn0 hS.card_pos hhalf
  have hR' : (2 : ℝ) * (R : ℝ) ≤ n := by exact_mod_cast hR
  have hp : (R : ℝ) / n ∈ Icc 0 (1 / 2) :=
    ⟨by positivity, (div_le_iff₀ hn').mpr (by linarith)⟩
  have hp' : ((R - 1 : ℕ) : ℝ) / n ∈ Icc 0 (1 / 2) :=
    ⟨by positivity, (div_le_iff₀ hn').mpr (by
      have hh : ((R - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
      linarith)⟩
  have hdiff : |(R : ℝ) / n - ((R - 1 : ℕ) : ℝ) / n| ≤ s := by
    have hle : ((R - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
    have hle' : (R : ℝ) ≤ ((R - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show R ≤ R - 1 + 1 by omega)
    have hNs : 1 < (N : ℝ) * s := (div_lt_iff₀ hs).mp hN
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [← sub_div, abs_div, abs_of_pos hn', abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (div_le_iff₀ hn').mpr (by nlinarith)
  have hchange := abs_le.mp (hbin _ hp _ hp' hdiff)
  let T := LawTree.ofLaw (FiniteLaw.uniformSet hS)
  have hH : H ∈ EntropyRange := by
    have h := T.entropy_per_letter_mem hn0
    simpa [T, LawTree.law_ofLaw, FiniteLaw.uniformSet_entropy, H] using h
  have hcompare : |Real.binEntropy ((R : ℝ) / n) - H| ≤ d := by
    apply abs_le.mpr
    have hlo' : Real.binEntropy (((R - 1 : ℕ) : ℝ) / n) ≤
      H + Real.log ((n : ℝ) + 1) / n := by
      dsimp only [H]
      rw [← add_div]
      apply (le_div_iff₀ hn').mpr
      rw [mul_comm, ← sub_le_iff_le_add]
      exact hlow
    have hup' : H ≤ Real.binEntropy ((R : ℝ) / n) + Real.log ((n : ℝ) + 1) / n := by
      apply (div_le_iff₀ hn').mpr
      rw [add_mul, div_mul_cancel₀ _ hn'.ne']
      simpa only [mul_comm] using hupp
    exact ⟨by linarith, by linarith [hchange.2]⟩
  have hb : Real.binEntropy ((R : ℝ) / n) ∈ EntropyRange :=
    ⟨Real.binEntropy_nonneg hp.1 (hp.2.trans (by norm_num)), Real.binEntropy_le_log_two⟩
  have ht := hinv _ hb _ hH hcompare
  rw [LawTree.inverseEntropy_binEntropy hp] at ht
  exact ht

private theorem entropy_level {n : ℕ} (hn : 0 < n) {S : Finset (Cube n)} (hs : S.Nonempty) :
    Real.log (S.card : ℝ) / n ∈ EntropyRange := by
  simpa only [LawTree.law_ofLaw, FiniteLaw.uniformSet_entropy] using
    (LawTree.ofLaw (FiniteLaw.uniformSet hs)).entropy_per_letter_mem hn

private theorem mean_mixed_le_expansion {n r : ℕ} (hn : 0 < n)
    {S : Finset (Cube n)} (hs : S.Nonempty) {b d e : ℝ}
    (hb : b ∈ Ioo 0 (1 / 2)) (hd : 0 < d) (he : 0 < e)
    (h_inv : ∀ t ∈ EntropyRange,
      |t - Real.log (S.card : ℝ) / n| ≤ d →
        inverseEntropy (Real.log (S.card : ℝ) / n) - e ≤ inverseEntropy t)
    (hr : b * (1 - 2 * (inverseEntropy (Real.log (S.card : ℝ) / n) - e)) + e ≤ (r : ℝ) / n) :
    let T := LawTree.ofLaw (FiniteLaw.uniformSet hs)
    T.law.mean (LawTree.pathSum (fun Q _ => Real.binEntropy (biasMix b Q.minority)) T) / n ≤
      Real.log ((neighborhood S r).card : ℝ) / n +
        (Real.log 2 + (8 / d ^ 2 + 1 / e ^ 2) * Real.log 2) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' := (le_div_iff₀ hn').mp hr
  rw [mul_comm] at hr'
  have h := neighborhood_entropy_bound hn hs (Ioo_subset_Icc_self hb) hd he h_inv hr'
  rw [log_cube_card] at h
  have herror : ((n : ℝ) * 8 / ((n : ℝ) * d) ^ 2 + n / ((n : ℝ) * e) ^ 2) *
        ((n : ℝ) * Real.log 2) = (8 / d ^ 2 + 1 / e ^ 2) * Real.log 2 := by
    field_simp [hn'.ne', hd.ne', he.ne']
  rw [herror] at h
  dsimp only
  apply (div_le_iff₀ hn').mpr
  rw [add_mul, div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne']
  simpa only [add_assoc] using h

private theorem entropy_parameters {c a₀ α e a ρ : ℝ}
    (hc : 0 < c) (ha : a ∈ Icc 0 a₀) (hgap : a₀ < α) (hα : α < 1 / 2)
    (hρ : c ≤ ρ) (he : 0 < e) (hemin : 4 * e ≤ min c (α - a₀)) :
    let τ := min ρ (α - a)
    let b := (τ - 2 * e) / (1 - 2 * a)
    b ∈ Icc (min c (α - a₀) / 2) α ∧
      biasMix b a = a + τ - 2 * e ∧
      b * (1 - 2 * (a - e)) + e ≤ ρ := by
  let τ := min ρ (α - a)
  let b := (τ - 2 * e) / (1 - 2 * a)
  have hden : 0 < 1 - 2 * a := by linarith [ha.2]
  have hτ : min c (α - a₀) ≤ τ :=
    le_min ((min_le_left _ _).trans hρ) ((min_le_right _ _).trans (by linarith [ha.2]))
  have hmin : 0 < min c (α - a₀) := lt_min hc (sub_pos.mpr hgap)
  have hlo : 0 ≤ min c (α - a₀) / 2 := (div_pos hmin (by norm_num)).le
  have hb₀ : min c (α - a₀) / 2 ≤ b := by
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_nonneg hlo ha.1]
  have hb₁ : b ≤ α := by
    apply (div_le_iff₀ hden).mpr
    have hτ' : τ ≤ α - a := min_le_right _ _
    nlinarith [mul_nonneg ha.1 (show 0 ≤ 1 - 2 * α by linarith)]
  have hb : b * (1 - 2 * a) = τ - 2 * e := div_mul_cancel₀ _ hden.ne'
  have hr : b * (1 - 2 * (a - e)) + e ≤ ρ := by
    have hτ' : τ ≤ ρ := min_le_left _ _
    nlinarith [mul_nonneg he.le (show 0 ≤ 1 - 2 * b by linarith)]
  refine ⟨⟨hb₀, hb₁⟩, ?_, hr⟩
  unfold biasMix
  linarith

private noncomputable def entropyCap : ℝ := (99 / 100 : ℝ) * Real.log 2

private noncomputable def capRadius : ℝ := inverseEntropy entropyCap

private theorem entropyCap_mem : entropyCap ∈ EntropyRange := by
  have h := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact ⟨by dsimp [entropyCap]; positivity, by dsimp [entropyCap]; linarith⟩

private theorem capRadius_mem : capRadius ∈ Ico 0 (1 / 2) := by
  have h := inverseEntropy_spec entropyCap_mem
  have hle : capRadius ≤ 1 / 2 := by simpa only [capRadius, one_div] using h.1.2
  refine ⟨h.1.1, hle.lt_of_ne ?_⟩
  intro he
  have h' : Real.binEntropy capRadius = entropyCap := h.2
  rw [he, one_div, Real.binEntropy_two_inv] at h'
  have hpos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  dsimp [entropyCap] at h'
  linarith

private theorem radius_under_cap {n r : ℕ} {S : Finset (Cube n)} (hn : 0 < n) (hs : S.Nonempty)
    (hcap : ((neighborhood S r).card : ℝ) ≤ (2 : ℝ) ^ ((99 / 100 : ℝ) * n)) :
    inverseEntropy (Real.log (S.card : ℝ) / n) ∈ Icc 0 capRadius := by
  let H := Real.log (S.card : ℝ) / n
  have hH := inverseEntropy_spec (entropy_level hn hs)
  have hcap' := inverseEntropy_spec entropyCap_mem
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsR : (0 : ℝ) < S.card := by exact_mod_cast hs.card_pos
  have hsub : (S.card : ℝ) ≤ ((neighborhood S r).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (subset_neighborhood S r)
  have hHC : H ≤ entropyCap := by
    apply (div_le_iff₀ hn').mpr
    have h := (Real.log_le_log hsR hsub).trans (log_neighborhood_cap hs hcap)
    simpa only [entropyCap, mul_right_comm] using h
  refine ⟨hH.1.1, ?_⟩
  by_contra! h
  have hmono := Real.binEntropy_strictMonoOn hcap'.1 hH.1 h
  rw [hcap'.2, hH.2] at hmono
  exact (not_lt_of_ge hHC) hmono

private theorem entropyCap_lt_at {α : ℝ} (hα₀ : capRadius < α) (hα : α ≤ 1 / 2) :
    entropyCap < Real.binEntropy α := by
  have h := inverseEntropy_spec entropyCap_mem
  have hm : α ∈ Icc 0 (2 : ℝ)⁻¹ :=
    ⟨capRadius_mem.1.trans hα₀.le, by simpa only [one_div] using hα⟩
  simpa only [h.2] using Real.binEntropy_strictMonoOn h.1 hm hα₀

private theorem log_cap_normalized {n r : ℕ} {S : Finset (Cube n)} (hn : 0 < n) (hs : S.Nonempty)
    (hcap : ((neighborhood S r).card : ℝ) ≤ (2 : ℝ) ^ ((99 / 100 : ℝ) * n)) :
    Real.log ((neighborhood S r).card : ℝ) / n ≤ entropyCap := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ hn').mpr
  simpa only [entropyCap, mul_right_comm] using log_neighborhood_cap hs hcap

private theorem eventually_const_div_lt (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K / n < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact (div_lt_iff₀ hn').mpr (by
    have h := (div_lt_iff₀ hε).mp (hN.trans_le hnN)
    simpa only [mul_comm] using h)

private theorem entropy_jensen_uniform {n : ℕ} (hn : 0 < n)
    {S : Finset (Cube n)} (hs : S.Nonempty) {b : ℝ} (hb : b ∈ Ioo 0 (1 / 2)) :
    let T := LawTree.ofLaw (FiniteLaw.uniformSet hs)
    mixedEntropy b (Real.log (S.card : ℝ) / n) ≤
      T.law.mean (LawTree.pathSum (fun Q _ => Real.binEntropy (biasMix b Q.minority)) T) / n := by
  simpa only [LawTree.law_ofLaw, FiniteLaw.uniformSet_entropy] using
    (LawTree.ofLaw (FiniteLaw.uniformSet hs)).mixed_entropy_jensen hb hn

theorem eventually_radius_plus_expansion {S : (n : ℕ) → Finset (Cube n)} {r : ℕ → ℕ}
    {c α : ℝ} (hc : 0 < c) (hα₀ : capRadius < α) (hα : α < 1 / 2)
    (hr : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ r n)
    (hcap : ∀ᶠ n in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
      (2 : ℝ) ^ ((99 / 100 : ℝ) * n)) :
    ∀ᶠ n in atTop, (S n).Nonempty →
      inverseEntropy (Real.log ((S n).card : ℝ) / n) + (r n : ℝ) / n < α := by
  let e := min c (α - capRadius) / 8
  have hmin : 0 < min c (α - capRadius) := lt_min hc (sub_pos.mpr hα₀)
  have he : 0 < e := div_pos hmin (by norm_num)
  have hemin : 4 * e ≤ min c (α - capRadius) := by dsimp [e]; linarith
  have heα : capRadius < α - 2 * e := by
    have := min_le_right c (α - capRadius)
    dsimp [e]
    linarith
  have het : entropyCap < Real.binEntropy (α - 2 * e) :=
    entropyCap_lt_at heα (by linarith)
  obtain ⟨d, hd, hinv⟩ := inverseEntropy_abs_uniform he
  let K := Real.log 2 + (8 / d ^ 2 + 1 / e ^ 2) * Real.log 2
  filter_upwards [eventually_const_div_lt K (sub_pos.mpr het), hr, hcap,
    eventually_gt_atTop (0 : ℕ)] with n hK hr hcap hn hs
  let a := inverseEntropy (Real.log ((S n).card : ℝ) / n)
  let ρ := (r n : ℝ) / n
  let τ := min ρ (α - a)
  let b := (τ - 2 * e) / (1 - 2 * a)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := radius_under_cap hn hs hcap
  have hρ : c ≤ ρ := (le_div_iff₀ hn').mpr hr
  obtain ⟨hb, hmix, hdist⟩ := entropy_parameters hc ha hα₀ hα hρ he hemin
  have hb' : b ∈ Ioo 0 (1 / 2) :=
    ⟨(div_pos hmin (by norm_num : (0 : ℝ) < 2)).trans_le hb.1,
      hb.2.trans_lt hα⟩
  have hu t (ht : t ∈ EntropyRange) (ht' : |t - Real.log ((S n).card : ℝ) / n| ≤ d) :
      a - e ≤ inverseEntropy t := by
    have hh := (abs_le.mp (hinv t ht _ (entropy_level hn hs) ht')).1
    dsimp [a]
    linarith
  have hj := (entropy_jensen_uniform hn hs hb').trans
    (mean_mixed_le_expansion hn hs hb' hd he hu hdist)
  by_contra! hbad
  have hτ : τ = α - a := min_eq_right (by linarith)
  have hm : biasMix b a = α - 2 * e := by
    change biasMix b a = a + τ - 2 * e at hmix
    rw [hmix, hτ]
    ring
  change Real.binEntropy (biasMix b a) ≤ _ at hj
  rw [hm] at hj
  have hce := log_cap_normalized hn hs hcap
  change K / (n : ℝ) < _ at hK
  change Real.binEntropy (α - 2 * e) ≤ _ + K / n at hj
  linarith

private theorem eventually_jensen_gap {S : (n : ℕ) → Finset (Cube n)} {r : ℕ → ℕ}
    {c α C : ℝ} (hc : 0 < c) (hC : 0 < C) (hα₀ : capRadius < α) (hα : α < 1 / 2)
    (d₀ : ℕ) (hr : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ r n)
    (hcap : ∀ᶠ n in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
      (2 : ℝ) ^ ((99 / 100 : ℝ) * n))
    (hnear : ∀ᶠ n in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
      C * (n : ℝ) ^ d₀ * (minimumNeighborhood n (S n).card (r n) : ℝ))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ hs : (S n).Nonempty,
      ∃ b ∈ Icc (min c (α - capRadius) / 2) α,
      let T := LawTree.ofLaw (FiniteLaw.uniformSet hs)
      T.law.mean (LawTree.pathSum (fun Q _ => Real.binEntropy (biasMix b Q.minority)) T) / n -
        mixedEntropy b (Real.log ((S n).card : ℝ) / n) ≤ η := by
  obtain ⟨s, hs, hent⟩ := binEntropy_abs_uniform (show 0 < η / 2 by positivity)
  let e := min s (min c (α - capRadius)) / 8
  have hmin : 0 < min c (α - capRadius) := lt_min hc (sub_pos.mpr hα₀)
  have he : 0 < e := div_pos (lt_min hs hmin) (by norm_num)
  have hemin : 4 * e ≤ min c (α - capRadius) := by
    have := min_le_right s (min c (α - capRadius))
    dsimp [e]
    linarith
  have hes : 2 * e ≤ s / 2 := by
    have := min_le_left s (min c (α - capRadius))
    dsimp [e]
    linarith
  obtain ⟨d, hd, hinv⟩ := inverseEntropy_abs_uniform he
  let K := Real.log 2 + (8 / d ^ 2 + 1 / e ^ 2) * Real.log 2
  let ε := min (s / 2) ((1 / 2 - α) / 2)
  have hε : 0 < ε := lt_min (div_pos hs (by norm_num)) (div_pos (sub_pos.mpr hα) (by norm_num))
  filter_upwards [eventually_radius_plus_expansion hc hα₀ hα hr hcap,
    eventually_radius_close hcap hε, eventually_log_error C d₀ (show 0 < η / 4 by positivity),
    eventually_const_div_lt K (show 0 < η / 4 by positivity), hr, hcap, hnear,
    eventually_gt_atTop (0 : ℕ)] with n hinside hclose hlog hK hr hcap hnear hn hS
  let a := inverseEntropy (Real.log ((S n).card : ℝ) / n)
  let ρ := (r n : ℝ) / n
  let R := minimumBallRadius n (S n).card
  let b := (ρ - 2 * e) / (1 - 2 * a)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := radius_under_cap hn hS hcap
  have hρ : c ≤ ρ := (le_div_iff₀ hn').mpr hr
  have hin : a + ρ < α := hinside hS
  obtain ⟨hb, hmix, hdist⟩ := entropy_parameters hc ha hα₀ hα hρ he hemin
  have ht : min ρ (α - a) = ρ := min_eq_left (by linarith)
  let b' := (min ρ (α - a) - 2 * e) / (1 - 2 * a)
  change b' ∈ Icc (min c (α - capRadius) / 2) α at hb
  change biasMix b' a = a + min ρ (α - a) - 2 * e at hmix
  change b' * (1 - 2 * (a - e)) + e ≤ ρ at hdist
  have hb_eq : b' = b := by dsimp only [b', b]; rw [ht]
  rw [hb_eq] at hb hmix hdist
  rw [ht] at hmix
  have hb' : b ∈ Ioo 0 (1 / 2) :=
    ⟨(div_pos hmin (by norm_num : (0 : ℝ) < 2)).trans_le hb.1,
      hb.2.trans_lt hα⟩
  have hu t (ht : t ∈ EntropyRange) (ht' : |t - Real.log ((S n).card : ℝ) / n| ≤ d) :
      a - e ≤ inverseEntropy t := by
    have hh := (abs_le.mp (hinv t ht _ (entropy_level hn hS) ht')).1
    dsimp [a]
    linarith
  have hclose' : |(R : ℝ) / n - a| ≤ ε := hclose hS
  have hεs : ε ≤ s / 2 := min_le_left _ _
  have hεα : ε ≤ (1 / 2 - α) / 2 := min_le_right _ _
  have hx : (R : ℝ) / n + ρ ∈ Icc 0 (1 / 2) := by
    refine ⟨by dsimp [ρ]; positivity, ?_⟩
    linarith [(abs_le.mp hclose').2]
  have hhalf : 2 * (R + r n) ≤ n := by
    have hh := hx.2
    dsimp only [ρ] at hh
    rw [← add_div, ← Nat.cast_add] at hh
    have hh := (div_le_iff₀ hn').mp hh
    have hh' : (2 : ℝ) * ((R + r n : ℕ) : ℝ) ≤ n := by linarith
    exact_mod_cast hh'
  have hy : a + ρ - 2 * e ∈ Icc 0 (1 / 2) := by
    have hmin : min c (α - capRadius) ≤ c := min_le_left _ _
    exact ⟨by linarith [ha.1], by linarith⟩
  have hstep : |((R : ℝ) / n + ρ) - (a + ρ - 2 * e)| ≤ s := by
    obtain ⟨hl, hu⟩ := abs_le.mp hclose'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff := (abs_le.mp (hent _ hx _ hy hstep)).2
  have hlog' := (expansion_log_upper hn hS hC d₀ hnear hhalf)
  have hupp : Real.log ((neighborhood (S n) (r n)).card : ℝ) / n ≤
        Real.binEntropy ((R : ℝ) / n + ρ) +
        (Real.log C + (d₀ : ℝ) * Real.log n + Real.log (n + 1)) / n := by
    apply (div_le_iff₀ hn').mpr
    rw [add_mul, div_mul_cancel₀ _ hn'.ne']
    simpa only [Nat.cast_add, add_div, ρ, mul_comm] using hlog'
  refine ⟨b, hb, ?_⟩
  have hbound := mean_mixed_le_expansion hn hS hb' hd he hu hdist
  change _ / (n : ℝ) ≤ _ / (n : ℝ) + K / n at hbound
  change _ - Real.binEntropy (biasMix b a) ≤ η
  rw [show biasMix b a = a + ρ - 2 * e from hmix]
  linarith

/-- Uniformly in increasing dimensions, the minority probabilities along
the reveal path concentrate at the inverse entropy per coordinate. -/
theorem eventually_small_node_dispersion {S : (n : ℕ) → Finset (Cube n)} {r : ℕ → ℕ}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (d₀ : ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ r n)
    (hcap : ∀ᶠ n in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
      (2 : ℝ) ^ ((99 / 100 : ℝ) * n))
    (hnear : ∀ᶠ n in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
      C * (n : ℝ) ^ d₀ * (minimumNeighborhood n (S n).card (r n) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ hs : (S n).Nonempty,
      let T := LawTree.ofLaw (FiniteLaw.uniformSet hs)
      let a := inverseEntropy (Real.log ((S n).card : ℝ) / n)
      T.law.mean (LawTree.pathSum (fun Q _ => |Q.minority - a|) T) ≤ ε * n := by
  obtain ⟨α, hα₀, hα⟩ := exists_between capRadius_mem.2
  obtain ⟨s, hs, hinv⟩ := inverseEntropy_abs_uniform (show 0 < ε / 2 by positivity)
  let lo := min c (α - capRadius) / 2
  have hlo : 0 < lo := div_pos (lt_min hc (sub_pos.mpr hα₀)) (by norm_num)
  obtain ⟨K, hK, hdisp⟩ := entropy_dispersion_bound hlo hα (show 0 < ε * s / 2 by positivity)
  filter_upwards [eventually_jensen_gap hc hC hα₀ hα d₀ hr hcap hnear
    (show 0 < ε * s / (2 * K) by positivity), eventually_gt_atTop (0 : ℕ)] with n hgap hn hS
  obtain ⟨b, hb, hgap⟩ := hgap hS
  let T := LawTree.ofLaw (FiniteLaw.uniformSet hS)
  let P := T.nodeSample hn
  let H := Real.log ((S n).card : ℝ) / n
  let a := inverseEntropy H
  let f := fun wi : Word Bool n × Fin n => (T.nodeLaw wi.1 wi.2).entropy
  have hH : H ∈ EntropyRange := entropy_level hn hS
  have hf (wi) : f wi ∈ EntropyRange := by
    have hm := (T.nodeLaw wi.1 wi.2).minority_mem
    change (T.nodeLaw wi.1 wi.2).entropy ∈ _
    rw [FiniteLaw.minority_entropy]
    exact ⟨Real.binEntropy_nonneg hm.1 (hm.2.trans (by norm_num)), Real.binEntropy_le_log_two⟩
  have hav : P.mean f = H := by
    change (T.nodeSample hn).mean (fun wi => (T.nodeLaw wi.1 wi.2).entropy) = _
    rw [LawTree.nodeSample_mean T hn (fun Q _ => Q.entropy), LawTree.mean_conditionalEntropy]
    simp only [T, H, LawTree.law_ofLaw, FiniteLaw.uniformSet_entropy]
  have hmixed : P.mean (mixedEntropy b ∘ f) =
      T.law.mean (LawTree.pathSum (fun Q _ => Real.binEntropy (biasMix b Q.minority)) T) / n := by
    rw [← LawTree.nodeSample_mean T hn (fun Q _ => Real.binEntropy (biasMix b Q.minority))]
    apply P.mean_congr
    intro wi _
    change mixedEntropy b (T.nodeLaw wi.1 wi.2).entropy =
      Real.binEntropy (biasMix b (T.nodeLaw wi.1 wi.2).minority)
    rw [FiniteLaw.minority_entropy, mixedEntropy, LawTree.inverseEntropy_binEntropy
      (T.nodeLaw wi.1 wi.2).minority_mem]
  have haMean : P.mean (fun x => |f x - H|) ≤ ε * s := by
    have h := hdisp b hb P f hf
    rw [hav, hmixed] at h
    have hh := mul_le_mul_of_nonneg_left hgap hK.le
    change K * (_ - _) ≤ _ at hh
    have heq : K * (ε * s / (2 * K)) = ε * s / 2 := by field_simp
    rw [heq] at hh
    linarith
  have hp (wi : Word Bool n × Fin n) :
      |(T.nodeLaw wi.1 wi.2).minority - a| ≤ ε / 2 + |f wi - H| / (2 * s) := by
    have hm := (T.nodeLaw wi.1 wi.2).minority_mem
    have ha := (inverseEntropy_spec hH).1
    by_cases h : |f wi - H| ≤ s
    · have hh := hinv (f wi) (hf wi) H hH h
      change |inverseEntropy (T.nodeLaw wi.1 wi.2).entropy - a| ≤ ε / 2 at hh
      rw [FiniteLaw.minority_entropy, LawTree.inverseEntropy_binEntropy hm] at hh
      exact hh.trans (le_add_of_nonneg_right (by positivity))
    · have hh : |(T.nodeLaw wi.1 wi.2).minority - a| ≤ 1 / 2 :=
        abs_le.mpr ⟨by dsimp [a]; linarith [hm.1, ha.2],
          by dsimp [a]; linarith [hm.2, ha.1]⟩
      have hh' : (1 / 2 : ℝ) ≤ |f wi - H| / (2 * s) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith [le_of_not_ge h])
      exact hh.trans (hh'.trans (le_add_of_nonneg_left (by positivity)))
  have hmean := P.mean_mono hp
  simp only [FiniteLaw.mean_add, FiniteLaw.mean_const] at hmean
  have hdiv : P.mean (fun x => |f x - H| / (2 * s)) =
      P.mean (fun x => |f x - H|) / (2 * s) := by
    simp only [FiniteLaw.mean, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [hdiv] at hmean
  have hs' : 0 < 2 * s := by positivity
  have hu := div_le_div_of_nonneg_right haMean hs'.le
  have heq : ε * s / (2 * s) = ε / 2 := by field_simp
  rw [heq] at hu
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change T.law.mean (LawTree.pathSum (fun Q _ => |Q.minority - a|) T) ≤ _
  apply (div_le_iff₀ hn').mp
  rw [← LawTree.nodeSample_mean T hn (fun Q _ => |Q.minority - a|)]
  linarith

end HarperStability

open scoped BigOperators

namespace HarperStability.FiniteLaw

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem conditionalMean_injective_comp (P : FiniteLaw A) (g : A → B)
    (h : B → C) (hh : Function.Injective h) (f : A → ℝ) (b : B) :
    P.conditionalMean (h ∘ g) f (h b) = P.conditionalMean g f b := by
  classical
  simp only [conditionalMean, map_mass, Function.comp_apply, hh.eq_iff]

/-- The law at a node can be conditioned again by conditioning its tail
law. The positive first-letter factor cancels from the two fiber sums. -/
theorem conditionalMean_joinWord {n : ℕ} (P : FiniteLaw A)
    (Q : A → FiniteLaw (Word A n)) (g : Word A n → B) (f : Word A n → ℝ)
    {a : A} (ha : P.mass a ≠ 0) (b : B) :
    (P.joinWord Q).conditionalMean
      (fun w => (w 0, g (Fin.tail w))) (fun w => f (Fin.tail w)) (a, b) =
        (Q a).conditionalMean g f b := by
  classical
  have hn (F : Word A n → ℝ) :
      (∑ w : Word A (n + 1),
        if (w 0, g (Fin.tail w)) = (a,b) then
          (P.joinWord Q).mass w * F (Fin.tail w) else 0) =
        P.mass a * ∑ z, if g z = b then (Q a).mass z * F z else 0 := by
    rw [sum_words_succ]
    simp only [Fin.cons_zero, Fin.tail_cons, joinWord_mass, Prod.mk.injEq]
    rw [Finset.sum_eq_single a]
    · simp only [true_and, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : g z = b <;> simp [hz, mul_assoc]
    · intro a' _ h
      simp [h]
    · simp
  have hd : ((P.joinWord Q).map (fun w => (w 0, g (Fin.tail w)))).mass (a, b) =
      P.mass a * ((Q a).map g).mass b := by
    simp only [map_mass, sum_words_succ, Fin.cons_zero, Fin.tail_cons,
      joinWord_mass, Prod.mk.injEq]
    rw [Finset.sum_eq_single a]
    · simp only [true_and, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : g z = b <;> simp [hz]
    · intro a' _ h
      simp [h]
    · simp
  simp only [conditionalMean]
  rw [hn f, hd, mul_div_mul_left _ _ ha]

end HarperStability.FiniteLaw

open scoped BigOperators

namespace HarperStability

def observeSet {n : ℕ} (J : Finset (Fin n)) (w : Word Bool n) : J → Bool :=
  fun j => w j

private def appendObservation {n : ℕ} (J : Finset (Fin n)) (i : Fin n)
    (p : (J → Bool) × Bool) : ↥(insert i J : Finset (Fin n)) → Bool :=
  fun j => if hj : j.val ∈ J then p.1 ⟨j, hj⟩ else p.2

private theorem appendObservation_injective {n : ℕ} {J : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ J) : Function.Injective (appendObservation J i) := by
  intro p q hp
  apply Prod.ext
  · funext j
    have h := congrFun hp ⟨j, Finset.mem_insert_of_mem j.2⟩
    simpa [appendObservation, j.2] using h
  · have h := congrFun hp ⟨i, Finset.mem_insert_self i J⟩
    simpa [appendObservation, hi] using h

private theorem observeSet_insert {n : ℕ} {J : Finset (Fin n)} {i : Fin n} :
    observeSet (insert i J) =
      appendObservation J i ∘ (fun w : Word Bool n => (observeSet J w, w i)) := by
  funext w j
  simp only [Function.comp_apply, appendObservation]
  split
  · rfl
  · rename_i hj
    have heq : j.val = i := (Finset.mem_insert.mp j.2).resolve_right hj
    exact congrArg w heq

namespace FiniteLaw

theorem conditionalMean_observeSet_insert {n : ℕ} (P : FiniteLaw (Word Bool n))
    {J : Finset (Fin n)} {i : Fin n} (hi : i ∉ J) (f : Word Bool n → ℝ) (w : Word Bool n) :
    P.conditionalMean (observeSet (insert i J)) f (observeSet (insert i J) w) =
      P.conditionalMean (fun z => (observeSet J z, z i)) f (observeSet J w, w i) := by
  rw [observeSet_insert, Function.comp_apply]
  exact P.conditionalMean_injective_comp _ _ (appendObservation_injective hi) _ _

/-- The prediction-energy increment when one new cube coordinate is observed. -/
theorem observeSet_energy_increment {n : ℕ} (P : FiniteLaw (Word Bool n))
    {J : Finset (Fin n)} {i : Fin n} (hi : i ∉ J) (f : Word Bool n → ℝ) :
    let pred := fun k w => P.conditionalMean (observeSet k) f (observeSet k w)
    P.mean (fun w => (pred (insert i J) w - pred J w) ^ 2) =
      P.mean (fun w => (pred (insert i J) w) ^ 2) -
        P.mean (fun w => (pred J w) ^ 2) := by
  dsimp only
  simp only [conditionalMean_observeSet_insert P hi]
  exact P.conditionalMean_energy_increment (fun w => (observeSet J w, w i)) Prod.fst f

end FiniteLaw
end HarperStability

open scoped BigOperators

namespace HarperStability.FiniteLaw

variable {A I : Type*} [Fintype A] [Fintype I]

theorem mean_sum (P : FiniteLaw A) (f : I → A → ℝ) :
    P.mean (fun a => ∑ i, f i a) = ∑ i, P.mean (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

/-- Turn a coordinatewise covariance bound into a bound for the
second moment of the total deviation. -/
theorem sum_variance_le (P : FiniteLaw A) (D : I → A → ℝ) (q : I → I → ℝ)
    (hq : ∀ i j, 0 ≤ q i j)
    (hcov : ∀ i j, |P.mean (fun a => D i a * D j a)| ≤ Real.sqrt (q i j)) :
    P.mean (fun a => (∑ i, D i a) ^ 2) ≤
      (Fintype.card I : ℝ) * Real.sqrt (∑ i, ∑ j, q i j) := by
  have he : P.mean (fun a => (∑ i, D i a) ^ 2) =
      ∑ i, ∑ j, P.mean (fun a => D i a * D j a) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mean_sum]
    rw [Finset.sum_comm]
  rw [he]
  have hp : (∑ i, ∑ j, P.mean (fun a => D i a * D j a)) ≤
      ∑ i, ∑ j, Real.sqrt (q i j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (le_abs_self _).trans (hcov i j)
  refine hp.trans ?_
  have hS := Real.sum_sqrt_mul_sqrt_le (s := Finset.univ)
    (f := fun _ : I × I => 1) (g := fun p => q p.1 p.2)
    (fun _ => zero_le_one) (fun p => hq p.1 p.2)
  have hprod :
      (∑ _p : I × I, (1 : ℝ)) = (Fintype.card I : ℝ) ^ 2 := by
    simp [Fintype.card_prod, Nat.cast_mul, pow_two, nsmul_eq_mul]
  rw [hprod, Real.sqrt_sq (by positivity)] at hS
  simpa only [Real.sqrt_one, one_mul, Fintype.sum_prod_type] using hS

end HarperStability.FiniteLaw

open scoped BigOperators

namespace HarperStability

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Accumulate the scores of successive new coordinates along a fixed reveal order. -/
def revealScore (f : Finset I → I → ℝ) (J : Finset I) : List I → ℝ
  | [] => 0
  | i :: rest => f J i + revealScore f (insert i J) rest

/-- A greedy prefix supplies a conditioning set with a small average
score if every reveal order has bounded total score. -/
theorem small_average_prefix (f : Finset I → I → ℝ) {m : ℕ} {M : ℝ}
    (hm : 0 < m)
    (hpath : ∀ l : List I, l.Nodup → l.length = m → revealScore f ∅ l ≤ M) :
    ∃ J : Finset I, J.card < m ∧
      (∑ i ∈ Jᶜ, f J i) ≤ (Jᶜ.card : ℝ) * (M / m) := by
  classical
  by_contra! hbad
  have hchoice (J : Finset I) (hJ : J.card < m) :
      ∃ i ∉ J, M / m < f J i := by
    by_contra! h
    have hsum : (∑ i ∈ Jᶜ, f J i) ≤ ∑ _i ∈ Jᶜ, M / m :=
      Finset.sum_le_sum fun i hi => h i (Finset.mem_compl.mp hi)
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    exact (not_lt_of_ge hsum) (hbad J hJ)
  have hbuild (k : ℕ) (J : Finset I) (hJ : J.card + k ≤ m) :
      ∃ l : List I, l.Nodup ∧ (∀ i ∈ l, i ∉ J) ∧ l.length = k ∧
        (k : ℝ) * (M / m) ≤ revealScore f J l ∧
        (0 < k → (k : ℝ) * (M / m) < revealScore f J l) := by
    induction k generalizing J with
    | zero =>
      exact ⟨[], by simp, by simp, rfl, by simp [revealScore], by simp⟩
    | succ k ih =>
      obtain ⟨i, hi, hfi⟩ := hchoice J (by omega)
      have hc : (insert i J).card = J.card + 1 := Finset.card_insert_of_notMem hi
      obtain ⟨l, hl, hmem, hlen, hscore, _⟩ := ih (insert i J) (by omega)
      have hix : i ∉ l := fun h => hmem i h (Finset.mem_insert_self i J)
      have hs : ((k + 1 : ℕ) : ℝ) * (M / m) < revealScore f J (i :: l) := by
        simp only [Nat.cast_succ, revealScore]
        linarith
      refine ⟨i :: l, List.nodup_cons.mpr ⟨hix, hl⟩, ?_, by simp [hlen], hs.le,
        fun _ => hs⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact fun hj' => hmem j hj (Finset.mem_insert_of_mem hj')
  obtain ⟨l, hl, _, hlen, _, hlt⟩ := hbuild m ∅ (by simp)
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have heq : (m : ℝ) * (M / m) = M := by field_simp
  have h := hlt hm
  rw [heq] at h
  exact (not_lt_of_ge (hpath l hl hlen)) h

end HarperStability

open Set
open scoped BigOperators

namespace HarperStability

open OMA.S_mo_391380 FiniteLaw

variable {n : ℕ}

noncomputable def bitPrediction (P : FiniteLaw (Cube n)) (J : Finset (Fin n))
    (i : Fin n) (z : J → Bool) : ℝ :=
  P.conditionalMean (observeSet J) (fun w => bitValue (w i)) z

theorem bitPrediction_mem (P : FiniteLaw (Cube n)) (J : Finset (Fin n)) (i : Fin n)
    (z : J → Bool) : bitPrediction P J i z ∈ Icc 0 1 :=
  P.conditionalMean_mem _ (fun w => bitValue_mem (w i)) z

noncomputable def minorityPrediction (p : ℝ) : ℝ := min p (1 - p)

noncomputable def revealError (P : FiniteLaw (Cube n)) (a : ℝ)
    (J : Finset (Fin n)) (i : Fin n) : ℝ :=
  P.mean (fun w => |minorityPrediction (bitPrediction P J i (observeSet J w)) - a|)

noncomputable def coordinateEnergy (P : FiniteLaw (Cube n)) (J : Finset (Fin n)) (i : Fin n) : ℝ :=
  P.mean (fun w => (bitPrediction P J i (observeSet J w)) ^ 2)

noncomputable def predictionEnergy (P : FiniteLaw (Cube n)) (J : Finset (Fin n)) : ℝ :=
  (∑ j, coordinateEnergy P J j) / n

noncomputable def predictionChange (P : FiniteLaw (Cube n)) (J : Finset (Fin n))
    (i j : Fin n) : ℝ :=
  P.mean (fun w => (bitPrediction P (insert i J) j (observeSet (insert i J) w) -
    bitPrediction P J j (observeSet J w)) ^ 2)

noncomputable def revealGain (P : FiniteLaw (Cube n)) (J : Finset (Fin n)) (i : Fin n) : ℝ :=
  (∑ j, predictionChange P J i j) / n

theorem revealError_nonneg (P : FiniteLaw (Cube n)) (a : ℝ) (J : Finset (Fin n)) (i : Fin n) :
    0 ≤ revealError P a J i :=
  P.mean_nonneg _ fun _ => abs_nonneg _

theorem predictionChange_nonneg (P : FiniteLaw (Cube n)) (J : Finset (Fin n)) (i j : Fin n) :
    0 ≤ predictionChange P J i j :=
  P.mean_nonneg _ fun _ => sq_nonneg _

theorem revealGain_nonneg (P : FiniteLaw (Cube n)) (J : Finset (Fin n)) (i : Fin n) :
    0 ≤ revealGain P J i :=
  div_nonneg (Finset.sum_nonneg fun j _ => predictionChange_nonneg P J i j) (by positivity)

theorem revealGain_eq (P : FiniteLaw (Cube n)) {J : Finset (Fin n)} {i : Fin n} (hi : i ∉ J) :
    revealGain P J i = predictionEnergy P (insert i J) - predictionEnergy P J := by
  simp only [revealGain, predictionEnergy, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact P.observeSet_energy_increment hi (fun w => bitValue (w j))

theorem predictionEnergy_mem (P : FiniteLaw (Cube n)) (J : Finset (Fin n)) :
    predictionEnergy P J ∈ Icc 0 1 := by
  have hc (i : Fin n) : coordinateEnergy P J i ∈ Icc 0 1 := by
    refine ⟨P.mean_nonneg _ (fun w => sq_nonneg _), ?_⟩
    rw [← P.mean_const 1]
    apply P.mean_mono
    intro w
    have h := bitPrediction_mem P J i (observeSet J w)
    exact (sq_le_sq' (by linarith [h.1] : (-1 : ℝ) ≤ _) h.2).trans_eq (by norm_num)
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hc i).1) (by positivity), ?_⟩
  by_cases hn : n = 0
  · simp [predictionEnergy, hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (div_le_iff₀ hn').mpr
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc i).2)

theorem revealGain_path_le (P : FiniteLaw (Cube n)) {J : Finset (Fin n)} {l : List (Fin n)}
    (hl : l.Nodup) (hJ : ∀ i ∈ l, i ∉ J) :
    revealScore (revealGain P) J l ≤ 1 - predictionEnergy P J := by
  induction l generalizing J with
  | nil =>
    exact sub_nonneg.mpr (predictionEnergy_mem P J).2
  | cons i l ih =>
    have hi : i ∉ J := hJ i (by simp)
    have hlt := List.nodup_cons.mp hl
    have hrest : ∀ j ∈ l, j ∉ insert i J := by
      intro j hj hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact hlt.1 hj
      · exact hJ j (List.mem_cons_of_mem _ hj) hmem
    have h := ih hlt.2 hrest
    simp only [revealScore, revealGain_eq P hi]
    linarith

private noncomputable def majority (P : FiniteLaw (Cube n)) (J : Finset (Fin n))
    (z : J → Bool) (i : Fin n) : Bool := by
  classical
  exact decide (1 / 2 ≤ bitPrediction P J i z)

private noncomputable def majoritySign (P : FiniteLaw (Cube n)) (J : Finset (Fin n))
    (i : Fin n) (z : J → Bool) : ℝ :=
  if majority P J z i then -1 else 1

private theorem majoritySign_abs (P : FiniteLaw (Cube n)) (J : Finset (Fin n))
    (i : Fin n) (z : J → Bool) : |majoritySign P J i z| ≤ 1 := by
  cases h : majority P J z i <;> simp [majoritySign, h]

private noncomputable def mismatchResidual (P : FiniteLaw (Cube n)) (J : Finset (Fin n))
    (i : Fin n) (w : Cube n) : ℝ :=
  if i ∈ J then 0 else
    majoritySign P J i (observeSet J w) *
      (bitValue (w i) - bitPrediction P J i (observeSet J w))

private noncomputable def predictedMismatch (P : FiniteLaw (Cube n)) (J : Finset (Fin n))
    (w : Cube n) : ℝ :=
  ∑ i ∈ Jᶜ, minorityPrediction (bitPrediction P J i (observeSet J w))

private theorem mismatch_eq (P : FiniteLaw (Cube n)) (J : Finset (Fin n)) (w : Cube n) :
    (hammingDist (modalCenter J (majority P J) (observeSet J w)) w : ℝ) =
      predictedMismatch P J w + ∑ i, mismatchResidual P J i w := by
  classical
  have hdist : (hammingDist (modalCenter J (majority P J) (observeSet J w)) w : ℝ) =
      ∑ i, if modalCenter J (majority P J) (observeSet J w) i = w i then 0 else 1 := by
    rw [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  rw [hdist, predictedMismatch]
  have hsum : (∑ i ∈ Jᶜ, minorityPrediction (bitPrediction P J i (observeSet J w))) =
      ∑ i, if i ∈ J then 0 else minorityPrediction (bitPrediction P J i (observeSet J w)) := by
    have hfilter : Jᶜ = Finset.univ.filter (fun i => i ∉ J) := by ext i; simp
    rw [hfilter, Finset.sum_filter]
    simp
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [modalCenter, observeSet, hi, mismatchResidual]
  have hs : majority P J (observeSet J w) i = true ↔
      1 / 2 ≤ bitPrediction P J i (observeSet J w) := by
    simp [majority]
  by_cases h : 1 / 2 ≤ bitPrediction P J i (observeSet J w)
  · have hm := hs.mpr h
    have hmin : 1 - bitPrediction P J i (observeSet J w) ≤
        bitPrediction P J i (observeSet J w) := by linarith
    cases hw : w i <;>
      simp [modalCenter, hi, hm, hw, mismatchResidual, majoritySign, minorityPrediction,
        min_eq_right hmin, bitValue]
  · have hm : majority P J (observeSet J w) i = false :=
      Bool.eq_false_iff.mpr (fun hh => h (hs.mp hh))
    have hmin : bitPrediction P J i (observeSet J w) ≤
        1 - bitPrediction P J i (observeSet J w) := by linarith
    cases hw : w i <;>
      simp [modalCenter, hi, hm, hw, mismatchResidual, majoritySign, minorityPrediction,
        min_eq_left hmin, bitValue]

private theorem residual_covariance (P : FiniteLaw (Cube n)) (J : Finset (Fin n))
    (i j : Fin n) :
    |P.mean (fun w => mismatchResidual P J i w * mismatchResidual P J j w)| ≤
      Real.sqrt (if i ∈ J then 0 else predictionChange P J i j) := by
  by_cases hi : i ∈ J
  · simp [mismatchResidual, hi, P.mean_const]
  by_cases hj : j ∈ J
  · simp [mismatchResidual, hj, P.mean_const]
  have h := P.covariance_le_prediction_change (observeSet J) (fun w => w i) (fun w => w j)
    (majoritySign P J i) (majoritySign P J j) (majoritySign_abs P J i) (majoritySign_abs P J j)
  change |P.mean (fun w =>
      majoritySign P J i (observeSet J w) * (bitValue (w i) - bitPrediction P J i (observeSet J w)) *
        (majoritySign P J j (observeSet J w) * (bitValue (w j) - bitPrediction P J j (observeSet J w))))| ≤
    Real.sqrt (P.mean (fun w =>
    (P.conditionalMean (fun z => (observeSet J z, z i)) (fun z => bitValue (z j))
      (observeSet J w, w i) - bitPrediction P J j (observeSet J w)) ^ 2)) at h
  simp only [← P.conditionalMean_observeSet_insert hi (fun z => bitValue (z j))] at h
  simpa only [mismatchResidual, if_neg hi, if_neg hj, predictionChange, bitPrediction] using h

private theorem mean_div (P : FiniteLaw (Cube n)) (f : Cube n → ℝ) (c : ℝ) :
    P.mean (fun w => f w / c) = P.mean f / c := by
  simp only [FiniteLaw.mean, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

private theorem mean_finset_sum (P : FiniteLaw (Cube n)) (J : Finset (Fin n))
    (f : Fin n → Cube n → ℝ) :
    P.mean (fun w => ∑ i ∈ J, f i w) = ∑ i ∈ J, P.mean (f i) := by
  simp only [FiniteLaw.mean, Finset.mul_sum]
  exact Finset.sum_comm

private theorem residual_variance {n : ℕ} (hn : 0 < n) (P : FiniteLaw (Cube n))
    (J : Finset (Fin n)) {t : ℝ}
    (hJ : (∑ i ∈ Jᶜ, revealGain P J i) ≤ n * t) :
    P.mean (fun w => ((∑ i, mismatchResidual P J i w) / n) ^ 2) ≤ Real.sqrt t := by
  let q := fun i j => if i ∈ J then 0 else predictionChange P J i j
  have hq i j : 0 ≤ q i j := by
    dsimp [q]
    split
    · rfl
    · exact predictionChange_nonneg P J i j
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ i, ∑ j, q i j) = (n : ℝ) * (∑ i ∈ Jᶜ, revealGain P J i) := by
    simp only [revealGain, Finset.mul_sum]
    have hfilter : Jᶜ = Finset.univ.filter (fun i => i ∉ J) := by ext i; simp
    rw [hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ J
    · simp [q, hi]
    · simp [q, hi, mul_div_cancel₀ _ hnR.ne']
  have hsum' : (∑ i, ∑ j, q i j) ≤ (n : ℝ) ^ 2 * t := by
    rw [hsum, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left hJ hnR.le
  have hsqrt : Real.sqrt (∑ i, ∑ j, q i j) ≤ (n : ℝ) * Real.sqrt t := by
    exact (Real.sqrt_le_sqrt hsum').trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnR.le])
  have hv := P.sum_variance_le (mismatchResidual P J) q hq (residual_covariance P J)
  have hv' : P.mean (fun w => (∑ i, mismatchResidual P J i w) ^ 2) ≤
      (n : ℝ) ^ 2 * Real.sqrt t := by
    simpa [pow_two, mul_assoc] using hv.trans (mul_le_mul_of_nonneg_left hsqrt
      (show 0 ≤ (Fintype.card (Fin n) : ℝ) by positivity))
  simp only [div_pow, mean_div]
  apply (div_le_iff₀ (sq_pos_of_pos hnR)).mpr
  simpa only [mul_comm] using hv'

private theorem expected_mismatch_error (P : FiniteLaw (Cube n)) (J : Finset (Fin n))
    (a : ℝ) (w : Cube n) (ha : 0 ≤ a) :
    predictedMismatch P J w ≤ (n : ℝ) * a +
      ∑ i ∈ Jᶜ, |minorityPrediction (bitPrediction P J i (observeSet J w)) - a| := by
  unfold predictedMismatch
  have hpoint (i : Fin n) : minorityPrediction (bitPrediction P J i (observeSet J w)) ≤
      a + |minorityPrediction (bitPrediction P J i (observeSet J w)) - a| := by
    have h := le_abs_self (minorityPrediction (bitPrediction P J i (observeSet J w)) - a)
    linarith
  refine (Finset.sum_le_sum (fun i _ => hpoint i)).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hc : ((Jᶜ.card : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (by simpa using Finset.card_le_univ Jᶜ : Jᶜ.card ≤ n)
  exact add_le_add_left (mul_le_mul_of_nonneg_right hc ha) _

/-- A prefix with small prediction error and small remaining prediction gain
supplies the exact 99 percent cover once its radius budget is large enough. -/
theorem coverAt_of_revealScores {S : Finset (Cube n)} (hs : S.Nonempty) (hn : 0 < n)
    (J : Finset (Fin n)) {b : ℕ} (hJ : J.card ≤ b)
    {a η t : ℝ} (ha : 0 ≤ a) (hη : 0 < η)
    (hE : (∑ i ∈ Jᶜ, revealError (uniformSet hs) a J i) ≤ n * t)
    (hD : (∑ i ∈ Jᶜ, revealGain (uniformSet hs) J i) ≤ n * t)
    (hB : 2 * t / η + 4 * Real.sqrt t / η ^ 2 ≤ 1 / 100)
    (hr : (n : ℝ) * (a + η) ≤ ((minimumBallRadius n S.card + b : ℕ) : ℝ)) :
    CoverAt S b := by
  classical
  let P := uniformSet hs
  let center := fun w => modalCenter J (majority P J) (observeSet J w)
  let R := minimumBallRadius n S.card + b
  let G := Finset.univ.filter fun w : Cube n => hammingDist (center w) w ≤ R
  let X := fun w => (∑ i ∈ Jᶜ, |minorityPrediction (bitPrediction P J i (observeSet J w)) - a|) / (n : ℝ)
  let Y := fun w => (∑ i, mismatchResidual P J i w) / (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : P.mean X ≤ t := by
    dsimp only [X]
    rw [mean_div, mean_finset_sum]
    exact (div_le_iff₀ hnR).mpr (by simpa only [mul_comm, revealError, P] using hE)
  have hY : P.mean (fun w => (Y w) ^ 2) ≤ Real.sqrt t := residual_variance hn P J hD
  have hbad (w : Cube n) : (if w ∈ G then (0 : ℝ) else 1) ≤
      2 * X w / η + 4 * (Y w) ^ 2 / η ^ 2 := by
    have hX0 : 0 ≤ X w := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hnR.le
    have hXL : 0 ≤ 2 * X w / η := by positivity
    have hYL : 0 ≤ 4 * (Y w) ^ 2 / η ^ 2 := by positivity
    by_cases hw : w ∈ G
    · simpa [hw] using add_nonneg hXL hYL
    rw [if_neg hw]
    by_cases hx : X w ≤ η / 2
    · have hy : η / 2 < Y w := by
        by_contra! h
        have hx' := (div_le_iff₀ hnR).mp hx
        have hy' := (div_le_iff₀ hnR).mp h
        have hM := expected_mismatch_error P J a w ha
        have hdist := mismatch_eq P J w
        have hdist' : (hammingDist (center w) w : ℝ) ≤ (R : ℝ) := by
          change (hammingDist (center w) w : ℝ) = _ at hdist
          change (∑ i ∈ Jᶜ, |minorityPrediction (bitPrediction P J i (observeSet J w)) - a|) ≤
            η / 2 * (n : ℝ) at hx'
          change (∑ i, mismatchResidual P J i w) ≤ η / 2 * (n : ℝ) at hy'
          linarith
        exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by exact_mod_cast hdist'⟩)
      have hSq : (η / 2) ^ 2 ≤ (Y w) ^ 2 :=
        sq_le_sq' (by linarith) hy.le
      have h₁ : 1 ≤ 4 * (Y w) ^ 2 / η ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
        nlinarith
      exact h₁.trans (le_add_of_nonneg_left hXL)
    · have h₁ : 1 ≤ 2 * X w / η := by
        apply (le_div_iff₀ hη).mpr
        linarith [lt_of_not_ge hx]
      exact h₁.trans (le_add_of_nonneg_right hYL)
  have hmean := P.mean_mono hbad
  have hg : P.mean (fun w => if w ∈ G then (0 : ℝ) else 1) =
      1 - ((G ∩ S).card : ℝ) / S.card := by
    have hEq : (fun w => if w ∈ G then (0 : ℝ) else 1) =
        fun w => (1 : ℝ) - (if w ∈ G then 1 else 0) := by
      funext w
      by_cases hw : w ∈ G <;> simp [hw]
    rw [hEq, FiniteLaw.mean_sub, FiniteLaw.mean_const, FiniteLaw.mean_indicator]
    rw [uniformSet_event hs G]
    have hd : (fun a b : Cube n => Classical.propDecidable (a = b)) =
        (fun a b : Cube n => Fintype.decidablePiFintype a b) := by
      funext a b
      exact Subsingleton.elim _ _
    exact congrArg (fun deq : DecidableEq (Cube n) =>
      1 - ((@Inter.inter (Finset (Cube n)) (@Finset.instInter (Cube n) deq) G S).card : ℝ) /
        S.card) hd
  rw [hg, FiniteLaw.mean_add, mean_div, mean_div, FiniteLaw.mean_mul_left,
    FiniteLaw.mean_mul_left] at hmean
  have hprob : 1 - ((G ∩ S).card : ℝ) / S.card ≤ 1 / 100 :=
    hmean.trans ((add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) hη.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by norm_num)) (sq_nonneg η))).trans hB)
  have hsR : (0 : ℝ) < S.card := by exact_mod_cast hs.card_pos
  have hreal : 99 * (S.card : ℝ) ≤ 100 * ((G ∩ S).card : ℝ) := by
    have hgood : (99 / 100 : ℝ) ≤ ((G ∩ S).card : ℝ) / S.card := by linarith
    have hh := (le_div_iff₀ hsR).mp hgood
    linarith
  apply coverAt_of_modalCenters S J (majority P J) hJ
  have hset : G ∩ S = S.filter (fun w => hammingDist (center w) w ≤ R) := by
    ext w
    simp [G, and_comm]
  rw [hset] at hreal
  exact_mod_cast hreal

end HarperStability

open scoped BigOperators

namespace HarperStability.LawTree

variable {A : Type*}

/-- The letters strictly before coordinate i. -/
def observePrefix {n : ℕ} (i : Fin n) (w : Word A n) : Word A i.val :=
  fun j => w (j.castLT (j.isLt.trans i.isLt))

theorem observePrefix_succ {n : ℕ} (i : Fin n) (w : Word A (n + 1)) :
    observePrefix i.succ w = Fin.cons (w 0) (observePrefix i (Fin.tail w)) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [Fin.cons_zero]
    rfl
  · simp only [Fin.cons_succ]
    rfl

/-- On a positive-mass path, the local atom mass is the conditional
probability of that letter given the observed prefix. -/
theorem nodeLaw_mass_prefix [Fintype A] [Inhabited A] [DecidableEq A] {n : ℕ} (P : FiniteLaw (Word A n))
    (w : Word A n) (hw : 0 < P.mass w) (i : Fin n) (a : A) :
    ((ofLaw P).nodeLaw w i).mass a =
      P.conditionalMean (observePrefix i)
        (fun v => if v i = a then 1 else 0) (observePrefix i w) := by
  classical
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change P.headLaw.mass a = P.conditionalMean (observePrefix 0)
        (fun v => if v 0 = a then 1 else 0) (observePrefix 0 w)
      have he (v : Word A (n + 1)) : observePrefix 0 v = observePrefix 0 w := by
        funext k
        have hk := k.isLt
        change k.val < 0 at hk
        exact (Nat.not_lt_zero _ hk).elim
      simp only [FiniteLaw.conditionalMean, FiniteLaw.map_mass, he, if_true, P.total, div_one,
        FiniteLaw.headLaw, sum_words_succ, Fin.cons_zero, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ h
        simp [h]
      · simp
    · let g := fun v : Word A (n + 1) => (v 0, observePrefix j (Fin.tail v))
      let F : A × Word A j.val → Word A (j.val + 1) := fun p => Fin.cons p.1 p.2
      have hF : Function.Injective F := by
        rintro ⟨b, s⟩ ⟨b', s'⟩ he
        have hb : b = b' := by simpa [F] using congrFun he 0
        have hs : s = s' := by simpa [F] using congrArg Fin.tail he
        simp [hb, hs]
      have hprefix : observePrefix j.succ = F ∘ g := by
        funext v
        exact observePrefix_succ j v
      let f : Word A n → ℝ := fun v => if v j = a then 1 else 0
      have hp := P.tailLaw_pos (a := w 0) (x := Fin.tail w)
        (by simpa only [Fin.cons_self_tail] using hw)
      have hp' := P.headLaw.conditionalMean_joinWord P.tailLaw (observePrefix j) f hp.1.ne'
        (observePrefix j (Fin.tail w))
      rw [P.rejoin] at hp'
      change ((ofLaw (P.tailLaw (w 0))).nodeLaw (Fin.tail w) j).mass a =
        P.conditionalMean (observePrefix j.succ) (fun v => f (Fin.tail v))
          (observePrefix j.succ w)
      rw [hprefix, Function.comp_apply,
        P.conditionalMean_injective_comp g F hF, hp']
      exact ih (P.tailLaw (w 0)) (Fin.tail w) hp.2 j

end HarperStability.LawTree

open scoped BigOperators

namespace HarperStability

open OMA.S_mo_391380

/-- Read the coordinates of a cube word in the order specified by a permutation. -/
def permuteCube {n : ℕ} (order : Equiv.Perm (Fin n)) : Cube n ≃ Cube n where
  toFun x := x ∘ order
  invFun x := x ∘ order.symm
  left_inv x := by funext i; simp [Function.comp_apply]
  right_inv x := by funext i; simp [Function.comp_apply]

@[simp] theorem hammingDist_permuteCube {n : ℕ} (order : Equiv.Perm (Fin n)) (x y : Cube n) :
    hammingDist (permuteCube order x) (permuteCube order y) = hammingDist x y := by
  classical
  unfold hammingDist
  refine Finset.card_bij (fun i _ => order i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact order.injective hij
  · intro j hj
    refine ⟨order.symm j, ?_, order.apply_symm_apply j⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change x (order (order.symm j)) ≠ y (order (order.symm j))
    rw [order.apply_symm_apply]
    exact (Finset.mem_filter.mp hj).2

theorem neighborhood_permuteCube {n : ℕ} (order : Equiv.Perm (Fin n))
    (S : Finset (Cube n)) (r : ℕ) :
    neighborhood (S.map (permuteCube order).toEmbedding) r =
      (neighborhood S r).map (permuteCube order).toEmbedding := by
  classical
  ext z
  obtain ⟨y, rfl⟩ := (permuteCube order).surjective z
  constructor
  · intro hz
    obtain ⟨x', hx', hdist⟩ := mem_neighborhood_iff.mp hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hx'
    change hammingDist (permuteCube order x) (permuteCube order y) ≤ r at hdist
    rw [hammingDist_permuteCube] at hdist
    exact Finset.mem_map.mpr ⟨y, mem_neighborhood_iff.mpr ⟨x, hx, hdist⟩, rfl⟩
  · intro hz
    obtain ⟨y', hy', heq⟩ := Finset.mem_map.mp hz
    have hyy : y' = y := (permuteCube order).injective heq
    subst y'
    obtain ⟨x, hx, hdist⟩ := mem_neighborhood_iff.mp hy'
    exact mem_neighborhood_iff.mpr ⟨permuteCube order x,
      Finset.mem_map.mpr ⟨x, hx, rfl⟩, by simpa only [hammingDist_permuteCube] using hdist⟩

end HarperStability

open scoped BigOperators

namespace HarperStability

open OMA.S_mo_391380 FiniteLaw

private theorem map_equiv_mass {A B : Type*} [Fintype A] [Fintype B]
    (P : FiniteLaw A) (e : A ≃ B) (a : A) :
    (P.map e).mass (e a) = P.mass a := by
  classical
  simp [FiniteLaw.map_mass, e.injective.eq_iff]

private theorem uniformSet_map_equiv {A B : Type*} [Fintype A] [Fintype B]
    {s : Finset A} (hs : s.Nonempty) (e : A ≃ B) :
    (uniformSet hs).map e = uniformSet (hs.map (f := e.toEmbedding)) := by
  classical
  apply FiniteLaw.ext_mass
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  simp [map_equiv_mass, uniformSet_mass]

private theorem conditionalMean_reindex {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (P : FiniteLaw A) (e : A ≃ B) (g : B → Z) (f : B → ℝ) (z : Z) :
    (P.map e).conditionalMean g f z = P.conditionalMean (g ∘ e) (f ∘ e) z := by
  classical
  simp only [conditionalMean, map_mass, Function.comp_apply]
  congr 1
  · rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    rw [← map_mass, map_equiv_mass]
  · rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    rw [← map_mass, map_equiv_mass]

private theorem conditionalMean_partition {A B Z : Type*} [Fintype A] [Fintype B] [Fintype Z]
    (P : FiniteLaw A) (g : A → B) (h : A → Z) (f : A → ℝ) (x : A)
    (he : ∀ y, g y = g x ↔ h y = h x) :
    P.conditionalMean g f (g x) = P.conditionalMean h f (h x) := by
  classical
  simp only [conditionalMean, map_mass, he]

private def orderPrefix {n : ℕ} (order : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun (j : Fin i.val) => order (j.castLT (j.isLt.trans i.isLt))

private theorem prefix_partition {n : ℕ} (order : Equiv.Perm (Fin n)) (i : Fin n) (x y : Cube n) :
    LawTree.observePrefix i (permuteCube order y) = LawTree.observePrefix i (permuteCube order x) ↔
      observeSet (orderPrefix order i) y = observeSet (orderPrefix order i) x := by
  constructor
  · intro h
    funext j
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp j.property
    have hh := congrFun h k
    change y (order (k.castLT _)) = x (order (k.castLT _)) at hh
    change y j.val = x j.val
    rwa [hk] at hh
  · intro h
    funext k
    have hm : order (k.castLT (k.isLt.trans i.isLt)) ∈ orderPrefix order i :=
      Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    exact congrFun h ⟨_, hm⟩

private theorem path_minority_eq {n : ℕ} {S : Finset (Cube n)} (hs : S.Nonempty)
    (order : Equiv.Perm (Fin n)) (i : Fin n) (x : Cube n) (hx : x ∈ S) :
    let e := permuteCube order
    let T := LawTree.ofLaw (uniformSet (hs.map (f := e.toEmbedding)))
    (T.nodeLaw (e x) i).minority =
      minorityPrediction (bitPrediction (uniformSet hs) (orderPrefix order i)
        (order i) (observeSet (orderPrefix order i) x)) := by
  classical
  let e := permuteCube order
  let P := uniformSet hs
  let Q := uniformSet (hs.map (f := e.toEmbedding))
  let T := LawTree.ofLaw Q
  have hQ : Q = P.map e := (uniformSet_map_equiv hs e).symm
  have hx' : 0 < Q.mass (e x) := by
    rw [hQ, map_equiv_mass]
    exact (uniformSet_mass_pos hs x).mpr hx
  have ht := LawTree.nodeLaw_mass_prefix Q (e x) hx' i true
  change (T.nodeLaw (e x) i).mass true = _ at ht
  let g : Cube n → Word Bool i.val := LawTree.observePrefix i
  let f := fun w : Cube n => bitValue (w i)
  have hF : (fun v : Cube n => if v i = true then (1 : ℝ) else 0) = f := by
    funext v
    cases h : v i <;> simp [f, bitValue, h]
  rw [hF] at ht
  change _ = Q.conditionalMean g f (g (e x)) at ht
  rw [hQ, conditionalMean_reindex] at ht
  have ht' : (T.nodeLaw (e x) i).mass true =
      bitPrediction P (orderPrefix order i) (order i) (observeSet (orderPrefix order i) x) := by
    rw [ht]
    exact conditionalMean_partition P (g ∘ e) (observeSet (orderPrefix order i)) (f ∘ e) x
      (fun y => prefix_partition order i x y)
  have hsum := (T.nodeLaw (e x) i).bool_mass_add true
  change (T.nodeLaw (e x) i).mass true + (T.nodeLaw (e x) i).mass false = 1 at hsum
  have hfalse : (T.nodeLaw (e x) i).mass false = 1 - (T.nodeLaw (e x) i).mass true := by
    linarith
  change (T.nodeLaw (e x) i).minority =
    minorityPrediction (bitPrediction P (orderPrefix order i) (order i) (observeSet (orderPrefix order i) x))
  simp only [FiniteLaw.minority, minorityPrediction, hfalse, ht', min_comm]

theorem sum_revealError_eq_path {n : ℕ} {S : Finset (Cube n)} (hs : S.Nonempty)
    (order : Equiv.Perm (Fin n)) (a : ℝ) :
    let e := permuteCube order
    let T := LawTree.ofLaw (uniformSet (hs.map (f := e.toEmbedding)))
    (∑ i, revealError (uniformSet hs) a (orderPrefix order i) (order i)) =
      T.law.mean (LawTree.pathSum (fun Q _ => |Q.minority - a|) T) := by
  let e := permuteCube order
  let P := uniformSet hs
  let Q := uniformSet (hs.map (f := e.toEmbedding))
  let T := LawTree.ofLaw Q
  have hQ : Q = P.map e := (uniformSet_map_equiv hs e).symm
  change (∑ i, revealError P a (orderPrefix order i) (order i)) =
    T.law.mean (LawTree.pathSum (fun Q _ => |Q.minority - a|) T)
  have hpath : LawTree.pathSum (fun Q _ => |Q.minority - a|) T =
      (fun w => ∑ i, |(T.nodeLaw w i).minority - a|) :=
    funext (LawTree.pathSum_eq_sum (fun Q _ => |Q.minority - a|) T)
  have hT : T.law = P.map e := (LawTree.law_ofLaw Q).trans hQ
  rw [hpath, FiniteLaw.mean_sum, hT]
  apply Finset.sum_congr rfl
  intro i _
  rw [FiniteLaw.map_mean]
  apply P.mean_congr
  intro x hx
  have h := path_minority_eq hs order i x ((uniformSet_mass_pos hs x).mp hx)
  change _ = |(T.nodeLaw (e x) i).minority - a|
  rw [h]

private theorem revealScore_eq_sum {I : Type*} [DecidableEq I]
    (f : Finset I → I → ℝ) (J : Finset I) (l : List I) :
    revealScore f J l = ∑ i : Fin l.length, f (J ∪ (l.take i.val).toFinset) (l.get i) := by
  induction l generalizing J with
  | nil => simp [revealScore]
  | cons i l ih =>
    change f J i + revealScore f (insert i J) l =
      ∑ j : Fin (l.length + 1), f (J ∪ ((i :: l).take j.val).toFinset) ((i :: l).get j)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.toFinset_nil, Finset.union_empty,
      List.get_cons_zero]
    rw [ih]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp

private theorem revealScore_le_append {I : Type*} [DecidableEq I] (f : Finset I → I → ℝ)
    (h : ∀ J i, 0 ≤ f J i) (l m : List I) (J : Finset I) :
    revealScore f J l ≤ revealScore f J (l ++ m) := by
  have hnil (J : Finset I) : 0 ≤ revealScore f J m := by
    induction m generalizing J with
    | nil => simp [revealScore]
    | cons i m ih => exact add_nonneg (h J i) (ih (insert i J))
  induction l generalizing J with
  | nil => exact hnil J
  | cons i l ih => exact add_le_add_right (ih (insert i J)) _

private theorem cover_full_order {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) :
    ∃ L : List (Fin n), ∃ hL : L.length = n,
      ∃ order : Equiv.Perm (Fin n),
        (∃ rest : List (Fin n), L = l ++ rest) ∧
          ∀ i : Fin L.length, order (i.cast hL) = L.get i := by
  classical
  let rest := l.toFinsetᶜ.toList
  let L := l ++ rest
  have hrest : rest.Nodup := Finset.nodup_toList _
  have hdisj : l.Disjoint rest := by
    intro i hi hj
    exact (Finset.mem_compl.mp (Finset.mem_toList.mp hj)) (List.mem_toFinset.mpr hi)
  have hnodup : L.Nodup := List.nodup_append'.mpr ⟨hl, hrest, hdisj⟩
  have hsurj : Function.Surjective L.get := by
    intro i
    apply List.mem_iff_get.mp
    by_cases hi : i ∈ l
    · exact List.mem_append.mpr (Or.inl hi)
    · exact List.mem_append.mpr (Or.inr (Finset.mem_toList.mpr
        (Finset.mem_compl.mpr (fun h => hi (List.mem_toFinset.mp h)))))
  let e := Equiv.ofBijective L.get ⟨hnodup.injective_get, hsurj⟩
  have hL : L.length = n := by simpa using Fintype.card_congr e
  let order := (finCongr hL.symm).trans e
  exact ⟨L, hL, order, ⟨rest, rfl⟩, fun _ => rfl⟩

private theorem orderPrefix_eq_take {n : ℕ} {L : List (Fin n)} (hL : L.length = n)
    (order : Equiv.Perm (Fin n)) (ho : ∀ i : Fin L.length, order (i.cast hL) = L.get i)
    (i : Fin L.length) :
    orderPrefix order (i.cast hL) = (L.take i.val).toFinset := by
  classical
  ext k
  simp only [orderPrefix, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨j, rfl⟩
    have hj : j.val < (L.take i.val).length := by
      rw [List.length_take, min_eq_left i.isLt.le]
      exact j.isLt
    have hh := List.get_mem (L.take i.val) ⟨j.val, hj⟩
    let idx : Fin L.length := ⟨j.val, j.isLt.trans i.isLt⟩
    have he : j.castLT (j.isLt.trans (i.cast hL).isLt) = idx.cast hL := Fin.ext rfl
    rw [he, ho idx]
    simpa only [List.get_eq_getElem, List.getElem_take] using hh
  · intro hk
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hk
    have hj' : j.val < i.val := j.isLt.trans_le (by simp [List.length_take])
    refine ⟨⟨j.val, hj'⟩, ?_⟩
    let idx : Fin L.length := ⟨j.val, hj'.trans i.isLt⟩
    have he : Fin.castLT ⟨j.val, hj'⟩ (hj'.trans (i.cast hL).isLt) = idx.cast hL := Fin.ext rfl
    rw [he, ho idx]
    simpa only [List.get_eq_getElem, List.getElem_take] using hj

/-- The uniform entropy estimate in every coordinate order bounds the
successive reveal errors on any ordered subset of coordinates. -/
theorem revealError_path_le {n : ℕ} {S : Finset (Cube n)} (hs : S.Nonempty) (a K : ℝ)
    (h : ∀ order : Equiv.Perm (Fin n),
      let T := LawTree.ofLaw (uniformSet (hs.map (f := (permuteCube order).toEmbedding)))
      T.law.mean (LawTree.pathSum (fun Q _ => |Q.minority - a|) T) ≤ K)
    (l : List (Fin n)) (hl : l.Nodup) :
    revealScore (revealError (uniformSet hs) a) ∅ l ≤ K := by
  classical
  let f := revealError (uniformSet hs) a
  obtain ⟨L, hL, order, ⟨rest, hr⟩, ho⟩ := cover_full_order l hl
  refine (revealScore_le_append f (revealError_nonneg (uniformSet hs) a) l rest ∅).trans ?_
  rw [← hr, revealScore_eq_sum]
  simp only [Finset.empty_union]
  have hsum :
      (∑ i : Fin L.length, f (L.take i.val).toFinset (L.get i)) =
        ∑ i : Fin n, f (orderPrefix order i) (order i) := by
    rw [← (finCongr hL).sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [← orderPrefix_eq_take hL order ho i, ← ho i]
    rfl
  rw [hsum, sum_revealError_eq_path hs order a]
  exact h order

end HarperStability

open Filter Set
open scoped BigOperators

namespace HarperStability

open OMA.S_mo_391380 FiniteLaw

private theorem eventually_all_order_errors
    {S : (n : ℕ) → Finset (Cube n)} {r : ℕ → ℕ}
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (d : ℕ)
    (hr : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ r n)
    (hcap : ∀ᶠ n in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
      (2 : ℝ) ^ ((99 / 100 : ℝ) * n))
    (hnear : ∀ᶠ n in atTop, ((neighborhood (S n) (r n)).card : ℝ) ≤
      C * (n : ℝ) ^ d * (minimumNeighborhood n (S n).card (r n) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (hs : (S n).Nonempty) (order : Equiv.Perm (Fin n)),
      let T := LawTree.ofLaw (uniformSet (hs.map (f := (permuteCube order).toEmbedding)))
      let a := inverseEntropy (Real.log ((S n).card : ℝ) / n)
      T.law.mean (LawTree.pathSum (fun Q _ => |Q.minority - a|) T) ≤ ε * n := by
  classical
  let bad (n : ℕ) (order : Equiv.Perm (Fin n)) :=
    ∃ hs : (S n).Nonempty,
      let T := LawTree.ofLaw (uniformSet (hs.map (f := (permuteCube order).toEmbedding)))
      let a := inverseEntropy (Real.log ((S n).card : ℝ) / n)
      ε * n < T.law.mean (LawTree.pathSum (fun Q _ => |Q.minority - a|) T)
  let order (n : ℕ) : Equiv.Perm (Fin n) :=
    if h : ∃ o, bad n o then Classical.choose h else 1
  let A (n : ℕ) := (S n).map (permuteCube (order n)).toEmbedding
  have hA (n : ℕ) : (A n).card = (S n).card := Finset.card_map _
  have hΓ (n : ℕ) : (neighborhood (A n) (r n)).card = (neighborhood (S n) (r n)).card := by
    unfold A
    rw [neighborhood_permuteCube, Finset.card_map]
  have hcapA : ∀ᶠ n in atTop, ((neighborhood (A n) (r n)).card : ℝ) ≤
      (2 : ℝ) ^ ((99 / 100 : ℝ) * n) := by
    filter_upwards [hcap] with n hn
    rwa [hΓ]
  have hnearA : ∀ᶠ n in atTop, ((neighborhood (A n) (r n)).card : ℝ) ≤
      C * (n : ℝ) ^ d * (minimumNeighborhood n (A n).card (r n) : ℝ) := by
    filter_upwards [hnear] with n hn
    rwa [hΓ, hA]
  filter_upwards [eventually_small_node_dispersion hc hC d hr hcapA hnearA hε] with n hn hs o
  by_contra! h
  have hb : ∃ o, bad n o := ⟨o, hs, not_le.mp h⟩
  obtain ⟨hS, hbad⟩ : bad n (order n) := by
    simpa only [order, dif_pos hb] using Classical.choose_spec hb
  have hgood := hn (hS.map (f := (permuteCube (order n)).toEmbedding))
  dsimp only at hgood hbad
  rw [hA n] at hgood
  exact (not_lt_of_ge hgood) hbad

private theorem revealScore_add {I : Type*} [DecidableEq I] (f g : Finset I → I → ℝ)
    (J : Finset I) (l : List I) :
    revealScore (fun J i => f J i + g J i) J l = revealScore f J l + revealScore g J l := by
  induction l generalizing J with
  | nil => simp [revealScore]
  | cons i l ih =>
    simp only [revealScore, ih]
    ring

private theorem eventual_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ m b : ℕ, 0 < m ∧ m ≤ b ∧
      (δ / 8) * (n : ℝ) ≤ m ∧ (δ / 2) * (n : ℝ) ≤ b ∧ (b : ℝ) ≤ δ * n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbig := (div_lt_iff₀ hδ).mp (hN.trans_le hnN)
  let m := ⌊δ / 4 * (n : ℝ)⌋₊
  let b := ⌈δ / 2 * (n : ℝ)⌉₊
  have hm : (m : ℝ) ≤ δ / 4 * n := Nat.floor_le (by positivity)
  have hm' : δ / 4 * (n : ℝ) < m + 1 := Nat.lt_floor_add_one _
  have hb : δ / 2 * (n : ℝ) ≤ b := Nat.le_ceil _
  have hb' : (b : ℝ) < δ / 2 * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  exact ⟨m, b, by exact_mod_cast (show (0 : ℝ) < m by linarith),
    by exact_mod_cast (show (m : ℝ) ≤ b by linarith), by linarith, hb, by linarith⟩

private theorem entropyRadius_nonneg {n : ℕ} (hn : 0 < n)
    {S : Finset (Cube n)} (hs : S.Nonempty) :
    0 ≤ inverseEntropy (Real.log (S.card : ℝ) / n) := by
  have h := (LawTree.ofLaw (uniformSet hs)).entropy_per_letter_mem hn
  rw [LawTree.law_ofLaw, uniformSet_entropy] at h
  exact (inverseEntropy_spec h).1.1

theorem harper_robust :
    type_of% @OMA.S_mo_391380.main := by
  classical
  intro S r hnear hr hcap
  obtain ⟨C, d, hC, hnear⟩ := hnear
  obtain ⟨c, hc, hr⟩ := hr
  apply coverAsymptotic
  intro δ hδ
  let η := δ / 4
  have hη : 0 < η := div_pos hδ (by norm_num)
  let t := min (η / 400) ((η ^ 2 / 800) ^ 2)
  have ht : 0 < t := lt_min (div_pos hη (by norm_num))
    (sq_pos_of_pos (div_pos (sq_pos_of_pos hη) (by norm_num)))
  have hB : 2 * t / η + 4 * Real.sqrt t / η ^ 2 ≤ 1 / 100 := by
    have h₁ : 2 * t / η ≤ 1 / 200 := by
      apply (div_le_iff₀ hη).mpr
      have h : t ≤ η / 400 := min_le_left _ _
      linarith
    have h₂ : 4 * Real.sqrt t / η ^ 2 ≤ 1 / 200 := by
      have h : t ≤ (η ^ 2 / 800) ^ 2 := min_le_right _ _
      have h' := Real.sqrt_le_sqrt h
      rw [Real.sqrt_sq (by positivity)] at h'
      apply (div_le_iff₀ (sq_pos_of_pos hη)).mpr
      linarith
    linarith
  let ε := t * η / 4
  have hε : 0 < ε := div_pos (mul_pos ht hη) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_all_order_errors hc hC d hr hcap hnear hε,
    eventually_radius_close hcap hη, eventual_budget hδ,
    eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with n herr hrad hmb hnN hn
  by_cases hs : (S n).Nonempty
  · obtain ⟨m, b, hm, hmb, hmn, hbn, hb⟩ := hmb
    let P := uniformSet hs
    let a := inverseEntropy (Real.log ((S n).card : ℝ) / n)
    let f := fun J i => revealError P a J i + revealGain P J i
    have hM : ∀ l : List (Fin n), l.Nodup → l.length = m →
        revealScore f ∅ l ≤ ε * n + 1 := by
      intro l hl _
      rw [show f = fun J i => revealError P a J i + revealGain P J i from rfl, revealScore_add]
      have he := revealError_path_le hs a (ε * n) (herr hs) l hl
      have hg := revealGain_path_le P hl (J := ∅) (by simp)
      exact add_le_add he (hg.trans (sub_le_self _ (predictionEnergy_mem P ∅).1))
    obtain ⟨J, hJ, hJsum⟩ := small_average_prefix f hm hM
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hmn' : η / 2 * (n : ℝ) ≤ m := by
      rw [show η / 2 = δ / 8 from by dsimp [η]; ring]
      exact hmn
    have hnn : (N : ℝ) ≤ n := by exact_mod_cast hnN
    have hlarge : 1 ≤ ε * (n : ℝ) := by
      simpa only [mul_comm] using ((div_lt_iff₀ hε).mp (hN.trans_le hnn)).le
    have hquot : (ε * (n : ℝ) + 1) / m ≤ t := by
      apply (div_le_iff₀ hmR).mpr
      have hmul := mul_le_mul_of_nonneg_left hmn' ht.le
      calc
        ε * (n : ℝ) + 1 ≤ 2 * ε * (n : ℝ) := by linarith
        _ = t * (η / 2 * (n : ℝ)) := by dsimp [ε]; ring
        _ ≤ t * m := hmul
    have hcard : (Jᶜ.card : ℝ) ≤ n := by
      have h := Finset.card_le_univ Jᶜ
      simpa using (show (Jᶜ.card : ℝ) ≤ Fintype.card (Fin n) by exact_mod_cast h)
    have hsum : (∑ i ∈ Jᶜ, f J i) ≤ n * t :=
      hJsum.trans ((mul_le_mul_of_nonneg_left hquot (by positivity)).trans
        (mul_le_mul_of_nonneg_right hcard ht.le))
    simp only [f, Finset.sum_add_distrib] at hsum
    have he : (∑ i ∈ Jᶜ, revealError P a J i) ≤ n * t :=
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => revealGain_nonneg P J i)).trans hsum
    have hg : (∑ i ∈ Jᶜ, revealGain P J i) ≤ n * t :=
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => revealError_nonneg P a J i)).trans hsum
    have hh : (n : ℝ) * (a + η) ≤ ((minimumBallRadius n (S n).card + b : ℕ) : ℝ) := by
      have hl := (abs_le.mp (hrad hs)).1
      have hp := (le_div_iff₀ hnR).mp (show a - η ≤ (minimumBallRadius n (S n).card : ℝ) / n by linarith)
      rw [Nat.cast_add]
      have hb' : 2 * η * (n : ℝ) ≤ b := by
        convert hbn using 1 <;> dsimp [η] <;> ring
      linarith
    exact ⟨b, hb, coverAt_of_revealScores hs hn J (hJ.le.trans hmb)
      (entropyRadius_nonneg hn hs) hη he hg hB hh⟩
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hs
    refine ⟨0, by simpa using mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) n),
      ⟨∅, by simp, ?_⟩⟩
    simp [hempty]

end HarperStability

theorem OMA.solution : type_of% @OMA.S_mo_391380.main :=
  HarperStability.harper_robust
