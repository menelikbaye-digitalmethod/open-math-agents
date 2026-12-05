import OMAStatements.S_mo_291569
import Mathlib

namespace W291569
open Finset OMA.S_mo_291569

def sw (t : ℝ) (b : Bool) : ℝ := if b then t else 1 - t

lemma sw_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (b : Bool) : 0 ≤ sw t b := by
  unfold sw; split_ifs <;> linarith

lemma pf {ι A B : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B] [DecidableEq B]
    (φ : ι → A → B) (ν : ι → A → ℝ) (G : (ι → B) → ℝ) :
    ∑ y : ι → A, G (fun i => φ i (y i)) * ∏ i, ν i (y i) =
      ∑ x : ι → B, G x * ∏ i, ∑ a ∈ univ.filter (fun a => φ i a = x i), ν i a := by
  rw [← Finset.sum_fiberwise (univ : Finset (ι → A)) (fun y => (fun i => φ i (y i)))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  have : Fintype.piFinset (fun i => univ.filter (fun a => φ i a = x i)) =
      univ.filter (fun y : ι → A => (fun i => φ i (y i)) = x) := by
    ext y; simp [Fintype.mem_piFinset, funext_iff]
  rw [this]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.mem_filter] at hy
  rw [hy.2]

lemma sum_prod_bool {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → Bool → ℝ) :
    ∑ z : ι → Bool, ∏ i, c i (z i) = ∏ i, (c i true + c i false) := by
  calc ∑ z : ι → Bool, ∏ i, c i (z i) = ∏ i, ∑ b, c i b := (Fintype.prod_sum c).symm
    _ = _ := by simp [Fintype.sum_bool]

lemma one_sub_prod_le {ι : Type} (s : Finset ι) (ρ : ι → ℝ) (h0 : ∀ i, 0 ≤ ρ i)
    (h1 : ∀ i, ρ i ≤ 1) : 1 - ∏ i ∈ s, ρ i ≤ ∑ i ∈ s, (1 - ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hp0 : 0 ≤ ∏ i ∈ s, ρ i := Finset.prod_nonneg (fun i _ => h0 i)
    have hp1 : ∏ i ∈ s, ρ i ≤ 1 := Finset.prod_le_one (fun i _ => h0 i) (fun i _ => h1 i)
    nlinarith [mul_nonneg (sub_nonneg.2 (h1 a)) (sub_nonneg.2 hp1), h0 a]

lemma rho_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    √a * √b + √(1 - a) * √(1 - b) ≤ 1 := by
  have a1 := Real.sq_sqrt ha0
  have a2 := Real.sq_sqrt hb0
  have a3 := Real.sq_sqrt (sub_nonneg.2 ha1)
  have a4 := Real.sq_sqrt (sub_nonneg.2 hb1)
  nlinarith [sq_nonneg (√a - √b), sq_nonneg (√(1 - a) - √(1 - b))]

lemma hell {ι : Type} [Fintype ι] [DecidableEq ι] (θ η : ι → ℝ)
    (hθ0 : ∀ i, 0 ≤ θ i) (hθ1 : ∀ i, θ i ≤ 1) (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1) :
    (∑ z : ι → Bool, |∏ i, sw (θ i) (z i) - ∏ i, sw (η i) (z i)|) ^ 2 ≤
      8 * ∑ i, (1 - (√(θ i) * √(η i) + √(1 - θ i) * √(1 - η i))) := by
  obtain ⟨s, hs⟩ : ∃ s : (ι → Bool) → ℝ, ∀ z, s z = ∏ i, √(sw (θ i) (z i)) := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : (ι → Bool) → ℝ, ∀ z, t z = ∏ i, √(sw (η i) (z i)) := ⟨_, fun _ => rfl⟩
  have hs0 : ∀ z, 0 ≤ s z := fun z => by
    rw [hs]; exact Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  have ht0 : ∀ z, 0 ≤ t z := fun z => by
    rw [ht]; exact Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hs2 : ∀ z, ∏ i, sw (θ i) (z i) = s z ^ 2 := by
    intro z
    rw [hs, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.sq_sqrt (sw_nonneg (hθ0 i) (hθ1 i) _)]
  have ht2 : ∀ z, ∏ i, sw (η i) (z i) = t z ^ 2 := by
    intro z
    rw [ht, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.sq_sqrt (sw_nonneg (hη0 i) (hη1 i) _)]
  have hP : ∑ z, s z ^ 2 = 1 := by
    simp_rw [← hs2]
    exact (sum_prod_bool (fun i b => sw (θ i) b)).trans (by simp [sw])
  have hQ : ∑ z, t z ^ 2 = 1 := by
    simp_rw [← ht2]
    exact (sum_prod_bool (fun i b => sw (η i) b)).trans (by simp [sw])
  have hρ : ∑ z, s z * t z = ∏ i, (√(θ i) * √(η i) + √(1 - θ i) * √(1 - η i)) := by
    simp_rw [hs, ht, ← Finset.prod_mul_distrib]
    exact (sum_prod_bool (fun i b => √(sw (θ i) b) * √(sw (η i) b))).trans (by simp [sw])
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ∑ z, s z * t z := ⟨_, rfl⟩
  rw [← hρdef] at hρ
  have e1 : ∑ z, (s z - t z) ^ 2 = 2 - 2 * ρ := by
    have : ∀ z, (s z - t z) ^ 2 = s z ^ 2 + t z ^ 2 - 2 * (s z * t z) := fun z => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ, ← hρdef]
    ring
  have e2 : ∑ z, (s z + t z) ^ 2 = 2 + 2 * ρ := by
    have : ∀ z, (s z + t z) ^ 2 = s z ^ 2 + t z ^ 2 + 2 * (s z * t z) := fun z => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ, ← hρdef]
    ring
  have hρ1 : ρ ≤ 1 := by
    have : 0 ≤ ∑ z, (s z - t z) ^ 2 := Finset.sum_nonneg (fun z _ => sq_nonneg _)
    linarith
  have cs : (∑ z, |s z - t z| * (s z + t z)) ^ 2 ≤
      (∑ z, |s z - t z| ^ 2) * ∑ z, (s z + t z) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have e3 : ∀ z, |∏ i, sw (θ i) (z i) - ∏ i, sw (η i) (z i)| = |s z - t z| * (s z + t z) := by
    intro z
    rw [hs2, ht2]
    have : s z ^ 2 - t z ^ 2 = (s z - t z) * (s z + t z) := by ring
    rw [this, abs_mul, abs_of_nonneg (add_nonneg (hs0 z) (ht0 z))]
  simp_rw [e3]
  have e4 : ∑ z, |s z - t z| ^ 2 = 2 - 2 * ρ := by
    simp_rw [sq_abs]; exact e1
  rw [e4, e2] at cs
  have h5 := one_sub_prod_le univ (fun i => √(θ i) * √(η i) + √(1 - θ i) * √(1 - η i))
    (fun i => by positivity) (fun i => rho_le_one (hθ0 i) (hθ1 i) (hη0 i) (hη1 i))
  rw [← hρ] at h5
  nlinarith [mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 hρ1)]

lemma mass_eq {n : ℕ} (r : ℝ) (x : Fin n → Bool) : mass r x = ∏ i, sw r (x i) := rfl

lemma mass_nonneg {n : ℕ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (x : Fin n → Bool) :
    0 ≤ mass r x := by
  rw [mass_eq]; exact Finset.prod_nonneg (fun i _ => sw_nonneg h0 h1 _)

lemma mass_sum {n : ℕ} (r : ℝ) : ∑ x : Fin n → Bool, mass r x = 1 := by
  simp_rw [mass_eq]
  exact (sum_prod_bool (fun _ b => sw r b)).trans (by simp [sw])

lemma site_thin (P0 a : ℝ) (b : Bool) :
    ∑ y ∈ (univ : Finset (Bool × Bool)).filter (fun y => (y.1 && y.2) = b),
      sw P0 y.1 * sw a y.2 = sw (P0 * a) b := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  cases b <;> simp [Fintype.sum_bool, sw] <;> ring

lemma thin (n : ℕ) (P0 a : ℝ) (G : (Fin n → Bool) → ℝ) :
    ∑ x, G x * mass (P0 * a) x =
      ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
        G (fun i => w i && z i) * (mass P0 w * mass a z) := by
  have h := pf (ι := Fin n) (A := Bool × Bool) (B := Bool) (fun _ y => y.1 && y.2)
    (fun _ y => sw P0 y.1 * sw a y.2) G
  simp_rw [site_thin] at h
  simp_rw [mass_eq]
  rw [← h, ← Equiv.sum_comp
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.prod_mul_distrib]
  rfl

def rel {n : ℕ} (w : Fin n → Bool) (i : Fin n) : Prop :=
  w i = true ∧ ∃ j : Fin n, (j.val + 1 = i.val ∨ i.val + 1 = j.val) ∧ w j = true

instance {n : ℕ} (w : Fin n → Bool) : DecidablePred (rel w) := fun i => by
  unfold rel; infer_instance

lemma pc_rel {n : ℕ} (w z : Fin n → Bool) :
    pairCount (fun i => w i && z i) =
      pairCount (fun i => w i && (if rel w i then z i else true)) := by
  unfold pairCount
  apply Finset.sum_congr rfl
  intro i _
  unfold edge
  by_cases h : i.val + 1 < n
  · simp only [dif_pos h]
    by_cases hw : w i = true
    · by_cases hw' : w ⟨i.val + 1, h⟩ = true
      · have r1 : rel w i := ⟨hw, ⟨i.val + 1, h⟩, Or.inr rfl, hw'⟩
        have r2 : rel w ⟨i.val + 1, h⟩ := ⟨hw', i, Or.inl rfl, hw⟩
        simp only [if_pos r1, if_pos r2]
      · simp [hw']
    · simp [hw]
  · simp only [dif_neg h]

lemma site_rel (R : Prop) [Decidable R] (a : ℝ) (b : Bool) :
    ∑ c ∈ (univ : Finset Bool).filter (fun c => (if R then c else true) = b), sw a c =
      sw (if R then a else 1) b := by
  by_cases hR : R <;> cases b <;> simp [hR, sw, Finset.sum_filter]

noncomputable def gmw {n : ℕ} (w : Fin n → Bool) (a : ℝ) (z : Fin n → Bool) : ℝ :=
  ∏ i, sw (if rel w i then a else 1) (z i)

lemma cm_eq (n : ℕ) (P0 a : ℝ) (k : ℕ) :
    countMass n (P0 * a) k = ∑ w : Fin n → Bool, mass P0 w *
      ∑ z : Fin n → Bool,
        (if pairCount (fun i => w i && z i) = k then (1 : ℝ) else 0) * gmw w a z := by
  have h1 : countMass n (P0 * a) k =
      ∑ x : Fin n → Bool, (if pairCount x = k then (1 : ℝ) else 0) * mass (P0 * a) x := by
    unfold countMass
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  rw [h1, thin n P0 a (fun x => if pairCount x = k then (1 : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro w _
  have h2 := pf (ι := Fin n) (A := Bool) (B := Bool) (fun i c => if rel w i then c else true)
    (fun _ c => sw a c)
    (fun z' => if pairCount (fun i => w i && z' i) = k then (1 : ℝ) else 0)
  simp_rw [site_rel] at h2
  unfold gmw
  rw [← h2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← pc_rel w z, mass_eq a z]
  ring

lemma pair_prob {n : ℕ} (P0 : ℝ) (i j : Fin n) (hij : i ≠ j) :
    ∑ w : Fin n → Bool, mass P0 w * (if w i = true ∧ w j = true then (1 : ℝ) else 0) =
      P0 ^ 2 := by
  have key : ∀ w : Fin n → Bool,
      mass P0 w * (if w i = true ∧ w j = true then (1 : ℝ) else 0) =
        ∏ l, (if l = i ∨ l = j then (if w l then P0 else 0) else sw P0 (w l)) := by
    intro w
    by_cases h : w i = true ∧ w j = true
    · rw [if_pos h, mul_one, mass_eq]
      apply Finset.prod_congr rfl
      intro l _
      by_cases hl : l = i ∨ l = j
      · rw [if_pos hl]
        rcases hl with rfl | rfl
        · simp [sw, h.1]
        · simp [sw, h.2]
      · rw [if_neg hl]
    · rw [if_neg h, mul_zero]
      symm
      rcases not_and_or.mp h with h' | h'
      · apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [h']
      · apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [h']
  simp_rw [key]
  have h2 : ∀ l : Fin n, ((if l = i ∨ l = j then (if (true : Bool) = true then P0 else 0)
      else sw P0 true) + (if l = i ∨ l = j then (if (false : Bool) = true then P0 else 0)
      else sw P0 false)) = if l = i ∨ l = j then P0 else 1 := by
    intro l
    by_cases hl : l = i ∨ l = j <;> simp [hl, sw]
  refine ((sum_prod_bool (fun l b => if l = i ∨ l = j then (if b then P0 else 0)
    else sw P0 b)).trans (Finset.prod_congr rfl (fun l _ => h2 l))).trans ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have h3 : (univ : Finset (Fin n)).filter (fun l => l = i ∨ l = j) = {i, j} := by
    ext l; simp
  rw [h3, Finset.card_pair hij]

lemma nb_card {n : ℕ} (i : Fin n) :
    ((univ : Finset (Fin n)).filter
      (fun j : Fin n => j.val + 1 = i.val ∨ i.val + 1 = j.val)).card ≤ 2 := by
  rw [Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((univ : Finset (Fin n)).filter (fun j : Fin n => j.val + 1 = i.val)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  have h2 : ((univ : Finset (Fin n)).filter (fun j : Fin n => i.val + 1 = j.val)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  omega

lemma em_bound {n : ℕ} (P0 : ℝ) (h0 : 0 ≤ P0) (h1 : P0 ≤ 1) :
    ∑ w : Fin n → Bool, mass P0 w * ∑ i : Fin n, (if rel w i then (1 : ℝ) else 0) ≤
      2 * n * P0 ^ 2 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hi : ∀ i : Fin n,
      ∑ w : Fin n → Bool, mass P0 w * (if rel w i then (1 : ℝ) else 0) ≤ 2 * P0 ^ 2 := by
    intro i
    have hle : ∀ w : Fin n → Bool, mass P0 w * (if rel w i then (1 : ℝ) else 0) ≤
        ∑ j ∈ (univ : Finset (Fin n)).filter
          (fun j : Fin n => j.val + 1 = i.val ∨ i.val + 1 = j.val),
          mass P0 w * (if w i = true ∧ w j = true then (1 : ℝ) else 0) := by
      intro w
      have hnn : ∀ j ∈ (univ : Finset (Fin n)).filter
          (fun j : Fin n => j.val + 1 = i.val ∨ i.val + 1 = j.val),
          0 ≤ mass P0 w * (if w i = true ∧ w j = true then (1 : ℝ) else 0) := by
        intro j _
        apply mul_nonneg (mass_nonneg h0 h1 w)
        split_ifs <;> norm_num
      by_cases hr : rel w i
      · obtain ⟨hw, j, hj, hwj⟩ := hr
        have hmem : j ∈ (univ : Finset (Fin n)).filter
            (fun j : Fin n => j.val + 1 = i.val ∨ i.val + 1 = j.val) := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj⟩
        refine le_trans ?_ (Finset.single_le_sum hnn hmem)
        rw [if_pos ⟨hw, j, hj, hwj⟩, if_pos ⟨hw, hwj⟩]
      · rw [if_neg hr, mul_zero]
        exact Finset.sum_nonneg hnn
    calc ∑ w : Fin n → Bool, mass P0 w * (if rel w i then (1 : ℝ) else 0)
        ≤ ∑ w : Fin n → Bool, ∑ j ∈ (univ : Finset (Fin n)).filter
          (fun j : Fin n => j.val + 1 = i.val ∨ i.val + 1 = j.val),
          mass P0 w * (if w i = true ∧ w j = true then (1 : ℝ) else 0) :=
          Finset.sum_le_sum (fun w _ => hle w)
      _ = ∑ j ∈ (univ : Finset (Fin n)).filter
          (fun j : Fin n => j.val + 1 = i.val ∨ i.val + 1 = j.val), P0 ^ 2 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_filter] at hj
          apply pair_prob
          intro hij
          rw [hij] at hj
          omega
      _ ≤ 2 * P0 ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have := nb_card i
          have h2 : (((univ : Finset (Fin n)).filter
            (fun j : Fin n => j.val + 1 = i.val ∨ i.val + 1 = j.val)).card : ℝ) ≤ 2 := by
            exact_mod_cast this
          nlinarith [sq_nonneg P0]
  calc ∑ i : Fin n, ∑ w : Fin n → Bool, mass P0 w * (if rel w i then (1 : ℝ) else 0)
      ≤ ∑ i : Fin n, 2 * P0 ^ 2 := Finset.sum_le_sum (fun i _ => hi i)
    _ = 2 * n * P0 ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end W291569

namespace W291569
open Finset OMA.S_mo_291569

lemma var_trick {α : Type} [Fintype α] (μ X : α → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (h1 : ∑ w, μ w = 1) : (∑ w, μ w * X w) ^ 2 ≤ ∑ w, μ w * X w ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ w, μ w * X w := ⟨_, rfl⟩
  have h0 : 0 ≤ ∑ w, μ w * (X w - m) ^ 2 :=
    Finset.sum_nonneg (fun w _ => mul_nonneg (hμ w) (sq_nonneg _))
  have h2 : ∑ w, μ w * (X w - m) ^ 2 =
      ∑ w, μ w * X w ^ 2 - 2 * m * ∑ w, μ w * X w + m ^ 2 * ∑ w, μ w := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [h2, h1, ← hm] at h0
  rw [← hm]
  nlinarith

lemma ml (n : ℕ) (P0 a b : ℝ) (hP0 : 0 ≤ P0) (hP1 : P0 ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (∑ k ∈ Finset.range (n + 1), |countMass n (P0 * a) k - countMass n (P0 * b) k|) ^ 2 ≤
      16 * (1 - (√a * √b + √(1 - a) * √(1 - b))) * n * P0 ^ 2 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 - (√a * √b + √(1 - a) * √(1 - b)) := ⟨_, rfl⟩
  rw [← hκ]
  have hκ0 : 0 ≤ κ := by rw [hκ]; linarith [rho_le_one ha0 ha1 hb0 hb1]
  obtain ⟨X, hX⟩ : ∃ X : (Fin n → Bool) → ℝ,
      ∀ w, X w = ∑ z : Fin n → Bool, |gmw w a z - gmw w b z| := ⟨_, fun _ => rfl⟩
  have hX0 : ∀ w, 0 ≤ X w := fun w => by
    rw [hX]; exact Finset.sum_nonneg (fun z _ => abs_nonneg _)
  have hμ0 : ∀ w : Fin n → Bool, 0 ≤ mass P0 w := mass_nonneg hP0 hP1
  have hk : ∀ k, |countMass n (P0 * a) k - countMass n (P0 * b) k| ≤
      ∑ w : Fin n → Bool, mass P0 w * ∑ z : Fin n → Bool,
        (if pairCount (fun i => w i && z i) = k then (1 : ℝ) else 0) *
          |gmw w a z - gmw w b z| := by
    intro k
    rw [cm_eq, cm_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hμ0 w), ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)) (hμ0 w)
    rw [← mul_sub, abs_mul]
    split_ifs <;> simp
  have hA : ∑ k ∈ Finset.range (n + 1), |countMass n (P0 * a) k - countMass n (P0 * b) k| ≤
      ∑ w, mass P0 w * X w := by
    calc ∑ k ∈ Finset.range (n + 1), |countMass n (P0 * a) k - countMass n (P0 * b) k|
        ≤ ∑ k ∈ Finset.range (n + 1), ∑ w : Fin n → Bool, mass P0 w * ∑ z : Fin n → Bool,
          (if pairCount (fun i => w i && z i) = k then (1 : ℝ) else 0) *
            |gmw w a z - gmw w b z| := Finset.sum_le_sum (fun k _ => hk k)
      _ = ∑ w : Fin n → Bool, mass P0 w * ∑ z : Fin n → Bool,
          (∑ k ∈ Finset.range (n + 1),
            (if pairCount (fun i => w i && z i) = k then (1 : ℝ) else 0)) *
            |gmw w a z - gmw w b z| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w _
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.sum_mul]
      _ ≤ ∑ w, mass P0 w * X w := by
          apply Finset.sum_le_sum
          intro w _
          apply mul_le_mul_of_nonneg_left _ (hμ0 w)
          rw [hX]
          apply Finset.sum_le_sum
          intro z _
          have : (∑ k ∈ Finset.range (n + 1),
              (if pairCount (fun i => w i && z i) = k then (1 : ℝ) else 0)) ≤ 1 := by
            rw [Finset.sum_ite_eq]; split_ifs <;> norm_num
          exact mul_le_of_le_one_left (abs_nonneg _) this
  have hB : ∀ w, X w ^ 2 ≤ 8 * κ * ∑ i : Fin n, (if rel w i then (1 : ℝ) else 0) := by
    intro w
    have h := hell (fun i : Fin n => if rel w i then a else 1)
      (fun i : Fin n => if rel w i then b else 1)
      (fun i => by split_ifs <;> linarith) (fun i => by split_ifs <;> linarith)
      (fun i => by split_ifs <;> linarith) (fun i => by split_ifs <;> linarith)
    have e : ∀ i : Fin n, (1 - (√(if rel w i then a else 1) * √(if rel w i then b else 1) +
        √(1 - (if rel w i then a else 1)) * √(1 - (if rel w i then b else 1)))) =
        κ * (if rel w i then (1 : ℝ) else 0) := by
      intro i
      by_cases hr : rel w i <;> simp [hr, hκ]
    have h' : X w ^ 2 ≤ 8 * ∑ i : Fin n,
        (1 - (√(if rel w i then a else 1) * √(if rel w i then b else 1) +
        √(1 - (if rel w i then a else 1)) * √(1 - (if rel w i then b else 1)))) := by
      rw [hX]; exact h
    calc X w ^ 2 ≤ _ := h'
      _ = 8 * ∑ i : Fin n, κ * (if rel w i then (1 : ℝ) else 0) := by
          congr 1
          exact Finset.sum_congr rfl (fun i _ => e i)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hC := var_trick (fun w : Fin n → Bool => mass P0 w) X hμ0 (mass_sum P0)
  have hD := em_bound (n := n) P0 hP0 hP1
  have h1 : ∑ w, mass P0 w * X w ^ 2 ≤
      ∑ w, mass P0 w * (8 * κ * ∑ i : Fin n, (if rel w i then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hB w) (hμ0 w))
  have h2 : ∑ w, mass P0 w * (8 * κ * ∑ i : Fin n, (if rel w i then (1 : ℝ) else 0)) =
      8 * κ * ∑ w, mass P0 w * ∑ i : Fin n, (if rel w i then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  have h3 : (∑ k ∈ Finset.range (n + 1),
      |countMass n (P0 * a) k - countMass n (P0 * b) k|) ^ 2 ≤ (∑ w, mass P0 w * X w) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun k _ => abs_nonneg _)) hA 2
  have h4 : 8 * κ * ∑ w, mass P0 w * ∑ i : Fin n, (if rel w i then (1 : ℝ) else 0) ≤
      8 * κ * (2 * n * P0 ^ 2) := mul_le_mul_of_nonneg_left hD (by positivity)
  have h5 : 8 * κ * (2 * n * P0 ^ 2) = 16 * κ * n * P0 ^ 2 := by ring
  linarith

lemma sqrt_sub_sq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√x - √y) ^ 2 * (x + y) ≤ 2 * (x - y) ^ 2 := by
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (u - v) ^ 2 * (u ^ 2 + v ^ 2) ≤ 2 * (u ^ 2 - v ^ 2) ^ 2 := by
    intro u v hu hv
    have e : 2 * (u ^ 2 - v ^ 2) ^ 2 - (u - v) ^ 2 * (u ^ 2 + v ^ 2) =
        (u - v) ^ 2 * (u ^ 2 + v ^ 2 + 4 * u * v) := by ring
    have : 0 ≤ (u - v) ^ 2 * (u ^ 2 + v ^ 2 + 4 * u * v) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have h := key (√x) (√y) (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h
  exact h

end W291569

theorem OMA.solution : type_of% @OMA.S_mo_291569.main := by
  intro n p q hp hq
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  have core : ∀ P0 a b : ℝ, 0 ≤ P0 → P0 ≤ 1 → 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      p = P0 * a → q = P0 * b → 1 / 2 ≤ a + b → 1 - p ≤ 2 - a - b →
      (∑ k ∈ Finset.range (n + 1),
        |OMA.S_mo_291569.countMass n p k - OMA.S_mo_291569.countMass n q k|) / 2 ≤
        4 * Real.sqrt ((n : ℝ) / (1 - p)) * |p - q| := by
    intro P0 a b hP0 hP1 ha0 ha1 hb0 hb1 hpe hqe hab hcomp
    have h := W291569.ml n P0 a b hP0 hP1 ha0 ha1 hb0 hb1
    rw [← hpe, ← hqe] at h
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ k ∈ Finset.range (n + 1),
        |OMA.S_mo_291569.countMass n p k - OMA.S_mo_291569.countMass n q k| := ⟨_, rfl⟩
    rw [← hY] at h ⊢
    have hY0 : 0 ≤ Y := by rw [hY]; exact Finset.sum_nonneg (fun k _ => abs_nonneg _)
    have s1 := W291569.sqrt_sub_sq a b ha0 hb0
    have s2 := W291569.sqrt_sub_sq (1 - a) (1 - b) (by linarith) (by linarith)
    have hκ : 1 - (√a * √b + √(1 - a) * √(1 - b)) =
        ((√a - √b) ^ 2 + (√(1 - a) - √(1 - b)) ^ 2) / 2 := by
      have a1 := Real.sq_sqrt ha0
      have a2 := Real.sq_sqrt hb0
      have a3 := Real.sq_sqrt (sub_nonneg.2 ha1)
      have a4 := Real.sq_sqrt (sub_nonneg.2 hb1)
      have e1 : (√a - √b) ^ 2 = √a ^ 2 - 2 * (√a * √b) + √b ^ 2 := by ring
      have e2 : (√(1 - a) - √(1 - b)) ^ 2 =
          √(1 - a) ^ 2 - 2 * (√(1 - a) * √(1 - b)) + √(1 - b) ^ 2 := by ring
      rw [e1, e2, a1, a2, a3, a4]
      ring
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (√a - √b) ^ 2 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (√(1 - a) - √(1 - b)) ^ 2 := ⟨_, rfl⟩
    rw [hκ, ← hA, ← hB] at h
    rw [← hA] at s1
    rw [← hB] at s2
    have hA0 : 0 ≤ A := by rw [hA]; exact sq_nonneg _
    have hB0 : 0 ≤ B := by rw [hB]; exact sq_nonneg _
    have h1p : 0 < 1 - p := by linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hAB : (A + B) * (1 - p) ≤ 6 * (a - b) ^ 2 := by
      have t1 : A * (1 - p) ≤ 4 * (a - b) ^ 2 := by
        have u1 : A * (1 - p) ≤ A * (2 * (a + b)) :=
          mul_le_mul_of_nonneg_left (by linarith) hA0
        linarith
      have t2 : B * (1 - p) ≤ 2 * (a - b) ^ 2 := by
        have u1 : B * (1 - p) ≤ B * (1 - a + (1 - b)) :=
          mul_le_mul_of_nonneg_left (by linarith) hB0
        have u2 : (1 - a - (1 - b)) ^ 2 = (a - b) ^ 2 := by ring
        linarith
      linarith
    have hpq : (p - q) ^ 2 = P0 ^ 2 * (a - b) ^ 2 := by rw [hpe, hqe]; ring
    have hmain : Y ^ 2 * (1 - p) ≤ 48 * (n * P0 ^ 2 * (a - b) ^ 2) := by
      have v1 := mul_le_mul_of_nonneg_right h h1p.le
      have v2 := mul_le_mul_of_nonneg_left hAB (by positivity : (0 : ℝ) ≤ 8 * n * P0 ^ 2)
      have v3 : 16 * ((A + B) / 2) * n * P0 ^ 2 * (1 - p) =
          8 * n * P0 ^ 2 * ((A + B) * (1 - p)) := by ring
      have v4 : 8 * n * P0 ^ 2 * (6 * (a - b) ^ 2) = 48 * (n * P0 ^ 2 * (a - b) ^ 2) := by ring
      linarith
    have hY2 : (Y / 2) ^ 2 ≤ (4 * Real.sqrt ((n : ℝ) / (1 - p)) * |p - q|) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs, hpq]
      have e : (4 : ℝ) ^ 2 * ((n : ℝ) / (1 - p)) * (P0 ^ 2 * (a - b) ^ 2) =
          (16 * (n * P0 ^ 2 * (a - b) ^ 2)) / (1 - p) := by
        field_simp
        ring
      rw [e, le_div_iff₀ h1p]
      have w0 : 0 ≤ (n : ℝ) * P0 ^ 2 * (a - b) ^ 2 := by positivity
      have e2 : (Y / 2) ^ 2 * (1 - p) = Y ^ 2 * (1 - p) / 4 := by ring
      rw [e2]
      linarith
    by_contra hcon
    push_neg at hcon
    have := pow_lt_pow_left₀ hcon (by positivity) two_ne_zero
    linarith
  rcases le_or_gt (max p q) (1 / 2) with hM | hM
  · by_cases hM0 : max p q = 0
    · have hp' : p = 0 := le_antisymm (by have := le_max_left p q; linarith) hp0
      have hq' : q = 0 := le_antisymm (by have := le_max_right p q; linarith) hq0
      rw [hp', hq']
      simp
    · have hMpos : 0 < max p q := lt_of_le_of_ne (le_max_of_le_left hp0) (Ne.symm hM0)
      have hl := le_max_left p q
      have hr := le_max_right p q
      have h2M : (0 : ℝ) < 2 * max p q := by linarith
      have hpa : p / (2 * max p q) ≤ 1 / 2 := by
        rw [div_le_iff₀ h2M]; linarith
      have hqa : q / (2 * max p q) ≤ 1 / 2 := by
        rw [div_le_iff₀ h2M]; linarith
      have hsum : max p q ≤ p + q := max_le (by linarith) (by linarith)
      apply core (2 * max p q) (p / (2 * max p q)) (q / (2 * max p q))
      · linarith
      · linarith
      · exact div_nonneg hp0 h2M.le
      · linarith
      · exact div_nonneg hq0 h2M.le
      · linarith
      · field_simp
      · field_simp
      · rw [← add_div, le_div_iff₀ h2M]; linarith
      · linarith
  · have hsum : max p q ≤ p + q := max_le (by linarith) (by linarith)
    apply core 1 p q (by norm_num) le_rfl hp0 hp1.le hq0 hq1 (by ring) (by ring)
    · linarith
    · linarith
