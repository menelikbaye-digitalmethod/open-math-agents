import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1
import Mathlib

/-!
Independent vertex inclusion converts fractional weights into an actual subset using the tangent to the cubic. Inverse square-root incidence weights give an unconditional degree-sequence criterion for modular extraction.
-/

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R4 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R4

open Finset
noncomputable section

def H1 : Prop :=
  let triples (N m : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A ∧ m ∣ p.2)
  let mass (A : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ x ∈ A, w x
  let energy (N m : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
    ∑ e ∈ triples N m A, w e.1 * w (e.1+e.2) * w (e.1+2*e.2)
  let score (N m : ℕ) (C D s : ℝ) (B : Finset ℕ) : ℝ :=
    3*D*s^2*B.card - C*(B.card + ((triples N m B).card : ℝ))
  ∀ (N m : ℕ) (A : Finset ℕ) (p : ℕ → ℝ) (C D : ℝ),
    0 < C → 0 < D → (∀ x ∈ A, 0 ≤ p x ∧ p x ≤ 1) → 0 < mass A p →
    C * (mass A p + energy N m A p) ≤ D * (mass A p)^3 →
    ∃ B ⊆ A, B.Nonempty ∧
      C*(B.card + ((triples N m B).card : ℝ)) ≤ D*(B.card : ℝ)^3 ∧
      (∀ X ⊆ A, score N m C D (mass A p) X ≤ score N m C D (mass A p) B)

theorem fractional_rounding : H1 := by
  classical
  let triples (N m : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A ∧ m ∣ p.2)
  let mass (A : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ x ∈ A, w x
  let energy (N m : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
    ∑ e ∈ triples N m A, w e.1 * w (e.1+e.2) * w (e.1+2*e.2)
  let score (N m : ℕ) (C D s : ℝ) (B : Finset ℕ) : ℝ :=
    3*D*s^2*B.card - C*(B.card + ((triples N m B).card : ℝ))
  let weight (A B : Finset ℕ) (p : ℕ → ℝ) : ℝ :=
    (∏ x ∈ B, p x) * ∏ x ∈ A \ B, (1-p x)
  have inclusion (A E : Finset ℕ) (hE : E ⊆ A) (p : ℕ → ℝ) :
      (∑ B ∈ A.powerset, if E ⊆ B then weight A B p else 0) = ∏ x ∈ E, p x := by
    classical
    let g := fun x => if x ∈ E then (0 : ℝ) else 1-p x
    calc
      _ = ∑ B ∈ A.powerset, (∏ x ∈ B, p x) * ∏ x ∈ A \ B, g x := by
        apply sum_congr rfl
        intro B hB
        by_cases h : E ⊆ B
        · rw [if_pos h]
          unfold weight
          congr 1
          apply prod_congr rfl
          intro x hx
          exact (if_neg (fun he => (mem_sdiff.mp hx).2 (h he))).symm
        · rw [if_neg h]
          obtain ⟨x,hx,hxb⟩ := not_subset.mp h
          rw [prod_eq_zero (mem_sdiff.mpr ⟨hE hx,hxb⟩) (show g x = 0 by simp [g,hx]), mul_zero]
      _ = ∏ x ∈ A, (p x + g x) := (prod_add p g A).symm
      _ = ∏ x ∈ A, (if x ∈ E then p x else 1) := by
        apply prod_congr rfl
        intro x hx
        by_cases h : x ∈ E <;> simp [g,h]
      _ = _ := by
        rw [prod_ite, prod_const_one, mul_one]
        congr 1
        ext x
        simp only [mem_filter]
        exact ⟨And.right,fun hx => ⟨hE hx,hx⟩⟩

  have expectation_mass (A : Finset ℕ) (p : ℕ → ℝ) :
      (∑ B ∈ A.powerset, weight A B p * B.card) = mass A p := by
    classical
    calc
      _ = ∑ B ∈ A.powerset, ∑ x ∈ A, if x ∈ B then weight A B p else 0 := by
        apply sum_congr rfl
        intro B hB
        have h : A.filter (fun x => x ∈ B) = B := by
          ext x
          simp only [mem_filter]
          exact ⟨And.right,fun hx => ⟨mem_powerset.mp hB hx,hx⟩⟩
        rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_comm]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        simpa using inclusion A {x} (singleton_subset_iff.mpr hx) p

  have expectation_energy (N m : ℕ) (A : Finset ℕ) (p : ℕ → ℝ) :
      (∑ B ∈ A.powerset, weight A B p * (triples N m B).card) = energy N m A p := by
    classical
    let V := fun e : ℕ × ℕ => ({e.1, e.1+e.2, e.1+2*e.2} : Finset ℕ)
    have member (B : Finset ℕ) (e : ℕ × ℕ) :
        e ∈ triples N m B ↔ V e ⊆ B ∧ e.2 ∈ Icc 1 N ∧ m ∣ e.2 := by
      simp [V, triples, insert_subset_iff, singleton_subset_iff, and_assoc, and_left_comm, and_comm]
    calc
      _ = ∑ B ∈ A.powerset, ∑ e ∈ triples N m A, if V e ⊆ B then weight A B p else 0 := by
        apply sum_congr rfl
        intro B hB
        have h : (triples N m A).filter (fun e => V e ⊆ B) = triples N m B := by
          ext e
          simp only [mem_filter, member]
          exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (mem_powerset.mp hB),h.2⟩,h.1⟩⟩
        rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_comm]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        rintro ⟨x,d⟩ he
        obtain ⟨hs,hd,-⟩ := (member A _).mp he
        have hd' : 0 < d := (mem_Icc.mp hd).1
        rw [inclusion A _ hs p]
        change (∏ y ∈ insert x (insert (x+d) {x+2*d}), p y) = _
        rw [prod_insert (by simp only [mem_insert, mem_singleton]; omega),
          prod_insert (by simp only [mem_singleton]; omega), prod_singleton]
        ring
  change ∀ (N m : ℕ) (A : Finset ℕ) (p : ℕ → ℝ) (C D : ℝ),
    0 < C → 0 < D → (∀ x ∈ A, 0 ≤ p x ∧ p x ≤ 1) → 0 < mass A p →
    C * (mass A p + energy N m A p) ≤ D * (mass A p)^3 →
    ∃ B ⊆ A, B.Nonempty ∧
      C*(B.card + ((triples N m B).card : ℝ)) ≤ D*(B.card : ℝ)^3 ∧
      (∀ X ⊆ A, score N m C D (mass A p) X ≤ score N m C D (mass A p) B)
  intro N m A p C D hC hD hp hs hcost
  let s := mass A p
  let F := score N m C D s
  obtain ⟨B,hBA,hmax⟩ := A.powerset.exists_max_image F ⟨A,mem_powerset.mpr (Subset.rfl)⟩
  have hw (X : Finset ℕ) (hX : X ∈ A.powerset) : 0 ≤ weight A X p := by
    apply mul_nonneg
    · exact prod_nonneg (fun x hx => (hp x (mem_powerset.mp hX hx)).1)
    · exact prod_nonneg (fun x hx => sub_nonneg.mpr (hp x (mem_sdiff.mp hx).1).2)
  have total : (∑ X ∈ A.powerset, weight A X p) = 1 := by
    simpa using inclusion A ∅ (empty_subset _) p
  have bound : (∑ X ∈ A.powerset, weight A X p * F X) ≤ F B := by
    calc
      _ ≤ ∑ X ∈ A.powerset, weight A X p * F B :=
        sum_le_sum fun X hX => mul_le_mul_of_nonneg_left (hmax X hX) (hw X hX)
      _ = F B := by rw [← sum_mul, total, one_mul]
  have ex : (∑ X ∈ A.powerset, weight A X p * F X) =
      (3*D*s^2-C)*s - C*energy N m A p := by
    calc
      _ = ∑ X ∈ A.powerset, ((3*D*s^2-C)*(weight A X p * X.card) -
          C*(weight A X p * (triples N m X).card)) := by
        apply sum_congr rfl
        intro X hX
        dsimp [F,score]
        ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum,
          expectation_mass, expectation_energy]
  rw [ex] at bound
  change C*(s + energy N m A p) ≤ D*s^3 at hcost
  have lb : 2*D*s^3 ≤ F B := by linarith only [bound,hcost]
  have hb : B.Nonempty := by
    by_contra! he
    have zz : F B = 0 := by simp [he,F,score,triples]
    have hpos : 0 < 2*D*s^3 := by change 0 < s at hs; positivity
    linarith
  refine ⟨B,mem_powerset.mp hBA,hb,?_,fun X hX => hmax X (mem_powerset.mpr hX)⟩
  have t : 0 ≤ D*((B.card : ℝ)-s)^2*(B.card+2*s) := by
    change 0 < s at hs
    positivity
  dsimp [F,score] at lb
  nlinarith only [lb,t]

lemma marginal_separation {N m : ℕ} {A B : Finset ℕ} {C D s : ℝ} (hBA : B ⊆ A)
:
  let triples (N m : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A ∧ m ∣ p.2)
  let score (N m : ℕ) (C D s : ℝ) (B : Finset ℕ) : ℝ :=
    3*D*s^2*B.card - C*(B.card + ((triples N m B).card : ℝ))
    ∀ (_ : ∀ X ⊆ A, score N m C D s X ≤ score N m C D s B),
    (∀ x ∈ B, C*(1 + ((triples N m B).card : ℝ) - (triples N m (B.erase x)).card)
      ≤ 3*D*s^2) ∧
    (∀ y ∈ A, y ∉ B → 3*D*s^2 ≤
      C*(1 + ((triples N m (insert y B)).card : ℝ) - (triples N m B).card)) := by
  intro triples score hmax
  constructor
  · intro x hx
    have he := hmax (B.erase x) ((erase_subset x B).trans hBA)
    have hcard : ((B.erase x).card : ℝ)+1 = B.card := by
      exact_mod_cast card_erase_add_one hx
    unfold score at he
    rw [← hcard] at he
    linarith only [he]
  · intro y hy hyB
    have he := hmax (insert y B) (insert_subset hy hBA)
    unfold score at he
    rw [card_insert_of_notMem hyB, Nat.cast_add, Nat.cast_one] at he
    linarith only [he]

def H2 : Prop :=
  let triples (N m : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A ∧ m ∣ p.2)
  let mass (A : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ x ∈ A, w x
  let energy (N m : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
    ∑ e ∈ triples N m A, w e.1 * w (e.1+e.2) * w (e.1+2*e.2)
  let vertices (e : ℕ × ℕ) : Finset ℕ := {e.1, e.1+e.2, e.1+2*e.2}
  let degree (N m : ℕ) (A : Finset ℕ) (x : ℕ) : ℕ :=
    ((triples N m A).filter (fun e => x ∈ vertices e)).card
  let discount (N m : ℕ) (A : Finset ℕ) (x : ℕ) : ℝ :=
    1 / Real.sqrt (1 + degree N m A x)
  ∃ L : ℕ, 0 < L ∧ ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < (triples N 1 A).card →
    N*A.card < ((A ×ˢ A).image (fun e => e.1+e.2)).card^2 →
    (∀ m k : ℕ, 0 < m → m ≤ 12^k →
      3*(N:ℝ)*(mass A (discount N m A))^2 < 4*((A.card:ℝ)^3*9^k)) →
    ∃ (m k : ℕ) (w : ℕ → ℝ) (u : ℝ), 0 < m ∧ m ≤ 12^k ∧ 0 < u ∧
      (∀ x ∈ A, 0 ≤ w x ∧ w x ≤ u) ∧ 0 < mass A w ∧
      ((A.card : ℝ)^3 * 9^k) * (u^2 * mass A w + energy N m A w) ≤
        (L:ℝ)*N*(mass A w)^3

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1.H2 := by
  classical
  let triples (N m : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A ∧ m ∣ p.2)
  let mass (A : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ x ∈ A, w x
  let energy (N m : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
    ∑ e ∈ triples N m A, w e.1 * w (e.1+e.2) * w (e.1+2*e.2)
  let vertices (e : ℕ × ℕ) : Finset ℕ := {e.1, e.1+e.2, e.1+2*e.2}
  let degree (N m : ℕ) (A : Finset ℕ) (x : ℕ) : ℕ :=
    ((triples N m A).filter (fun e => x ∈ vertices e)).card
  let discount (N m : ℕ) (A : Finset ℕ) (x : ℕ) : ℝ :=
    1 / Real.sqrt (1 + degree N m A x)
  have discount_bounds (N m : ℕ) (A : Finset ℕ) (x : ℕ) :
      0 < discount N m A x ∧ discount N m A x ≤ 1 ∧
      (degree N m A x : ℝ) * (discount N m A x)^2 ≤ 1 := by
    let d : ℝ := degree N m A x
    have hd : 0 ≤ d := Nat.cast_nonneg _
    have h : 1 ≤ Real.sqrt (1+d) := (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)
    change 0 < 1 / Real.sqrt (1+d) ∧ 1 / Real.sqrt (1+d) ≤ 1 ∧ d*(1 / Real.sqrt (1+d))^2 ≤ 1
    refine ⟨by positivity,(div_le_iff₀ (by linarith)).mpr (by linarith),?_⟩
    rw [div_pow, Real.sq_sqrt (by positivity), one_pow, ← mul_div_assoc, mul_one]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

  have degree_energy (N m : ℕ) (A : Finset ℕ) :
      3 * energy N m A (discount N m A) ≤ mass A (discount N m A) := by
    classical
    let w := discount N m A
    have hw (x : ℕ) := discount_bounds N m A x
    unfold energy
    rw [mul_sum]
    calc
      _ ≤ ∑ e ∈ triples N m A, ∑ x ∈ A, if x ∈ vertices e then (w x)^3 else 0 := by
        apply sum_le_sum
        rintro ⟨x,d⟩ he
        obtain ⟨hp,hy,hz,-⟩ := mem_filter.mp he
        obtain ⟨hx,hd⟩ := mem_product.mp hp
        have hd' : 0 < d := (mem_Icc.mp hd).1
        have hV : vertices (x,d) ⊆ A := by
          simpa only [vertices, insert_subset_iff, singleton_subset_iff] using And.intro hx (And.intro hy hz)
        have hF : A.filter (fun t => t ∈ vertices (x,d)) = vertices (x,d) := by
          ext t
          simp only [mem_filter]
          exact ⟨And.right, fun ht => ⟨hV ht,ht⟩⟩
        rw [← sum_filter, hF]
        change 3*(w x * w (x+d) * w (x+2*d)) ≤ ∑ y ∈ insert x (insert (x+d) {x+2*d}), (w y)^3
        rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega),
          sum_insert (by simp only [mem_singleton]; omega), sum_singleton]
        have hn : 0 ≤ w x + w (x+d) + w (x+2*d) :=
          add_nonneg (add_nonneg (hw x).1.le (hw _).1.le) (hw _).1.le
        nlinarith only [mul_nonneg hn (add_nonneg (add_nonneg (sq_nonneg (w x-w (x+d)))
          (sq_nonneg (w (x+d)-w (x+2*d)))) (sq_nonneg (w (x+2*d)-w x)))]
      _ = ∑ x ∈ A, (degree N m A x : ℝ) * (w x)^3 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        calc
          _ = ((degree N m A x : ℝ)*(w x)^2)*w x := by ring
          _ ≤ 1*w x := mul_le_mul_of_nonneg_right (hw x).2.2 (hw x).1.le
          _ = _ := one_mul _

  have normalize {N m : ℕ} {A : Finset ℕ} {w : ℕ → ℝ} {u C D : ℝ}
      (hu : 0 < u) (hs : 0 < mass A w)
      (hc : C*(u^2*mass A w + energy N m A w) ≤ D*(mass A w)^3) :
      0 < mass A (fun x => w x/u) ∧
      C*(mass A (fun x => w x/u) + energy N m A (fun x => w x/u)) ≤
        D*(mass A (fun x => w x/u))^3 := by
    have hmass : mass A (fun x => w x/u) = mass A w / u := by
      simp only [mass,sum_div]
    have henergy : energy N m A (fun x => w x/u) = energy N m A w / u^3 := by
      unfold energy
      rw [sum_div]
      apply sum_congr rfl
      intro e he
      ring
    rw [hmass,henergy]
    refine ⟨div_pos hs hu,?_⟩
    have scale := (div_le_div_iff_of_pos_right (pow_pos hu 3)).mpr hc
    calc
      _ = C*(u^2*mass A w + energy N m A w)/u^3 := by field_simp
      _ ≤ D*(mass A w)^3/u^3 := scale
      _ = _ := by ring

  have rounding_to_nat (hr : H1) {A : Finset ℕ} {N m k L : ℕ}
      (ha : 0 < A.card) (hL : 0 < L) (hN : 0 < N) (p : ℕ → ℝ)
      (hp : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ 1) (hs : 0 < mass A p)
      (hc : ((A.card:ℝ)^3*9^k)*(mass A p + energy N m A p) ≤ ((L:ℝ)*N)*(mass A p)^3) :
      ∃ B ⊆ A, B.Nonempty ∧ A.card^3*9^k*(B.card+(triples N m B).card) ≤ L*N*B.card^3 := by
    obtain ⟨B,hBA,hB,h,-⟩ := hr N m A p ((A.card:ℝ)^3*9^k) ((L:ℝ)*N)
      (by positivity) (by positivity) hp hs hc
    exact ⟨B,hBA,hB,by exact_mod_cast h⟩
  rintro hr ⟨L,hL,hcase⟩
  refine ⟨L,?_⟩
  intro N A hN hA hf hi ht hsum
  have hT : N < (triples N 1 A).card := by simpa [triples] using ht
  have ha : 0 < A.card := by
    apply card_pos.mpr
    by_contra! he
    simp [he,triples] at hT
  let good := fun m k : ℕ => 4*((A.card:ℝ)^3*9^k) ≤ 3*(N:ℝ)*(mass A (discount N m A))^2
  by_cases h : ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧ good m k
  · obtain ⟨m,k,hm,hk,hd⟩ := h
    let p := discount N m A
    have hp : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ 1 :=
      fun x _ => ⟨(discount_bounds N m A x).1.le, (discount_bounds N m A x).2.1⟩
    have hs : 0 < mass A p := sum_pos (fun x _ => (discount_bounds N m A x).1) (card_pos.mp ha)
    have he : 3*energy N m A p ≤ mass A p := degree_energy N m A
    let C := (A.card:ℝ)^3*9^k
    have hC : 0 ≤ C := by dsimp [C]; positivity
    change 4*C ≤ 3*(N:ℝ)*(mass A p)^2 at hd
    have hbudget : C*(mass A p + energy N m A p) ≤ (N:ℝ)*(mass A p)^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left he hC, mul_le_mul_of_nonneg_right hd hs.le]
    have hNL : (N:ℝ) ≤ (L:ℝ)*N := by
      have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    obtain ⟨B,hBA,hB,hb⟩ := rounding_to_nat (A:=A) (N:=N) (m:=m) (k:=k) (L:=L) hr ha hL hN p hp hs
      (hbudget.trans (mul_le_mul_of_nonneg_right hNL (pow_nonneg hs.le 3)))
    exact ⟨B,hBA,hB,m,k,hm,hk,hb⟩
  · obtain ⟨m,k,w,u,hm,hk,hu,hw,hs,hc⟩ := hcase N A hN hA hf hi hT hsum
      (fun m k hm hk => lt_of_not_ge (fun hh => h ⟨m,k,hm,hk,hh⟩))
    obtain ⟨hpos,hcost⟩ := normalize (N:=N) (m:=m) (A:=A) (w:=w) (C:=((A.card:ℝ)^3*9^k)) (D:=((L:ℝ)*N)) hu hs hc
    obtain ⟨B,hBA,hB,hb⟩ := rounding_to_nat (A:=A) (N:=N) (m:=m) (k:=k) (L:=L) hr ha hL hN (fun x => w x/u)
      (fun x hx => ⟨div_nonneg (hw x hx).1 hu.le,(div_le_one hu).mpr (hw x hx).2⟩) hpos hcost
    exact ⟨B,hBA,hB,m,k,hm,hk,hb⟩

end

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R4
