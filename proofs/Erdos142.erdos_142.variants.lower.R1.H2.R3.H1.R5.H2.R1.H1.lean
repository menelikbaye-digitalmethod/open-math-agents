import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1
import Mathlib

/-!
Hypergraph containers for k-term arithmetic progressions.

The proof is the container algorithm of Balogh, Morris and Samotij and of Saxton and Thomason
(max-degree vertices, links), in a form adapted to bounded pair codegrees: only vertex degrees
are capped, the cap being proportional to the degree in the current container. Containers are
counted as leaves of a decision tree with a bounded number of yes branches.
-/

namespace OMA.Cont

open scoped Classical


open Finset

/-- `Cov Good g Q`: at most `g` good containers cover all sets with property `Q`. -/
def Cov (Good : Finset ℕ → Prop) (g : ℕ) (Q : Finset ℕ → Prop) : Prop :=
  ∃ F : Finset (Finset ℕ), F.card ≤ g ∧ (∀ D ∈ F, Good D) ∧ ∀ S, Q S → ∃ D ∈ F, S ⊆ D

variable {Good : Finset ℕ → Prop}

lemma Cov.mono {g g' : ℕ} {Q Q' : Finset ℕ → Prop} (h : Cov Good g Q) (hg : g ≤ g')
    (hQ : ∀ S, Q' S → Q S) : Cov Good g' Q' := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1.trans hg, h2, fun S hS => h3 S (hQ S hS)⟩

lemma Cov.split {g g' : ℕ} {Q Q1 Q2 : Finset ℕ → Prop} (h1 : Cov Good g Q1)
    (h2 : Cov Good g' Q2) (hQ : ∀ S, Q S → Q1 S ∨ Q2 S) : Cov Good (g+g') Q := by
  obtain ⟨F, a1, a2, a3⟩ := h1
  obtain ⟨G, b1, b2, b3⟩ := h2
  refine ⟨F ∪ G, (card_union_le _ _).trans (by omega), ?_, ?_⟩
  · intro D hD
    rcases mem_union.mp hD with h | h
    · exact a2 D h
    · exact b2 D h
  · intro S hS
    rcases hQ S hS with h | h
    · obtain ⟨D, hD, hs⟩ := a3 S h
      exact ⟨D, mem_union_left _ hD, hs⟩
    · obtain ⟨D, hD, hs⟩ := b3 S h
      exact ⟨D, mem_union_right _ hD, hs⟩

variable {ι : Type} (V : Finset ℕ) (w : ℕ → ℕ) (t K W : ℕ)

/-- Degree of a vertex. -/
def dg (E : Finset ι) (σ : ι → Finset ℕ) (v : ℕ) : ℕ := (E.filter fun i => v ∈ σ i).card

lemma sum_dg (E : Finset ι) (σ : ι → Finset ℕ) (R : Finset ℕ) :
    ∑ v ∈ R, dg E σ v = ∑ i ∈ E, (R ∩ σ i).card := by
  simp only [dg, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter, filter_mem_eq_inter]

structure St (r q C a : ℕ) (E : Finset ι) (σ : ι → Finset ℕ) : Prop where
  card : ∀ i ∈ E, (σ i).card = r
  sub : ∀ i ∈ E, σ i ⊆ V
  cod : ∀ u v, u ≠ v → (E.filter fun i => u ∈ σ i ∧ v ∈ σ i).card ≤ K
  deg : ∀ v, q * dg E σ v ≤ C * w v
  big : ∀ i ∈ E, ∀ v ∈ σ i, q * t^(r-1) * K ≤ w v
  size : W ≤ a * q * E.card

/-- Choice of a vertex of large degree. -/
lemma exists_vertex {E : Finset ι} {σ : ι → Finset ℕ} {r : ℕ} (hr : 1 ≤ r)
    (hc : ∀ i ∈ E, (σ i).card = r) (hs : ∀ i ∈ E, σ i ⊆ V) (hE : 0 < E.card) :
    ∃ u ∈ V, E.card ≤ V.card * dg E σ u ∧ 0 < dg E σ u := by
  have h1 : E.card ≤ ∑ v ∈ V, dg E σ v := by
    rw [sum_dg, card_eq_sum_ones]
    refine sum_le_sum fun i hi => ?_
    rw [inter_eq_right.mpr (hs i hi), hc i hi]
    exact hr
  have : ∃ u ∈ V, E.card ≤ V.card * dg E σ u := by
    by_contra! h
    have hV : V.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at h1; simp [h1] at hE
    have h2 : ∑ v ∈ V, V.card * dg E σ v < ∑ v ∈ V, E.card := sum_lt_sum_of_nonempty hV h
    rw [← mul_sum, sum_const, smul_eq_mul] at h2
    exact absurd h1 (not_le.mpr (lt_of_mul_lt_mul_left h2 (Nat.zero_le _)))
  obtain ⟨u, hu, h⟩ := this
  refine ⟨u, hu, h, ?_⟩
  rcases Nat.eq_zero_or_pos (dg E σ u) with h0 | h0
  · rw [h0] at h; omega
  · exact h0

/-- The vertices that reached the degree cap. -/
def sat (q C : ℕ) (Es : Finset ι) (ρ : ι → Finset ℕ) : Finset ℕ :=
  V.filter fun v => C * w v ≤ q * t * dg Es ρ v

/-- The live edges. -/
noncomputable def live (q C : ℕ) (E : Finset ι) (σ : ι → Finset ℕ) (Es : Finset ι)
    (ρ : ι → Finset ℕ) (R : Finset ℕ) : Finset ι :=
  E.filter fun i => i ∉ Es ∧ Disjoint (σ i) (R ∪ sat V w t q C Es ρ)

/-- Invariant inside one round. -/
structure Inv (r q C : ℕ) (E : Finset ι) (σ : ι → Finset ℕ) (Es : Finset ι)
    (ρ : ι → Finset ℕ) (R : Finset ℕ) (Y : ℕ) : Prop where
  R_sub : R ⊆ V
  E_sub : Es ⊆ E
  ρ_sub : ∀ i ∈ Es, ρ i ⊆ σ i
  ρ_card : ∀ i ∈ Es, (ρ i).card = r
  deg : ∀ v, q * t * dg Es ρ v ≤ (C+1) * w v
  count : Y * E.card ≤ 4 * V.card * Es.card

variable {V w t K W}

lemma dg_mono {E E' : Finset ι} {σ σ' : ι → Finset ℕ} (h : E ⊆ E')
    (hs : ∀ i ∈ E, σ i ⊆ σ' i) (v : ℕ) : dg E σ v ≤ dg E' σ' v := by
  refine card_le_card fun i hi => ?_
  rw [mem_filter] at hi ⊢
  exact ⟨h hi.1, hs i hi.1 hi.2⟩

/-- If neither stopping rule applies, many edges are live. -/
lemma live_big {r k q C a : ℕ} {E : Finset ι} {σ : ι → Finset ℕ} {Es : Finset ι}
    {ρ : ι → Finset ℕ} {R : Finset ℕ} {Y : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hq : 1 ≤ q) (hrk : r ≤ k)
    (st : St V w t K W (r+1) q C a E σ) (inv : Inv V w t r q C E σ Es ρ R Y)
    (hA : 4 * ∑ v ∈ R, dg E σ v < E.card) (hB : 4 * k * t * Es.card < E.card) :
    E.card ≤ 4 * (live V w t q C E σ Es ρ R).card := by
  set X := sat V w t q C Es ρ
  have hX : ∑ v ∈ X, dg E σ v ≤ t * (k * Es.card) := by
    have h1 : ∑ v ∈ X, dg E σ v ≤ ∑ v ∈ X, t * dg Es ρ v := by
      refine sum_le_sum fun v hv => ?_
      have hv := (mem_filter.mp hv).2
      have := (st.deg v).trans hv
      rw [mul_assoc] at this
      exact Nat.le_of_mul_le_mul_left this hq
    refine h1.trans ?_
    rw [← mul_sum, sum_dg]
    refine Nat.mul_le_mul_left _ ?_
    rw [mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    exact (card_le_card inter_subset_right).trans ((inv.ρ_card i hi).le.trans hrk)
  have hEs : Es.card ≤ t * (k * Es.card) := by
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos ht hk)
  have key : E ⊆ live V w t q C E σ Es ρ R ∪ (Es ∪ (R ∪ X).biUnion
      fun v => E.filter fun i => v ∈ σ i) := by
    intro i hi
    by_cases h : i ∈ live V w t q C E σ Es ρ R
    · exact mem_union_left _ h
    refine mem_union_right _ ?_
    by_cases h2 : i ∈ Es
    · exact mem_union_left _ h2
    refine mem_union_right _ ?_
    have : ¬ Disjoint (σ i) (R ∪ X) := fun hd => h (mem_filter.mpr ⟨hi, h2, hd⟩)
    obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.mp this
    exact mem_biUnion.mpr ⟨v, hv', mem_filter.mpr ⟨hi, hv⟩⟩
  have h1 := card_le_card key
  have h2 := card_union_le (live V w t q C E σ Es ρ R) (Es ∪ (R ∪ X).biUnion
      fun v => E.filter fun i => v ∈ σ i)
  have h3 := card_union_le Es ((R ∪ X).biUnion fun v => E.filter fun i => v ∈ σ i)
  have h4 : ((R ∪ X).biUnion fun v => E.filter fun i => v ∈ σ i).card
      ≤ ∑ v ∈ R, dg E σ v + ∑ v ∈ X, dg E σ v := by
    refine card_biUnion_le.trans ?_
    have := sum_union_inter (s₁ := R) (s₂ := X) (f := fun v => dg E σ v)
    change ∑ v ∈ R ∪ X, dg E σ v ≤ _
    omega
  have h5 : 4 * k * t * Es.card = 4 * (t * (k * Es.card)) := by ring
  -- E ≤ live + Es + R + X with Es, R, X each below a quarter
  omega

lemma exists_live {r k q C a : ℕ} {E : Finset ι} {σ : ι → Finset ℕ} {Es : Finset ι}
    {ρ : ι → Finset ℕ} {R : Finset ℕ} {Y : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hq : 1 ≤ q) (hrk : r ≤ k)
    (st : St V w t K W (r+1) q C a E σ) (inv : Inv V w t r q C E σ Es ρ R Y)
    (hA : 4 * ∑ v ∈ R, dg E σ v < E.card) (hB : 4 * k * t * Es.card < E.card) :
    ∃ u ∈ V, u ∉ R ∧ E.card ≤ 4 * V.card * dg (live V w t q C E σ Es ρ R) σ u := by
  have h := live_big hk ht hq hrk st inv hA hB
  have hsub : live V w t q C E σ Es ρ R ⊆ E := filter_subset _ _
  obtain ⟨u, hu, h1, h2⟩ := exists_vertex V (E := live V w t q C E σ Es ρ R) (σ := σ)
    (r := r+1) (by omega) (fun i hi => st.card i (hsub hi)) (fun i hi => st.sub i (hsub hi))
    (by omega)
  refine ⟨u, hu, ?_, ?_⟩
  · intro hR
    obtain ⟨i, hi⟩ := card_pos.mp h2
    obtain ⟨hi, hui⟩ := mem_filter.mp hi
    exact disjoint_left.mp (mem_filter.mp hi).2.2 hui (mem_union_left _ hR)
  · rw [mul_assoc]; omega

/-- The yes step keeps the invariant. -/
lemma yes_step {r q C a : ℕ} {E : Finset ι} {σ : ι → Finset ℕ} {Es : Finset ι}
    {ρ : ι → Finset ℕ} {R : Finset ℕ} {Y : ℕ} (hr : 1 ≤ r)
    (st : St V w t K W (r+1) q C a E σ) (inv : Inv V w t r q C E σ Es ρ R Y) {u : ℕ}
    (hu : E.card ≤ 4 * V.card * dg (live V w t q C E σ Es ρ R) σ u) :
    Inv V w t r q C E σ (Es ∪ (live V w t q C E σ Es ρ R).filter fun i => u ∈ σ i)
      (fun i => if i ∈ Es then ρ i else (σ i).erase u) R (Y+1) := by
  set A := (live V w t q C E σ Es ρ R).filter fun i => u ∈ σ i with hA
  have hlive : ∀ i ∈ A, i ∈ E ∧ i ∉ Es ∧ Disjoint (σ i) (R ∪ sat V w t q C Es ρ) ∧ u ∈ σ i := by
    intro i hi
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hi
    exact ⟨h1, h2, h3, h⟩
  refine ⟨inv.R_sub, ?_, ?_, ?_, ?_, ?_⟩
  · exact union_subset inv.E_sub fun i hi => (hlive i hi).1
  · intro i hi
    split_ifs with h
    · exact inv.ρ_sub i h
    · exact erase_subset _ _
  · intro i hi
    split_ifs with h
    · exact inv.ρ_card i h
    · have hi := (mem_union.mp hi).resolve_left h
      rw [card_erase_of_mem (hlive i hi).2.2.2, st.card i (hlive i hi).1]
      omega
  · intro v
    set ρ' : ι → Finset ℕ := fun i => if i ∈ Es then ρ i else (σ i).erase u
    by_cases hv : ∃ i ∈ A, v ∈ σ i ∧ v ≠ u
    · obtain ⟨i, hi, hvi, hvu⟩ := hv
      have hV : v ∈ V := st.sub i (hlive i hi).1 hvi
      have hns : v ∉ sat V w t q C Es ρ := fun h =>
        disjoint_left.mp (hlive i hi).2.2.1 hvi (mem_union_right _ h)
      have hlt : q * t * dg Es ρ v < C * w v := by
        by_contra! h
        exact hns (mem_filter.mpr ⟨hV, h⟩)
      have hsub : (Es ∪ A).filter (fun i => v ∈ ρ' i) ⊆ Es.filter (fun i => v ∈ ρ i) ∪
          E.filter fun i => u ∈ σ i ∧ v ∈ σ i := by
        intro j hj
        obtain ⟨hj, hvj⟩ := mem_filter.mp hj
        by_cases h : j ∈ Es
        · simp only [ρ', if_pos h] at hvj
          exact mem_union_left _ (mem_filter.mpr ⟨h, hvj⟩)
        · simp only [ρ', if_neg h] at hvj
          have hj := hlive j ((mem_union.mp hj).resolve_left h)
          exact mem_union_right _ (mem_filter.mpr ⟨hj.1, hj.2.2.2, mem_of_mem_erase hvj⟩)
      have h1 : dg (Es ∪ A) ρ' v ≤ dg Es ρ v + K :=
        (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (st.cod u v hvu.symm) _))
      have h2 : q * t * K ≤ w v := by
        refine le_trans ?_ (st.big i (hlive i hi).1 v hvi)
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
        rw [Nat.add_sub_cancel]
        exact Nat.le_self_pow (by omega) _
      calc _ ≤ q * t * (dg Es ρ v + K) := Nat.mul_le_mul_left _ h1
        _ = q * t * dg Es ρ v + q * t * K := by ring
        _ ≤ C * w v + w v := by omega
        _ = _ := by ring
    · push Not at hv
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (inv.deg v)
      intro j hj
      obtain ⟨hj, hvj⟩ := mem_filter.mp hj
      by_cases h : j ∈ Es
      · simp only [ρ', if_pos h] at hvj
        exact mem_filter.mpr ⟨h, hvj⟩
      · simp only [ρ', if_neg h] at hvj
        exact absurd (hv j ((mem_union.mp hj).resolve_left h) (mem_of_mem_erase hvj))
          (ne_of_mem_erase hvj)
  · have hd : Disjoint Es A := disjoint_right.mpr fun i hi => (hlive i hi).2.1
    rw [card_union_of_disjoint hd]
    have := inv.count
    change E.card ≤ 4 * V.card * A.card at hu
    nlinarith

/-- One round, as a decision tree. -/
lemma round_tree {r k q C a g : ℕ} {E : Finset ι} {σ : ι → Finset ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hrk : r ≤ k) (st : St V w t K W (r+1) q C a E σ)
    (Q : Finset ℕ → Prop)
    (hA : ∀ R ⊆ V, W ≤ 4 * a * C * ∑ v ∈ R, w v → Cov Good g fun S => Q S ∧ Disjoint S R)
    (hB : ∀ (E' : Finset ι) (σ' : ι → Finset ℕ), St V w t K W r (q*t) (C+1) (4*k*a) E' σ' →
      Cov Good g fun S => Q S ∧ ∀ i ∈ E', ¬ σ' i ⊆ S) :
    ∀ (L : ℕ) (Es : Finset ι) (ρ : ι → Finset ℕ) (R : Finset ℕ) (Y y : ℕ),
      Inv V w t r q C E σ Es ρ R Y → Y + y = V.card / t + 1 → (V.card - R.card) + y ≤ L →
      Cov Good (g * (L+1)^y) fun S => Q S ∧ (∀ i ∈ E, ¬ σ i ⊆ S) ∧ Disjoint S R ∧
        ∀ i ∈ Es, ¬ ρ i ⊆ S := by
  intro L
  induction L with
  | zero =>
    intro Es ρ R Y y inv hy hL
    have hy0 : y = 0 := by omega
    have : R = V := eq_of_subset_of_card_le inv.R_sub (by omega)
    by_cases h1 : E.card ≤ 4 * ∑ v ∈ R, dg E σ v
    · refine (hA R inv.R_sub ?_).mono (by subst hy0; simp) fun S h => ⟨h.1, h.2.2.1⟩
      calc W ≤ a * q * E.card := st.size
        _ ≤ a * q * (4 * ∑ v ∈ R, dg E σ v) := Nat.mul_le_mul_left _ h1
        _ = 4 * a * ∑ v ∈ R, q * dg E σ v := by rw [← mul_sum]; ring
        _ ≤ 4 * a * ∑ v ∈ R, C * w v := Nat.mul_le_mul_left _ (sum_le_sum fun v _ => st.deg v)
        _ = _ := by rw [← mul_sum]; ring
    · exfalso
      apply h1
      rw [this, sum_dg]
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by norm_num))
      rw [card_eq_sum_ones]
      refine sum_le_sum fun i hi => ?_
      rw [inter_eq_right.mpr (st.sub i hi), st.card i hi]
      omega
  | succ L ih =>
    intro Es ρ R Y y inv hy hL
    have hgg : g ≤ g * (L+1+1)^y := Nat.le_mul_of_pos_right _ (by positivity)
    by_cases h1 : E.card ≤ 4 * ∑ v ∈ R, dg E σ v
    · refine (hA R inv.R_sub ?_).mono hgg fun S h => ⟨h.1, h.2.2.1⟩
      calc W ≤ a * q * E.card := st.size
        _ ≤ a * q * (4 * ∑ v ∈ R, dg E σ v) := Nat.mul_le_mul_left _ h1
        _ = 4 * a * ∑ v ∈ R, q * dg E σ v := by rw [← mul_sum]; ring
        _ ≤ 4 * a * ∑ v ∈ R, C * w v := Nat.mul_le_mul_left _ (sum_le_sum fun v _ => st.deg v)
        _ = _ := by rw [← mul_sum]; ring
    by_cases h2 : E.card ≤ 4 * k * t * Es.card
    · refine (hB Es ρ ?_).mono hgg fun S h => ⟨h.1, h.2.2.2⟩
      refine ⟨inv.ρ_card, fun i hi => (inv.ρ_sub i hi).trans (st.sub i (inv.E_sub hi)), ?_,
        inv.deg, ?_, ?_⟩
      · intro u v huv
        refine (card_le_card fun i hi => ?_).trans (st.cod u v huv)
        rw [mem_filter] at hi ⊢
        exact ⟨inv.E_sub hi.1, inv.ρ_sub i hi.1 hi.2.1, inv.ρ_sub i hi.1 hi.2.2⟩
      · intro i hi v hv
        have := st.big i (inv.E_sub hi) v (inv.ρ_sub i hi hv)
        obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
        rw [Nat.add_sub_cancel] at this ⊢
        refine le_trans (le_of_eq ?_) this
        rw [pow_succ]; ring
      · refine st.size.trans ((Nat.mul_le_mul_left _ h2).trans (le_of_eq ?_))
        ring
    push Not at h1 h2
    obtain ⟨u, huV, huR, hu⟩ := exists_live hk ht hq hrk st inv h1 h2
    have hEpos : 0 < E.card := by omega
    have hRV : R.card < V.card := card_lt_card
      ⟨inv.R_sub, fun h => huR (h huV)⟩
    have hy1 : 1 ≤ y := by
      by_contra h0
      have hY : Y = V.card / t + 1 := by omega
      have hYt : V.card < Y * t := by
        rw [hY]; exact (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
      have hc := inv.count
      have h3 : V.card * E.card < V.card * E.card := by
        calc V.card * E.card ≤ Y * t * E.card := Nat.mul_le_mul_right _ hYt.le
          _ = t * (Y * E.card) := by ring
          _ ≤ t * (4 * V.card * Es.card) := Nat.mul_le_mul_left _ hc
          _ = V.card * (4 * 1 * t * Es.card) := by ring
          _ ≤ V.card * (4 * k * t * Es.card) := by gcongr
          _ < V.card * E.card := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      exact lt_irrefl _ h3
    obtain ⟨z, rfl⟩ : ∃ z, y = z+1 := ⟨y-1, by omega⟩
    have hyes := ih _ _ R (Y+1) z (yes_step hr st inv hu) (by omega) (by omega)
    have hno := ih Es ρ (insert u R) Y (z+1)
      ⟨insert_subset huV inv.R_sub, inv.E_sub, inv.ρ_sub, inv.ρ_card, inv.deg, inv.count⟩ hy
      (by rw [card_insert_of_notMem huR]; omega)
    refine (hyes.split (Q := fun S => Q S ∧ (∀ i ∈ E, ¬ σ i ⊆ S) ∧ Disjoint S R ∧
        ∀ i ∈ Es, ¬ ρ i ⊆ S) hno ?_).mono ?_ fun S h => h
    · rintro S ⟨hQ, hE, hR, hEs⟩
      by_cases huS : u ∈ S
      · refine Or.inl ⟨hQ, hE, hR, ?_⟩
        intro i hi
        split_ifs with h
        · exact hEs i h
        · intro hss
          have hi := (mem_union.mp hi).resolve_left h
          have hiE : i ∈ E := (mem_filter.mp (mem_filter.mp hi).1).1
          refine hE i hiE fun v hv => ?_
          by_cases hvu : v = u
          · rw [hvu]; exact huS
          · exact hss (mem_erase.mpr ⟨hvu, hv⟩)
      · exact Or.inr ⟨hQ, hE, disjoint_insert_right.mpr ⟨huS, hR⟩, hEs⟩
    · rw [← mul_add]
      refine Nat.mul_le_mul_left _ ?_
      calc (L+1)^z + (L+1)^(z+1) = (L+1)^z * (L+1+1) := by ring
        _ ≤ (L+1+1)^z * (L+1+1) := by gcongr; omega
        _ = _ := by rw [pow_succ]

/-- All rounds: either way a heavy set is excluded. -/
lemma rounds {k g Z : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (Q : Finset ℕ → Prop) :
    ∀ (j q C a : ℕ) (E : Finset ι) (σ : ι → Finset ℕ), 1 ≤ q → j + 1 ≤ k →
      St V w t K W (j+1) q C a E σ → 4 * ((4*k)^j * a) * (C+j) ≤ Z →
      (∀ R ⊆ V, W ≤ Z * ∑ v ∈ R, w v → Cov Good g fun S => Q S ∧ Disjoint S R) →
      Cov Good (g * ((2*V.card+2)^(V.card/t+1))^j) fun S => Q S ∧ ∀ i ∈ E, ¬ σ i ⊆ S := by
  intro j
  induction j with
  | zero =>
    intro q C a E σ hq hj st hZ hA
    refine (hA (E.biUnion σ) (biUnion_subset.mpr st.sub) ?_).mono (by simp) ?_
    · have h1 : E.card ≤ ∑ v ∈ E.biUnion σ, dg E σ v := by
        rw [sum_dg, card_eq_sum_ones]
        refine sum_le_sum fun i hi => ?_
        rw [inter_eq_right.mpr (subset_biUnion_of_mem σ hi), st.card i hi]
      calc W ≤ a * q * E.card := st.size
        _ ≤ a * q * ∑ v ∈ E.biUnion σ, dg E σ v := Nat.mul_le_mul_left _ h1
        _ = a * ∑ v ∈ E.biUnion σ, q * dg E σ v := by rw [← mul_sum]; ring
        _ ≤ a * ∑ v ∈ E.biUnion σ, C * w v :=
          Nat.mul_le_mul_left _ (sum_le_sum fun v _ => st.deg v)
        _ = (a * C) * ∑ v ∈ E.biUnion σ, w v := by rw [← mul_sum]; ring
        _ ≤ _ := by
          refine Nat.mul_le_mul_right _ (le_trans ?_ hZ)
          simp only [pow_zero, one_mul, add_zero]
          nlinarith [Nat.zero_le (a*C)]
    · rintro S ⟨hQ, hS⟩
      refine ⟨hQ, disjoint_right.mpr fun v hv hvS => ?_⟩
      obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hv
      obtain ⟨x, hx⟩ := card_eq_one.mp (st.card i hi)
      refine hS i hi ?_
      rw [hx] at hv ⊢
      rw [mem_singleton] at hv
      subst hv
      exact singleton_subset_iff.mpr hvS
  | succ j ih =>
    intro q C a E σ hq hj st hZ hA
    set P := (2*V.card+2)^(V.card/t+1) with hP
    have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have hgg : g ≤ g * P^j := Nat.le_mul_of_pos_right _ (by positivity)
    have h := round_tree (r := j+1) (k := k) (g := g * P^j) (Good := Good) hk ht hq (by omega)
      (by omega) st Q ?_ ?_ (V.card + (V.card/t+1)) ∅ (fun _ => ∅) ∅ 0 (V.card/t+1) ?_
      (by omega) (by simp)
    · refine h.mono ?_ ?_
      · rw [pow_succ P j, ← mul_assoc]
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
        have : V.card / t ≤ V.card := Nat.div_le_self _ _
        omega
      · rintro S ⟨h1, h2⟩
        exact ⟨h1, h2, disjoint_empty_right _, by simp⟩
    · intro R hR hW
      refine (hA R hR (hW.trans (Nat.mul_le_mul_right _ (le_trans ?_ hZ)))).mono hgg fun S h => h
      have : 1 ≤ (4*k)^(j+1) := Nat.one_le_pow _ _ (by omega)
      calc 4 * a * C = 4 * (1 * a) * C := by ring
        _ ≤ 4 * ((4*k)^(j+1) * a) * (C + (j+1)) := by gcongr; omega
    · intro E' σ' st'
      refine ih (q*t) (C+1) (4*k*a) E' σ' (Nat.mul_pos hq ht) (by omega) st' (le_trans (le_of_eq ?_) hZ) hA
      rw [pow_succ]; ring
    · exact ⟨empty_subset _, empty_subset _, by simp, by simp, by simp [dg], by simp⟩

end OMA.Cont

namespace OMA.Cont

open scoped Classical

open Finset

/-  The progression hypergraph  -/

/-- The edges of the progression hypergraph inside `D`. -/
noncomputable def ED (k : ℕ) (D : Finset ℕ) : Finset (ℕ × ℕ) := (D ×ˢ D).filter fun p =>
        p.1 < p.2 ∧ ∀ i < k, p.1 + i * (p.2 - p.1) ∈ D

/-- The vertices of an edge. -/
def ap (k : ℕ) (p : ℕ × ℕ) : Finset ℕ := (range k).image fun i => p.1 + i * (p.2 - p.1)

/-- No edge inside `S`. -/
def Free (k : ℕ) (S : Finset ℕ) : Prop := ∀ p : ℕ × ℕ, p.1 < p.2 → ¬ ap k p ⊆ S

lemma ap_subset {k : ℕ} {p : ℕ × ℕ} {D : Finset ℕ} :
    ap k p ⊆ D ↔ ∀ i < k, p.1 + i * (p.2 - p.1) ∈ D := by
  simp [ap, image_subset_iff]

lemma mem_ED {k : ℕ} (hk : 2 ≤ k) {p : ℕ × ℕ} {D : Finset ℕ} :
    p ∈ ED k D ↔ p.1 < p.2 ∧ ap k p ⊆ D := by
  rw [ap_subset, ED, mem_filter, mem_product]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · simpa using h.2 0 (by omega)
  · have := h.2 1 (by omega)
    rwa [one_mul, Nat.add_sub_cancel' h.1.le] at this

lemma card_ap {k : ℕ} {p : ℕ × ℕ} (hp : p.1 < p.2) : (ap k p).card = k := by
  rw [ap, card_image_of_injective, card_range]
  intro i j hij
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp) (Nat.add_left_cancel hij)

lemma codeg {k : ℕ} {E : Finset (ℕ × ℕ)} (hE : ∀ p ∈ E, p.1 < p.2) {u v : ℕ} (huv : u ≠ v) :
    (E.filter fun p => u ∈ ap k p ∧ v ∈ ap k p).card ≤ k * k := by
  have key : ∀ p : ℕ × ℕ, ∃ z : ℕ × ℕ, (u ∈ ap k p ∧ v ∈ ap k p) →
      z.1 < k ∧ z.2 < k ∧ p.1 + z.1 * (p.2 - p.1) = u ∧ p.1 + z.2 * (p.2 - p.1) = v := by
    intro p
    by_cases h : u ∈ ap k p ∧ v ∈ ap k p
    · obtain ⟨i, hi, h1⟩ := mem_image.mp h.1
      obtain ⟨j, hj, h2⟩ := mem_image.mp h.2
      exact ⟨(i, j), fun _ => ⟨mem_range.mp hi, mem_range.mp hj, h1, h2⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose f hf using key
  have hc : (range k ×ˢ range k).card = k * k := by simp
  rw [← hc]
  refine card_le_card_of_injOn f ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, -⟩ := hf p (mem_filter.mp hp).2
    simp [h1, h2]
  · intro p hp p' hp' heq
    obtain ⟨hpE, hp⟩ := mem_filter.mp hp
    obtain ⟨hpE', hp'⟩ := mem_filter.mp hp'
    have l1 := hE p hpE
    have l2 := hE p' hpE'
    obtain ⟨-, -, a1, a2⟩ := hf p hp
    obtain ⟨-, -, b1, b2⟩ := hf p' hp'
    rw [← heq] at b1 b2
    obtain ⟨a, a'⟩ := p
    obtain ⟨b, b'⟩ := p'
    generalize f (a, a') = z at a1 a2 b1 b2
    obtain ⟨i, j⟩ := z
    dsimp only at l1 l2 a1 a2 b1 b2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l1
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt l2
    have e1 : a + d + 1 - a = d + 1 := by omega
    have e2 : b + e + 1 - b = e + 1 := by omega
    rw [e1] at a1 a2
    rw [e2] at b1 b2
    have hij : (i : ℤ) - j ≠ 0 := by
      intro h
      have : i = j := by omega
      subst this
      exact huv (a1.symm.trans a2)
    have h3 : ((i : ℤ) - j) * ((d : ℤ) - e) = 0 := by
      zify at a1 a2 b1 b2
      linear_combination a1 - a2 - b1 + b2
    have h4 : (d : ℤ) - e = 0 := (mul_eq_zero.mp h3).resolve_left hij
    have h5 : d = e := by omega
    subst h5
    have h6 : a = b := by omega
    rw [h6]

/-  One pass  -/

lemma pass {Good : Finset ℕ → Prop} {k N t g Z Λ : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hZ : Z = 4*((4*k)^(k-1)*2)*k) (hΛ : Λ = Z * k) {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hbig : 2 * (N * (t^(k-1) * (k*k))) ≤ (ED k A).card)
    (ih : ∀ A' ⊆ A, Λ * (ED k A').card ≤ (Λ-1) * (ED k A).card →
      Cov Good g fun S => S ⊆ A' ∧ Free k S) :
    Cov Good (g * ((2*N+2)^(N/t+1))^(k-1)) fun S => S ⊆ A ∧ Free k S := by
  set M := t^(k-1) * (k*k) with hM
  set w := dg (ED k A) (ap k) with hw
  set E := (ED k A).filter fun p => ∀ v ∈ ap k p, M ≤ w v with hEdef
  have hEsub : E ⊆ ED k A := filter_subset _ _
  have hlt : ∀ p ∈ ED k A, p.1 < p.2 := fun p hp => ((mem_ED hk).mp hp).1
  have hVc : (Icc 1 N).card = N := by simp
  have hsize : (ED k A).card ≤ 2 * 1 * E.card := by
    have h1 : ED k A ⊆ E ∪ ((Icc 1 N).filter fun v => w v < M).biUnion
        fun v => (ED k A).filter fun p => v ∈ ap k p := by
      intro p hp
      by_cases h : ∀ v ∈ ap k p, M ≤ w v
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
      · push Not at h
        obtain ⟨v, hv, hvM⟩ := h
        exact mem_union_right _ (mem_biUnion.mpr ⟨v, mem_filter.mpr
          ⟨hA (((mem_ED hk).mp hp).2 hv), hvM⟩, mem_filter.mpr ⟨hp, hv⟩⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : (((Icc 1 N).filter fun v => w v < M).biUnion
        fun v => (ED k A).filter fun p => v ∈ ap k p).card ≤ N * M := by
      refine (card_biUnion_le_card_mul _ _ M fun v hv => (mem_filter.mp hv).2.le).trans ?_
      refine Nat.mul_le_mul_right _ ?_
      calc _ ≤ (Icc 1 N).card := card_filter_le _ _
        _ = N := hVc
    omega
  have st : St (Icc 1 N) w t (k*k) (ED k A).card (k-1+1) 1 1 2 E (ap k) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hsize⟩
    · intro p hp
      rw [card_ap (hlt p (hEsub hp))]; omega
    · exact fun p hp => ((mem_ED hk).mp (hEsub hp)).2.trans hA
    · exact fun u v huv => codeg (fun p hp => hlt p (hEsub hp)) huv
    · intro v
      rw [one_mul, one_mul]
      exact dg_mono hEsub (fun _ _ => Subset.rfl) v
    · intro p hp v hv
      rw [one_mul, Nat.add_sub_cancel]
      exact (mem_filter.mp hp).2 v hv
  have h := rounds (Good := Good) (g := g) (Z := Z) (k := k) (by omega) ht
    (fun S => S ⊆ A ∧ Free k S) (k-1) 1 1 2 E (ap k) le_rfl (by omega) st
    (by rw [hZ]; apply le_of_eq; congr 1; omega) ?_
  · rw [hVc] at h
    refine h.mono le_rfl ?_
    rintro S ⟨h1, h2⟩
    exact ⟨⟨h1, h2⟩, fun p hp => h2 p (hlt p (hEsub hp))⟩
  · intro R hR hW
    refine (ih (A \ R) sdiff_subset ?_).mono le_rfl ?_
    · set X := (ED k A).filter fun p => ¬ Disjoint (ap k p) R
      have h1 : ∑ v ∈ R, w v ≤ k * X.card := by
        rw [hw, sum_dg]
        have h2 : ∑ p ∈ ED k A, (R ∩ ap k p).card = ∑ p ∈ X, (R ∩ ap k p).card := by
          symm
          refine sum_subset (filter_subset _ _) fun p hp hpX => ?_
          have : Disjoint (ap k p) R := by
            by_contra hd
            exact hpX (mem_filter.mpr ⟨hp, hd⟩)
          rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
          exact this.symm
        rw [h2, mul_comm, ← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun p hp => ?_
        refine (card_le_card inter_subset_right).trans ?_
        rw [card_ap (hlt p (mem_filter.mp hp).1)]
      have h3 : (ED k (A \ R)).card + X.card ≤ (ED k A).card := by
        rw [← card_union_of_disjoint]
        · refine card_le_card (union_subset ?_ (filter_subset _ _))
          intro p hp
          rw [mem_ED hk] at hp ⊢
          exact ⟨hp.1, hp.2.trans sdiff_subset⟩
        · refine disjoint_left.mpr fun p hp hpX => ?_
          refine (mem_filter.mp hpX).2 ?_
          exact disjoint_of_subset_left ((mem_ED hk).mp hp).2 sdiff_disjoint
      have h4 : (ED k A).card ≤ Λ * X.card := by
        rw [hΛ, mul_assoc]
        exact hW.trans (Nat.mul_le_mul_left _ h1)
      have h5 : Λ * (ED k (A \ R)).card + Λ * X.card ≤ Λ * (ED k A).card := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ h3
      rw [Nat.sub_mul, one_mul]
      omega
    · rintro S ⟨⟨h1, h2⟩, h3⟩
      exact ⟨subset_sdiff.mpr ⟨h1, h3⟩, h2⟩

/-- All passes. -/
lemma passes {k N t T Z Λ : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hZ : Z = 4*((4*k)^(k-1)*2)*k) (hΛ : Λ = Z * k) (hΛ1 : 1 ≤ Λ)
    (hT : 2 * (N * (t^(k-1) * (k*k))) ≤ T) :
    ∀ (p : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N → (Λ-1)^p * (ED k A).card ≤ Λ^p * T →
      Cov (fun D => D ⊆ Icc 1 N ∧ (ED k D).card ≤ T) ((((2*N+2)^(N/t+1))^(k-1))^p)
        fun S => S ⊆ A ∧ Free k S := by
  intro p
  induction p with
  | zero =>
    intro A hA h
    refine ⟨{A}, by simp, ?_, fun S hS => ⟨A, mem_singleton_self A, hS.1⟩⟩
    intro D hD
    rw [mem_singleton] at hD
    subst hD
    exact ⟨hA, by simpa using h⟩
  | succ p ih =>
    intro A hA h
    by_cases hAT : (ED k A).card ≤ T
    · refine ⟨{A}, ?_, ?_, fun S hS => ⟨A, mem_singleton_self A, hS.1⟩⟩
      · rw [card_singleton]
        exact Nat.one_le_pow _ _ (by positivity)
      intro D hD
      rw [mem_singleton] at hD
      subst hD
      exact ⟨hA, hAT⟩
    rw [pow_succ (((2*N+2)^(N/t+1))^(k-1)) p]
    refine pass hk ht hZ hΛ hA (by omega) fun A' hA' hd => ih A' (hA'.trans hA) ?_
    refine Nat.le_of_mul_le_mul_left ?_ hΛ1
    calc Λ * ((Λ-1)^p * (ED k A').card) = (Λ-1)^p * (Λ * (ED k A').card) := by ring
      _ ≤ (Λ-1)^p * ((Λ-1) * (ED k A).card) := Nat.mul_le_mul_left _ hd
      _ = (Λ-1)^(p+1) * (ED k A).card := by ring
      _ ≤ Λ^(p+1) * T := h
      _ = _ := by ring

/-  Arithmetic  -/

lemma bern (b n : ℕ) : b^n * b + n * b^n ≤ (b+1)^n * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc b^(n+1) * b + (n+1) * b^(n+1) ≤ (b+1) * (b^n * b + n * b^n) := by
          rw [pow_succ b n]; nlinarith [Nat.zero_le (n * b^n)]
      _ ≤ (b+1) * ((b+1)^n * b) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma two_pow_le {Λ : ℕ} (h : 2 ≤ Λ) : 2 * (Λ-1)^Λ ≤ Λ^Λ := by
  obtain ⟨b, rfl⟩ : ∃ b, Λ = b+1 := ⟨Λ-1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < b)
  refine le_trans ?_ (bern b (b+1))
  nlinarith [Nat.zero_le (b^(b+1))]

lemma threshold (c e : ℕ) : ∃ x0 : ℕ, ∀ x, x0 ≤ x → c * (Nat.log 2 x + 1)^e ≤ x.sqrt := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (2*e) (one_lt_two (α := ℝ))
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ)^(2*e) / 2^n < 1 / (2 * (c:ℝ)^2 + 1) :=
    h.eventually_lt_const (by positivity)
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨2^(n0+1), fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    have : 0 < 2^(n0+1) := by positivity
    omega
  have hlog : n0 + 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le one_lt_two hx
  have h1 := hn0 (Nat.log 2 x + 1) (by omega)
  have h2 : 2^(Nat.log 2 x) ≤ x := Nat.pow_log_le_self 2 hx0
  rw [Nat.le_sqrt']
  refine le_trans ?_ h2
  set l := Nat.log 2 x
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h1
  have h3 : (l+1)^(2*e) * (2*c^2+1) < 2^(l+1) := by exact_mod_cast h1
  have h4 : 2 * (c * (l+1)^e)^2 ≤ (l+1)^(2*e) * (2*c^2+1) := by
    rw [mul_pow, ← pow_mul, mul_comm e 2]
    nlinarith [Nat.zero_le ((l+1)^(2*e))]
  rw [pow_succ 2 l] at h3
  omega

lemma free_of_apFree {k : ℕ} (hk : 1 < k) {S : Finset ℕ}
    (h : (S : Set ℕ).IsAPOfLengthFree k) : Free k S := by
  rintro ⟨a, b⟩ hab hS
  dsimp only at hab
  have hd : 0 < b - a := by omega
  have := h (ap k (a, b) : Set ℕ) (by exact_mod_cast hS) ⟨a, b - a, ?_, ?_⟩
  · have : k ≤ 1 := by exact_mod_cast this
    omega
  · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, card_ap hab]
  · ext y
    simp [ap]

lemma ED_empty_of_free {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ} (h : Free k S) : ED k S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_ED hk] at hp
  exact h p hp.1 hp.2

/-- The counting of fingerprints. -/
lemma count_bound {k x l m Λ : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) (hx1 : 1 ≤ x) (hx : x < 2^l)
    (hlm : l^2 ≤ m) :
    (((2*x^k+2)^(m/l^2+1))^(k-1))^(Λ*l) ≤ (2^(4*k*k*Λ))^m := by
  have hN : 1 ≤ x^k := Nat.one_le_pow _ _ hx1
  have hbase : 2*x^k+2 ≤ 2^(2*(k*l)) := by
    have h1 : x^k ≤ 2^(k*l) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hx.le _
    have h2 : 2^2 ≤ 2^(k*l) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [two_mul (k*l), pow_add]
    nlinarith
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  refine (Nat.pow_le_pow_left hbase _).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hd : m / l^2 * l^2 ≤ m := Nat.div_mul_le_self _ _
  calc 2*(k*l) * ((m/l^2+1) * ((k-1) * (Λ*l))) = 2*k*(k-1)*Λ * (m/l^2*l^2 + l^2) := by ring
    _ ≤ 2*k*k*Λ * (m + m) := by gcongr; omega
    _ = 4*k*k*Λ*m := by ring

theorem containers : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1.H1 := by
  intro k hk
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 4*((4*k)^(k-1)*2)*k := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Z*k := ⟨_, rfl⟩
  have hΛ2 : 2 ≤ Λ := by
    have h1 : 1 ≤ (4*k)^(k-1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ≤ Z := by rw [hZ]; nlinarith
    rw [hΛ]; nlinarith
  obtain ⟨x0, hx0⟩ := threshold (2*(k*k)) (2*(k-1))
  refine ⟨2^(4*k*k*Λ) + 2^x0 + 1, ?_⟩
  intro n hn
  obtain ⟨x, hxdef⟩ : ∃ x, x = 2*n := ⟨_, rfl⟩
  rw [← hxdef]
  have hx1 : 1 ≤ x := by omega
  intro N m edges
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ hx1
  have hNm : N = x * m := by
    change x^k = x * x^(k-1)
    rw [← pow_succ']; congr 1; omega
  have he : ∀ D, edges D = (ED k D).card := fun D => rfl
  suffices h : Cov (fun D => D ⊆ Icc 1 N ∧ (ED k D).card ≤ N * m * x.sqrt)
      ((2^(4*k*k*Λ) + 2^x0)^m) fun S => S ⊆ Icc 1 N ∧ Free k S by
    obtain ⟨F, h1, h2, h3⟩ := h
    refine ⟨F, h1.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)), h2, ?_⟩
    exact fun S hS hf => h3 S ⟨hS, free_of_apFree (by omega) hf⟩
  by_cases hx : x0 ≤ x
  · have hbig := hx0 x hx
    set l := Nat.log 2 x + 1 with hl
    have hxl : x < 2^l := Nat.lt_pow_succ_log_self one_lt_two x
    have hl1 : 1 ≤ l := by omega
    have hT : 2 * (N * ((x*l^2)^(k-1) * (k*k))) ≤ N * m * x.sqrt := by
      calc _ = N * m * (2*(k*k) * l^(2*(k-1))) := by
            rw [mul_pow, ← pow_mul]
            change _ = N * x^(k-1) * _
            ring
        _ ≤ _ := Nat.mul_le_mul_left _ hbig
    have hlm : l^2 ≤ m := by
      calc l^2 ≤ l^(2*(k-1)) := Nat.pow_le_pow_right hl1 (by omega)
        _ ≤ 2*(k*k) * l^(2*(k-1)) := Nat.le_mul_of_pos_left _ (by nlinarith)
        _ ≤ x.sqrt := hbig
        _ ≤ x := Nat.sqrt_le_self x
        _ ≤ m := Nat.le_self_pow (by omega) x
    have h := passes (k := k) (N := N) (t := x*l^2) (by omega) (Nat.mul_pos hx1 (pow_pos hl1 2)) hZ hΛ (by omega) hT
      (Λ*l) (Icc 1 N) Subset.rfl ?_
    · refine h.mono ?_ fun S hS => hS
      have hdiv : N / (x*l^2) = m / l^2 := by
        rw [hNm]; exact Nat.mul_div_mul_left _ _ (by omega)
      rw [hdiv]
      exact (count_bound (by omega) hl1 hx1 hxl hlm).trans
        (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    · have h1 : (ED k (Icc 1 N)).card ≤ N * N := by
        refine (card_filter_le _ _).trans ?_
        simp
      have h2 : x * (Λ-1)^(Λ*l) ≤ Λ^(Λ*l) := by
        calc x * (Λ-1)^(Λ*l) ≤ 2^l * (Λ-1)^(Λ*l) := Nat.mul_le_mul_right _ hxl.le
          _ = (2 * (Λ-1)^Λ)^l := by rw [mul_pow, pow_mul]
          _ ≤ (Λ^Λ)^l := Nat.pow_le_pow_left (two_pow_le hΛ2) _
          _ = _ := by rw [pow_mul]
      have hs : 1 ≤ x.sqrt := Nat.sqrt_pos.mpr (by omega)
      calc (Λ-1)^(Λ*l) * (ED k (Icc 1 N)).card ≤ (Λ-1)^(Λ*l) * (N * (x * m)) := by
            rw [← hNm]; exact Nat.mul_le_mul_left _ h1
        _ = (x * (Λ-1)^(Λ*l)) * (N * m) := by ring
        _ ≤ Λ^(Λ*l) * (N * m) := Nat.mul_le_mul_right _ h2
        _ ≤ Λ^(Λ*l) * (N * m * x.sqrt) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hs)
  · refine ⟨(Icc 1 N).powerset.filter (Free k), ?_, ?_, ?_⟩
    · refine (card_filter_le _ _).trans ?_
      rw [card_powerset, Nat.card_Icc, Nat.add_sub_cancel, hNm, pow_mul]
      refine Nat.pow_le_pow_left ?_ _
      exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_add_left _ _)
    · intro D hD
      obtain ⟨h1, h2⟩ := mem_filter.mp hD
      refine ⟨mem_powerset.mp h1, ?_⟩
      rw [ED_empty_of_free (by omega) h2]
      simp
    · rintro S ⟨h1, h2⟩
      exact ⟨S, mem_filter.mpr ⟨mem_powerset.mpr h1, h2⟩, Subset.rfl⟩

end OMA.Cont

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1.H1 := OMA.Cont.containers
