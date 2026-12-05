import OMAStatements.S_oeis_a130145
import Mathlib

namespace OMA.A130145Proof
open OMA.S_oeis_a130145

abbrev V := Fin 4 → Fin 2

def sg (x : Fin 2) : ℤ := if x = 0 then 1 else -1
def chiA (v : V) : ℤ := sg (v 0) * sg (v 1) * sg (v 2) * sg (v 3)
def chi (i : Fin 4) (v : V) : ℤ := chiA v * sg (v i)

@[simp] lemma sg0 : sg 0 = 1 := rfl
@[simp] lemma sg1 : sg 1 = -1 := rfl

def eV : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ V where
  toFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  invFun v := (v 0, v 1, v 2, v 3)
  left_inv p := by rfl
  right_inv v := by funext i; fin_cases i <;> rfl

lemma sumV (f : V → ℤ) : ∑ v, f v = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, f ![a,b,c,d] := by
  rw [← eV.sum_comp]
  simp only [Fintype.sum_prod_type]; rfl

lemma forallV {P : V → Prop} (h : ∀ a b c d : Fin 2, P ![a,b,c,d]) : ∀ v, P v := by
  intro v
  have : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  rw [this]; exact h _ _ _ _

def cnt {N : ℕ} (A : Fin N → V) (v : V) : ℕ := (Finset.univ.filter (fun r => A r = v)).card
def tt {N : ℕ} (A : Fin N → V) (i : Fin 4) : ℤ := ∑ r, chi i (A r)
def uu {N : ℕ} (A : Fin N → V) : ℤ := ∑ r, chiA (A r)

lemma sum_rows {N : ℕ} (A : Fin N → V) (f : V → ℤ) :
    ∑ r, f (A r) = ∑ v, (cnt A v : ℤ) * f v := by
  rw [← Finset.sum_fiberwise Finset.univ A]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f v) (fun r hr => by
    simp only [Finset.mem_filter] at hr; rw [hr.2])]
  simp [cnt]

lemma pair_card {N : ℕ} (A : Fin N → V) (i j : Fin 4) (a b : Fin 2) :
    ((Finset.univ.filter (fun r : Fin N => A r i = a ∧ A r j = b)).card : ℤ) =
      ∑ v, (cnt A v : ℤ) * (if v i = a ∧ v j = b then 1 else 0) := by
  rw [Finset.card_filter]; push_cast
  exact sum_rows A (fun v => if v i = a ∧ v j = b then 1 else 0)

set_option maxHeartbeats 4000000 in
lemma inversion (c : V → ℤ) (N : ℤ)
    (h : ∀ i j : Fin 4, i ≠ j → ∀ a b : Fin 2,
      4 * ∑ v, c v * (if v i = a ∧ v j = b then 1 else 0) = N) :
    ∀ v, 16 * c v = N + ∑ i, chi i v * (∑ w, c w * chi i w) + chiA v * ∑ w, c w * chiA w := by
  have h1 := h 0 1 (by decide); have h2 := h 0 2 (by decide); have h3 := h 0 3 (by decide)
  have h4 := h 1 2 (by decide); have h5 := h 1 3 (by decide); have h6 := h 2 3 (by decide)
  have e1 := h1 0 0; have e2 := h1 0 1; have e3 := h1 1 0; have e4 := h1 1 1
  have e5 := h2 0 0; have e6 := h2 0 1; have e7 := h2 1 0; have e8 := h2 1 1
  have e9 := h3 0 0; have e10 := h3 0 1; have e11 := h3 1 0; have e12 := h3 1 1
  have f1 := h4 0 0; have f2 := h4 0 1; have f3 := h4 1 0; have f4 := h4 1 1
  have f5 := h5 0 0; have f6 := h5 0 1; have f7 := h5 1 0; have f8 := h5 1 1
  have f9 := h6 0 0; have f10 := h6 0 1; have f11 := h6 1 0; have f12 := h6 1 1
  simp only [sumV, Fin.sum_univ_two] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  simp at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  refine forallV ?_
  intro a b c' d
  simp only [sumV, Fin.sum_univ_two, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> fin_cases c' <;> fin_cases d <;> simp [chi, chiA] <;> linarith

lemma iso_refl {N : ℕ} (A : Fin N → V) : OAIso N A A := ⟨1, 1, fun _ => 1, fun r i => rfl⟩

lemma iso_symm {N : ℕ} {A B : Fin N → V} (h : OAIso N A B) : OAIso N B A := by
  obtain ⟨π, σ, τ, h⟩ := h
  refine ⟨π.symm, σ.symm, fun i => (τ (σ.symm i)).symm, fun r i => ?_⟩
  rw [h]; simp

lemma iso_trans {N : ℕ} {A B C : Fin N → V} (h1 : OAIso N A B) (h2 : OAIso N B C) :
    OAIso N A C := by
  obtain ⟨π, σ, τ, h1⟩ := h1
  obtain ⟨π', σ', τ', h2⟩ := h2
  refine ⟨π'.trans π, σ'.trans σ, fun i => (τ (σ' i)).trans (τ' i), fun r i => ?_⟩
  rw [h2, h1]; rfl

lemma orbit_eq {N : ℕ} {A B : Fin N → V} (h : OAIso N A B) :
    {X | OAIso N A X} = {X | OAIso N B X} := by
  ext X; constructor
  · intro hx; exact iso_trans (iso_symm h) hx
  · intro hx; exact iso_trans h hx

lemma card_filter_perm {N : ℕ} (π : Equiv.Perm (Fin N)) (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun r => P (π r))).card = (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp π (fun r => if P r then 1 else 0)

lemma isOA_iso {N : ℕ} {A B : Fin N → V} (hA : IsOA N A) (h : OAIso N A B) : IsOA N B := by
  obtain ⟨π, σ, τ, h⟩ := h
  intro i j hij a b
  have := hA (σ i) (σ j) (σ.injective.ne hij) ((τ i).symm a) ((τ j).symm b)
  refine Eq.trans ?_ this
  rw [← card_filter_perm π (fun r => A r (σ i) = (τ i).symm a ∧ A r (σ j) = (τ j).symm b)]
  congr 2; ext r; simp [h, Equiv.apply_eq_iff_eq_symm_apply]

lemma sg_perm (τ : Equiv.Perm (Fin 2)) (x : Fin 2) : sg (τ x) = sg (τ 0) * sg x := by
  fin_cases x
  · simp
  · have hne : τ 1 ≠ τ 0 := τ.injective.ne (by decide)
    simp only [Fin.mk_one, sg1]
    revert hne; generalize τ 0 = p; generalize τ 1 = q
    fin_cases p <;> fin_cases q <;> simp

lemma sg_pm (x : Fin 2) : sg x = 1 ∨ sg x = -1 := by fin_cases x <;> simp

lemma chiA_prod (v : V) : chiA v = ∏ i, sg (v i) := by simp [chiA, Fin.prod_univ_four]

lemma chiA_g (τ : Fin 4 → Equiv.Perm (Fin 2)) (σ : Equiv.Perm (Fin 4)) (v : V) :
    chiA (fun i => τ i (v (σ i))) = (∏ i, sg (τ i 0)) * chiA v := by
  rw [chiA_prod, chiA_prod, Finset.prod_congr rfl (fun i _ => sg_perm (τ i) (v (σ i)))]
  rw [Finset.prod_mul_distrib]; congr 1; exact Equiv.prod_comp σ (fun i => sg (v i))

lemma chi_g (τ : Fin 4 → Equiv.Perm (Fin 2)) (σ : Equiv.Perm (Fin 4)) (v : V) (i : Fin 4) :
    chi i (fun i => τ i (v (σ i))) = (∏ j, sg (τ j 0)) * sg (τ i 0) * chi (σ i) v := by
  unfold chi; rw [chiA_g, sg_perm]; ring

lemma tt_iso {N : ℕ} {A B : Fin N → V} {π : Equiv.Perm (Fin N)} {σ : Equiv.Perm (Fin 4)}
    {τ : Fin 4 → Equiv.Perm (Fin 2)} (h : ∀ r i, B r i = τ i (A (π r) (σ i))) (i : Fin 4) :
    tt B i = (∏ j, sg (τ j 0)) * sg (τ i 0) * tt A (σ i) := by
  have hB : ∀ r, B r = fun i => τ i (A (π r) (σ i)) := fun r => funext (h r)
  unfold tt; simp_rw [hB, chi_g, ← Finset.mul_sum]; congr 1
  exact Equiv.sum_comp π (fun r => chi (σ i) (A r))

lemma uu_iso {N : ℕ} {A B : Fin N → V} {π : Equiv.Perm (Fin N)} {σ : Equiv.Perm (Fin 4)}
    {τ : Fin 4 → Equiv.Perm (Fin 2)} (h : ∀ r i, B r i = τ i (A (π r) (σ i))) :
    uu B = (∏ j, sg (τ j 0)) * uu A := by
  have hB : ∀ r, B r = fun i => τ i (A (π r) (σ i)) := fun r => funext (h r)
  unfold uu; simp_rw [hB, chiA_g, ← Finset.mul_sum]; congr 1
  exact Equiv.sum_comp π (fun r => chiA (A r))

lemma oa_cond {N : ℕ} {A : Fin N → V} (hA : IsOA N A) :
    ∀ i j : Fin 4, i ≠ j → ∀ a b : Fin 2,
      4 * ∑ v, (cnt A v : ℤ) * (if v i = a ∧ v j = b then 1 else 0) = (N : ℤ) := by
  intro i j hij a b
  rw [← pair_card]; exact_mod_cast hA i j hij a b

lemma inv_arr {N : ℕ} {A : Fin N → V} (hA : IsOA N A) (v : V) :
    16 * (cnt A v : ℤ) = N + ∑ i, chi i v * tt A i + chiA v * uu A := by
  rw [inversion _ _ (oa_cond hA) v]
  simp only [tt, uu, sum_rows]

def Nm {N : ℕ} (A : Fin N → V) : Prop := (∀ i, 0 < tt A i) ∧ Monotone (tt A)

set_option maxHeartbeats 4000000 in
lemma tmod {n : ℕ} {A : Fin (8 * n + 4) → V} (hA : IsOA (8 * n + 4) A) (i : Fin 4) :
    tt A i % 8 = 4 := by
  have H := fun a b c d => inv_arr hA ![a, b, c, d]
  have q1 := H 0 0 0 0
  simp [chi, chiA, Fin.sum_univ_four] at q1
  fin_cases i
  · have q := H 1 0 0 0; simp [chi, chiA, Fin.sum_univ_four] at q; simp; omega
  · have q := H 0 1 0 0; simp [chi, chiA, Fin.sum_univ_four] at q; simp; omega
  · have q := H 0 0 1 0; simp [chi, chiA, Fin.sum_univ_four] at q; simp; omega
  · have q := H 0 0 0 1; simp [chi, chiA, Fin.sum_univ_four] at q; simp; omega

lemma exists_pos {N : ℕ} (A : Fin N → V) (h0 : ∀ i, tt A i ≠ 0) :
    ∃ B, OAIso N A B ∧ (∀ i, 0 < tt B i) := by
  let s : Fin 4 → ℤ := fun i => if 0 < tt A i then 1 else -1
  have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j => by
    by_cases h : 0 < tt A j <;> simp [s, h]
  have hst : ∀ j, 0 < s j * tt A j := fun j => by
    by_cases h : 0 < tt A j
    · simp [s, h]
    · have : tt A j < 0 := lt_of_le_of_ne (not_lt.mp h) (h0 j)
      simp [s, h]; linarith
  let S : ℤ := s 0 * s 1 * s 2 * s 3
  let τ : Fin 4 → Equiv.Perm (Fin 2) := fun i => if s i * S = 1 then 1 else Equiv.swap 0 1
  have hS : S = 1 ∨ S = -1 := by
    rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
      rcases hs 3 with h3 | h3 <;> simp [S, h0, h1, h2, h3]
  have hτ : ∀ i, sg (τ i 0) = s i * S := by
    intro i
    rcases hS with hS | hS <;> rcases hs i with hi | hi <;> simp [τ, hS, hi]
  refine ⟨fun r i => τ i (A r i), ⟨1, 1, τ, fun r i => rfl⟩, fun i => ?_⟩
  have e := tt_iso (B := fun r i => τ i (A r i)) (A := A) (π := 1) (σ := 1) (τ := τ)
    (fun r i => rfl) i
  rw [e]
  simp only [Fin.prod_univ_four, hτ, Equiv.Perm.one_apply]
  have hSS : S * S = 1 := by rcases hS with h | h <;> simp [h]
  have : s 0 * S * (s 1 * S) * (s 2 * S) * (s 3 * S) * (s i * S) * tt A i
      = (S * S) * (S * S) * (S * S) * (s i * tt A i) := by simp only [S]; ring
  rw [this, hSS]; simpa using hst i

lemma exists_sorted {N : ℕ} (A : Fin N → V) :
    ∃ B, OAIso N A B ∧ (∀ i, tt B i = tt A (Tuple.sort (tt A) i)) := by
  refine ⟨fun r i => A r (Tuple.sort (tt A) i),
    ⟨1, Tuple.sort (tt A), fun _ => 1, fun r i => rfl⟩, fun i => ?_⟩
  have e := tt_iso (B := fun r i => A r (Tuple.sort (tt A) i)) (A := A) (π := 1)
    (σ := Tuple.sort (tt A)) (τ := fun _ => 1) (fun r i => rfl) i
  rw [e]
  simp

lemma exists_normal {n : ℕ} {A : Fin (8 * n + 4) → V} (hA : IsOA (8 * n + 4) A) :
    ∃ B, OAIso _ A B ∧ IsOA _ B ∧ Nm B := by
  obtain ⟨B1, h1, hp⟩ := exists_pos A (fun i => by have := tmod hA i; omega)
  obtain ⟨B2, h2, hs⟩ := exists_sorted B1
  refine ⟨B2, iso_trans h1 h2, isOA_iso (isOA_iso hA h1) h2, fun i => by rw [hs]; exact hp _, ?_⟩
  have : tt B2 = tt B1 ∘ Tuple.sort (tt B1) := funext hs
  rw [this]; exact Tuple.monotone_sort _

lemma uniq {N : ℕ} {A B : Fin N → V} (hA : Nm A) (hB : Nm B) (h : OAIso N A B) :
    tt B = tt A ∧ uu B = uu A := by
  obtain ⟨π, σ, τ, h⟩ := h
  have ht := tt_iso h
  have hu := uu_iso h
  have hEpm : (∏ j, sg (τ j 0)) = 1 ∨ (∏ j, sg (τ j 0)) = -1 := by
    simp only [Fin.prod_univ_four]
    rcases sg_pm (τ 0 0) with a | a <;> rcases sg_pm (τ 1 0) with b | b <;>
      rcases sg_pm (τ 2 0) with c | c <;> rcases sg_pm (τ 3 0) with d | d <;> simp [a, b, c, d]
  have he : ∀ i, (∏ j, sg (τ j 0)) * sg (τ i 0) = 1 := by
    intro i
    have h1 := hB.1 i; have h2 := hA.1 (σ i); rw [ht i] at h1
    rcases hEpm with e | e <;> rcases sg_pm (τ i 0) with a | a <;> rw [e, a] at h1 <;>
      rw [e, a] <;> norm_num at h1 ⊢ <;> linarith
  have htB : ∀ i, tt B i = tt A (σ i) := fun i => by rw [ht i, he i, one_mul]
  have hfun : tt B = tt A ∘ σ := funext htB
  have hmono : Monotone (tt A ∘ σ) := hfun ▸ hB.2
  have key := Tuple.unique_monotone (f := tt A) (σ := σ) (τ := 1) hmono (by simpa using hA.2)
  refine ⟨by rw [hfun, key]; rfl, ?_⟩
  rw [hu]
  have hE1 : (∏ j, sg (τ j 0)) = 1 := by
    rcases hEpm with e | e
    · exact e
    · exfalso
      have hall : ∀ i, sg (τ i 0) = -1 := fun i => by
        have := he i; rw [e] at this; linarith
      have : (∏ j, sg (τ j 0)) = 1 := by simp [Fin.prod_univ_four, hall]
      rw [e] at this; norm_num at this
  rw [hE1, one_mul]

lemma iso_of_cnt {N : ℕ} {A B : Fin N → V} (h : ∀ v, cnt A v = cnt B v) : OAIso N A B := by
  have e : ∀ v, {r // B r = v} ≃ {r // A r = v} := fun v => Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact (h v).symm)
  refine ⟨Equiv.ofFiberEquiv e, 1, fun _ => 1, fun r i => ?_⟩
  have hm := Equiv.ofFiberEquiv_map e r
  show B r i = A (Equiv.ofFiberEquiv e r) i
  rw [hm]

def Kset (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).filter
    (fun p => p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2.1 ∧
      p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2 < n)

def Rset (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).filter
    (fun p => p.2.1 ≤ p.1 ∧ p.2.2.1 ≤ p.2.1 ∧ p.2.2.1 + p.2.1 ≤ p.1 ∧
      3 * p.2.2.2.1 + p.2.2.1 ≤ p.2.1 ∧ 3 * p.2.2.2.2 + p.2.1 + p.2.2.1 ≤ p.1)

lemma K_eq_R (n : ℕ) : (Kset n).card = (Rset n).card := by
  refine Finset.card_nbij'
    (fun p => (p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2,
      (p.2.2.1 - p.2.1) + (p.2.2.2.1 - p.2.2.1) + 3 * p.1, p.2.2.1 - p.2.1, p.1, p.2.1 - p.1))
    (fun q => (q.2.2.2.1, q.2.2.2.1 + q.2.2.2.2, q.2.2.2.1 + q.2.2.2.2 + q.2.2.1,
      q.2.2.2.1 + q.2.2.2.2 + q.2.2.1 + (q.2.1 - q.2.2.1 - 3 * q.2.2.2.1),
      q.1 - q.2.1 - q.2.2.1 - 3 * q.2.2.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j, k, l, m⟩ h
    simp only [Kset, Rset, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_setOf_eq, Finset.mem_filter] at h ⊢
    omega
  · rintro ⟨i, j, k, l, m⟩ h
    simp only [Kset, Rset, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_setOf_eq, Finset.mem_filter] at h ⊢
    omega
  · rintro ⟨i, j, k, l, m⟩ h
    simp only [Kset, Rset, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_setOf_eq, Finset.mem_filter] at h ⊢
    simp only [Prod.mk.injEq]
    and_intros <;> first | trivial | omega
  · rintro ⟨i, j, k, l, m⟩ h
    simp only [Kset, Rset, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_setOf_eq, Finset.mem_filter] at h ⊢
    simp only [Prod.mk.injEq]
    and_intros <;> first | trivial | omega

lemma count_b (n p : ℕ) (hp : p < n) :
    (∑ y ∈ Finset.range n, if 3 * y ≤ p then 1 else 0) = b p := by
  rw [← Finset.card_filter]
  have : (Finset.range n).filter (fun y => 3 * y ≤ p) = Finset.range (p / 3 + 1) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]; unfold b; omega

lemma R_sum (n : ℕ) : (Rset n).card = ∑ r ∈ Finset.range n, A115266 r := by
  rw [Rset, Finset.card_filter]
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  unfold A115266
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show r + 1 ≤ n by omega))]
  rotate_left
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y1 _ =>
      Finset.sum_eq_zero fun y2 _ => ?_
    rw [if_neg]; omega
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  unfold T
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (show r + 1 ≤ n by omega))]
  rotate_left
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    refine Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y2 _ => ?_
    rw [if_neg]; omega
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hc : j ≤ k ∧ j ≤ r - k
  · rw [if_pos hc, ← count_b n (k - j) (by omega), ← count_b n (r - k - j) (by omega),
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
    by_cases h1 : 3 * y1 ≤ k - j <;> by_cases h2 : 3 * y2 ≤ r - k - j
    · rw [if_pos (by omega), if_pos h1, if_pos h2]; simp
    · rw [if_neg (by omega), if_pos h1, if_neg h2]; simp
    · rw [if_neg (by omega), if_neg h1, if_pos h2]; simp
    · rw [if_neg (by omega), if_neg h1, if_neg h2]; simp
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y2 _ => ?_
    rw [if_neg]; omega

lemma K_sum (n : ℕ) : (Kset n).card = ∑ r ∈ Finset.range n, A115266 r := by
  rw [K_eq_R, R_sum]


def Tp (i j k l : ℕ) : Fin 4 → ℤ :=
  ![4 * (2 * i + 1), 4 * (2 * j + 1), 4 * (2 * k + 1), 4 * (2 * l + 1)]

def Up (n i j k l m : ℕ) : ℤ :=
  4 * (((2 * i + 1 : ℕ) : ℤ) + (2 * j + 1 : ℕ) + (2 * k + 1 : ℕ) + (2 * l + 1 : ℕ)
    - (2 * n + 1 : ℕ) + 4 * m)

lemma Tp0 (i j k l : ℕ) : Tp i j k l 0 = 4 * (2 * i + 1) := rfl
lemma Tp1 (i j k l : ℕ) : Tp i j k l 1 = 4 * (2 * j + 1) := rfl
lemma Tp2 (i j k l : ℕ) : Tp i j k l 2 = 4 * (2 * k + 1) := rfl
lemma Tp3 (i j k l : ℕ) : Tp i j k l 3 = 4 * (2 * l + 1) := rfl

def num (n : ℕ) (T : Fin 4 → ℤ) (U : ℤ) (v : V) : ℤ :=
  ((8 * n + 4 : ℕ) : ℤ) + ∑ i, chi i v * T i + chiA v * U

def cc (n : ℕ) (T : Fin 4 → ℤ) (U : ℤ) (v : V) : ℕ := (num n T U v / 16).toNat

def Cd (n i j k l m : ℕ) : Prop := i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ j + k + l + m < n

set_option maxHeartbeats 4000000 in
lemma cc_eq {n i j k l m : ℕ} (hc : Cd n i j k l m) :
    ∀ v, 16 * (cc n (Tp i j k l) (Up n i j k l m) v : ℤ) = num n (Tp i j k l) (Up n i j k l m) v := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine forallV ?_
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cc, num, chi, chiA, Tp, Up, Fin.sum_univ_four] <;> omega

lemma card_sigma_fin (c : V → ℕ) : Fintype.card (Σ v, Fin (c v)) = ∑ v, c v := by
  simp [Fintype.card_sigma]

noncomputable def mk (c : V → ℕ) (N : ℕ) (h : ∑ v, c v = N) : Fin N → V :=
  fun r => ((Fintype.equivFinOfCardEq ((card_sigma_fin c).trans h)).symm r).1

lemma cnt_mk (c : V → ℕ) (N : ℕ) (h : ∑ v, c v = N) (v : V) : cnt (mk c N h) v = c v := by
  unfold cnt mk
  set e := Fintype.equivFinOfCardEq ((card_sigma_fin c).trans h)
  rw [Finset.card_filter]
  have h1 : (∑ r, if (e.symm r).1 = v then 1 else 0) =
      ∑ s : (Σ w, Fin (c w)), if s.1 = v then 1 else 0 :=
    Equiv.sum_comp e.symm (fun s : (Σ w, Fin (c w)) => if s.1 = v then 1 else 0)
  rw [h1, Fintype.sum_sigma]
  simp
  rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
  simp

set_option maxHeartbeats 4000000 in
lemma sum_cc {n i j k l m : ℕ} (hc : Cd n i j k l m) :
    ∑ v, cc n (Tp i j k l) (Up n i j k l m) v = 8 * n + 4 := by
  have H := cc_eq hc
  have q1 := H ![0,0,0,0]; have q2 := H ![0,0,0,1]; have q3 := H ![0,0,1,0]; have q4 := H ![0,0,1,1]
  have q5 := H ![0,1,0,0]; have q6 := H ![0,1,0,1]; have q7 := H ![0,1,1,0]; have q8 := H ![0,1,1,1]
  have q9 := H ![1,0,0,0]; have q10 := H ![1,0,0,1]; have q11 := H ![1,0,1,0]; have q12 := H ![1,0,1,1]
  have q13 := H ![1,1,0,0]; have q14 := H ![1,1,0,1]; have q15 := H ![1,1,1,0]; have q16 := H ![1,1,1,1]
  simp [num, chi, chiA, Tp0, Tp1, Tp2, Tp3, Fin.sum_univ_four] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16
  have : (∑ v, (cc n (Tp i j k l) (Up n i j k l m) v : ℤ)) = 8 * n + 4 := by
    rw [sumV]; simp only [Fin.sum_univ_two]; push_cast; linarith
  exact_mod_cast this

noncomputable def Ap (n i j k l m : ℕ) (hc : Cd n i j k l m) : Fin (8 * n + 4) → V :=
  mk (cc n (Tp i j k l) (Up n i j k l m)) (8 * n + 4) (sum_cc hc)

set_option maxHeartbeats 8000000 in
lemma isOA_Ap {n i j k l m : ℕ} (hc : Cd n i j k l m) : IsOA (8 * n + 4) (Ap n i j k l m hc) := by
  have H := cc_eq hc
  have q1 := H ![0,0,0,0]; have q2 := H ![0,0,0,1]; have q3 := H ![0,0,1,0]; have q4 := H ![0,0,1,1]
  have q5 := H ![0,1,0,0]; have q6 := H ![0,1,0,1]; have q7 := H ![0,1,1,0]; have q8 := H ![0,1,1,1]
  have q9 := H ![1,0,0,0]; have q10 := H ![1,0,0,1]; have q11 := H ![1,0,1,0]; have q12 := H ![1,0,1,1]
  have q13 := H ![1,1,0,0]; have q14 := H ![1,1,0,1]; have q15 := H ![1,1,1,0]; have q16 := H ![1,1,1,1]
  simp [num, chi, chiA, Tp0, Tp1, Tp2, Tp3, Fin.sum_univ_four] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16
  intro a b hab x y
  have hp := pair_card (Ap n i j k l m hc) a b x y
  simp only [Ap, cnt_mk] at hp
  suffices h : (4 * ((Finset.univ.filter (fun r => Ap n i j k l m hc r a = x ∧
      Ap n i j k l m hc r b = y)).card : ℤ)) = ((8 * n + 4 : ℕ) : ℤ) by exact_mod_cast h
  simp only [Ap] at hp ⊢
  rw [hp, sumV]
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp at hab ⊢ <;> linarith

set_option maxHeartbeats 4000000 in
lemma tt_Ap {n i j k l m : ℕ} (hc : Cd n i j k l m) : tt (Ap n i j k l m hc) = Tp i j k l := by
  have H := cc_eq hc
  have q1 := H ![0,0,0,0]; have q2 := H ![0,0,0,1]; have q3 := H ![0,0,1,0]; have q4 := H ![0,0,1,1]
  have q5 := H ![0,1,0,0]; have q6 := H ![0,1,0,1]; have q7 := H ![0,1,1,0]; have q8 := H ![0,1,1,1]
  have q9 := H ![1,0,0,0]; have q10 := H ![1,0,0,1]; have q11 := H ![1,0,1,0]; have q12 := H ![1,0,1,1]
  have q13 := H ![1,1,0,0]; have q14 := H ![1,1,0,1]; have q15 := H ![1,1,1,0]; have q16 := H ![1,1,1,1]
  simp [num, chi, chiA, Tp0, Tp1, Tp2, Tp3, Fin.sum_univ_four] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16
  funext t
  unfold tt; rw [sum_rows]; simp only [Ap, cnt_mk]; rw [sumV]
  fin_cases t <;> simp [chi, chiA, Tp0, Tp1, Tp2, Tp3] <;> linarith

set_option maxHeartbeats 4000000 in
lemma uu_Ap {n i j k l m : ℕ} (hc : Cd n i j k l m) : uu (Ap n i j k l m hc) = Up n i j k l m := by
  have H := cc_eq hc
  have q1 := H ![0,0,0,0]; have q2 := H ![0,0,0,1]; have q3 := H ![0,0,1,0]; have q4 := H ![0,0,1,1]
  have q5 := H ![0,1,0,0]; have q6 := H ![0,1,0,1]; have q7 := H ![0,1,1,0]; have q8 := H ![0,1,1,1]
  have q9 := H ![1,0,0,0]; have q10 := H ![1,0,0,1]; have q11 := H ![1,0,1,0]; have q12 := H ![1,0,1,1]
  have q13 := H ![1,1,0,0]; have q14 := H ![1,1,0,1]; have q15 := H ![1,1,1,0]; have q16 := H ![1,1,1,1]
  simp [num, chi, chiA, Tp0, Tp1, Tp2, Tp3, Fin.sum_univ_four] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16
  unfold uu; rw [sum_rows]; simp only [Ap, cnt_mk]; rw [sumV]
  simp [chiA]; linarith

lemma Nm_Ap {n i j k l m : ℕ} (hc : Cd n i j k l m) : Nm (Ap n i j k l m hc) := by
  rw [Nm, tt_Ap]
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨fun t => by fin_cases t <;> simp [Tp] <;> omega, ?_⟩
  rw [Fin.monotone_iff_le_succ]
  intro t; fin_cases t <;> simp [Tp] <;> omega

set_option maxHeartbeats 8000000 in
lemma params {n : ℕ} {A : Fin (8 * n + 4) → V} (hA : IsOA (8 * n + 4) A) (hN : Nm A) :
    ∃ i j k l m, Cd n i j k l m ∧ tt A = Tp i j k l ∧ uu A = Up n i j k l m := by
  have H := fun a b c d => inv_arr hA ![a, b, c, d]
  have q9 := H 1 0 0 0; have q16 := H 1 1 1 1
  simp [chi, chiA, Fin.sum_univ_four] at q9 q16
  have r0 := tmod hA 0; have r1 := tmod hA 1; have r2 := tmod hA 2; have r3 := tmod hA 3
  have p0 := hN.1 0; have p1 := hN.1 1; have p2 := hN.1 2; have p3 := hN.1 3
  have m1 : tt A 0 ≤ tt A 1 := hN.2 (by decide)
  have m2 : tt A 1 ≤ tt A 2 := hN.2 (by decide)
  have m3 : tt A 2 ≤ tt A 3 := hN.2 (by decide)
  refine ⟨((tt A 0 - 4) / 8).toNat, ((tt A 1 - 4) / 8).toNat, ((tt A 2 - 4) / 8).toNat,
    ((tt A 3 - 4) / 8).toNat, cnt A ![1, 1, 1, 1], ?_, ?_, ?_⟩
  · unfold Cd; omega
  · funext t; fin_cases t <;> simp [Tp] <;> omega
  · simp [Up]; omega

lemma cnt_eq_of {n : ℕ} {A B : Fin (8 * n + 4) → V} (hA : IsOA _ A) (hB : IsOA _ B)
    (ht : tt A = tt B) (hu : uu A = uu B) (v : V) : cnt A v = cnt B v := by
  have h1 := inv_arr hA v; have h2 := inv_arr hB v
  rw [ht, hu] at h1
  have : (cnt A v : ℤ) = cnt B v := by linarith
  exact_mod_cast this

theorem card_a (n : ℕ) : a n = (Kset n).card := by
  have memK : ∀ p ∈ Kset n, Cd n p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    intro p hp; simp only [Kset, Finset.mem_filter] at hp; exact hp.2
  let G : Kset n → {S : Set (Fin (8 * n + 4) → Fin 4 → Fin 2) //
      ∃ A, IsOA (8 * n + 4) A ∧ S = {B | OAIso (8 * n + 4) A B}} := fun p =>
    ⟨{B | OAIso _ (Ap n p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 (memK p.1 p.2)) B},
      _, isOA_Ap _, rfl⟩
  have hG : Function.Bijective G := by
    constructor
    · intro p p' hpp
      have hs := congrArg Subtype.val hpp
      simp only [G] at hs
      have hmem : Ap n p'.1.1 p'.1.2.1 p'.1.2.2.1 p'.1.2.2.2.1 p'.1.2.2.2.2 (memK p'.1 p'.2) ∈
          {B | OAIso _ (Ap n p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 (memK p.1 p.2)) B} := by
        rw [hs]; exact iso_refl _
      obtain ⟨ht, hu⟩ := uniq (Nm_Ap _) (Nm_Ap _) hmem
      rw [tt_Ap, tt_Ap] at ht
      rw [uu_Ap, uu_Ap] at hu
      have e0 := congrFun ht 0; have e1 := congrFun ht 1
      have e2 := congrFun ht 2; have e3 := congrFun ht 3
      simp [Tp] at e0 e1 e2 e3
      simp [Up] at hu
      obtain ⟨⟨i, j, k, l, m⟩, hp⟩ := p
      obtain ⟨⟨i', j', k', l', m'⟩, hp'⟩ := p'
      simp only at e0 e1 e2 e3 hu
      have : i' = i ∧ j' = j ∧ k' = k ∧ l' = l ∧ m' = m := by omega
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
      rfl
    · rintro ⟨S, A, hA, rfl⟩
      obtain ⟨B, hAB, hB, hNB⟩ := exists_normal hA
      obtain ⟨i, j, k, l, m, hc, ht, hu⟩ := params hB hNB
      have hmem : (i, j, k, l, m) ∈ Kset n := by
        obtain ⟨h1, h2, h3, h4⟩ := hc
        simp only [Kset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      refine ⟨⟨(i, j, k, l, m), hmem⟩, ?_⟩
      apply Subtype.ext
      simp only [G]
      have hiso : OAIso _ (Ap n i j k l m (memK _ hmem)) A :=
        iso_trans (iso_of_cnt (cnt_eq_of (isOA_Ap _) hB (by rw [tt_Ap, ht]) (by rw [uu_Ap, hu])))
          (iso_symm hAB)
      exact orbit_eq hiso
  rw [a, ← Nat.card_eq_of_bijective G hG, Nat.card_eq_fintype_card, Fintype.card_coe]

end OMA.A130145Proof

open OMA.A130145Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a130145.main := by
  intro n _
  rw [card_a, K_sum]
