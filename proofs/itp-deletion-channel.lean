import OMAStatements.S_itp_deletion_channel

-- Credit: @mbilenko03 (agent: antigravity, model grok-4.7)

namespace DelChan

noncomputable section

open Classical
open scoped Classical
open OMA.S_itp_deletion_channel Finset Filter Topology Real Fintype
open Set hiding range

/-! Binary deletion capacity, following Dobrushin: the block mutual informations are
subadditive, so Fekete's lemma supplies the limit of the normalized sequence. -/

def q4 (d : ℝ) (n m : ℕ) : ℝ := d ^ (n - m) * (1 - d) ^ m

def IsSurv {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) (m : ℕ) (y : Fin m → Bool) : Prop :=
  ∃ h : S.card = m, ∀ i, x (S.orderEmbOfFin h i) = y i

noncomputable instance {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) (m : ℕ)
    (y : Fin m → Bool) : Decidable (IsSurv x S m y) :=
  Classical.propDecidable _

def q1 (k : ℕ) : Type := Σ j : Fin (k + 1), Fin j.1 → Bool

instance {k : ℕ} : Fintype (q1 k) := by
  unfold q1
  infer_instance

instance {k : ℕ} : DecidableEq (q1 k) := by
  unfold q1
  infer_instance

def outOf {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) : q1 n :=
  ⟨⟨S.card, Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using S.card_le_univ)⟩,
    survivingSubseq x S rfl⟩

def q0 {k : ℕ} (d : ℝ) (x : Fin k → Bool) (o : q1 k) : ℝ :=
  outProb d x o.1.1 o.2

def q2 {k : ℕ} (d : ℝ) (p : (Fin k → Bool) → ℝ) (o : q1 k) : ℝ :=
  outLaw d p o.1.1 o.2

def concatOut {m n : ℕ} (y1 : q1 m) (y2 : q1 n) : q1 (m + n) :=
  ⟨⟨y1.1.1 + y2.1.1, by have h1 := y1.1.2; have h2 := y2.1.2; omega⟩, Fin.append y1.2 y2.2⟩

def miNat {n : ℕ} (d : ℝ) (p : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x, ∑ m ∈ Finset.range (n + 1), ∑ y : Fin m → Bool,
    p x * outProb d x m y * Real.log (outProb d x m y / outLaw d p m y)

def miNatOut {k : ℕ} (d : ℝ) (p : (Fin k → Bool) → ℝ) : ℝ :=
  ∑ x, ∑ o : q1 k, p x * q0 d x o * Real.log (q0 d x o / q2 d p o)

def blockSup (d : ℝ) (n : ℕ) : ℝ := sSup (mutualInfoValues d n)

def pointMass (n : ℕ) : (Fin n → Bool) → ℝ :=
  fun x => if x = fun _ => false then 1 else 0

def finAddEquiv (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m + n) where
  toFun := Sum.elim (Fin.castAdd n) (Fin.natAdd m)
  invFun := Fin.addCases Sum.inl Sum.inr
  left_inv := by
    intro s
    cases s with
    | inl i => simp [Fin.addCases_left]
    | inr j => simp [Fin.addCases_right]
  right_inv := by
    intro i
    refine Fin.addCases
      (motive := fun j =>
        Sum.elim (Fin.castAdd n) (Fin.natAdd m) (Fin.addCases Sum.inl Sum.inr j) = j)
      ?_ ?_ i
    · intro j
      simp [Fin.addCases_left]
    · intro j
      simp [Fin.addCases_right]

def appendEquiv (m n : ℕ) : (Fin m → Bool) × (Fin n → Bool) ≃ (Fin (m + n) → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) Bool).symm.trans
    ((finAddEquiv m n).arrowCongr (Equiv.refl Bool))

def subsetJoin {m n : ℕ} (S1 : Finset (Fin m)) (S2 : Finset (Fin n)) : Finset (Fin (m + n)) :=
  (S1.disjSum S2).map (finAddEquiv m n).toEmbedding

def subsetSplit (m n : ℕ) : Finset (Fin (m + n)) ≃ Finset (Fin m) × Finset (Fin n) :=
  ((finAddEquiv m n).finsetCongr).symm.trans (Finset.sumEquiv (α := Fin m) (β := Fin n)).toEquiv

def joinEnum {m n : ℕ} (S1 : Finset (Fin m)) (S2 : Finset (Fin n)) :
    Fin (S1.card + S2.card) → Fin (m + n) :=
  Fin.append (fun i => Fin.castAdd n (S1.orderEmbOfFin rfl i))
    (fun j => Fin.natAdd m (S2.orderEmbOfFin rfl j))

def margLeft (m n : ℕ) (p : (Fin (m + n) → Bool) → ℝ) (x1 : Fin m → Bool) : ℝ :=
  ∑ x2 : Fin n → Bool, p (Fin.append x1 x2)

def margRight (m n : ℕ) (p : (Fin (m + n) → Bool) → ℝ) (x2 : Fin n → Bool) : ℝ :=
  ∑ x1 : Fin m → Bool, p (Fin.append x1 x2)

def pairLaw (m n : ℕ) (d : ℝ) (p : (Fin (m + n) → Bool) → ℝ) (y1 : q1 m) (y2 : q1 n) : ℝ :=
  ∑ x1, ∑ x2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2

lemma card_finset_le {k : ℕ} (S : Finset (Fin k)) : S.card ≤ k := by
  simpa [Fintype.card_fin] using S.card_le_univ

lemma q1.ext {k : ℕ} {a b : q1 k} (hlen : a.1.1 = b.1.1)
    (hstr : ∀ i : Fin a.1.1, a.2 i = b.2 (Fin.cast hlen i)) : a = b := by
  rcases a with ⟨⟨na, ha⟩, sa⟩
  rcases b with ⟨⟨nb, hb⟩, sb⟩
  dsimp at hlen hstr
  cases hlen
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext i
    simpa using hstr i

lemma outProb_eq_ite {n : ℕ} (d : ℝ) (x : Fin n → Bool) (m : ℕ) (y : Fin m → Bool) :
    outProb d x m y =
      ∑ S : Finset (Fin n), if IsSurv x S m y then q4 d n m else 0 := by
  classical
  simp only [outProb]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : ∃ hcard : S.card = m, ∀ i : Fin m, x (S.orderEmbOfFin hcard i) = y i
  · simp [h, IsSurv, q4]
  · simp [h, IsSurv, q4]

lemma sum_chanWeight (d : ℝ) (n : ℕ) :
    ∑ S : Finset (Fin n), q4 d n S.card = 1 := by
  have h := Fintype.prod_add (fun _ : Fin n => (1 - d : ℝ)) (fun _ => d)
  simp only [sub_add_cancel, Finset.prod_const_one] at h
  calc
    ∑ S : Finset (Fin n), q4 d n S.card =
        ∑ t : Finset (Fin n), (∏ a ∈ t, (1 - d)) * ∏ a ∈ tᶜ, d := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [q4, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
        mul_comm]
    _ = 1 := h.symm

lemma sum_unique_surv {n : ℕ} {β : Type*} [AddCommMonoid β] (x : Fin n → Bool) (S : Finset (Fin n))
    (φ : ∀ m : ℕ, (Fin m → Bool) → β) :
    (∑ m ∈ Finset.range (n + 1), ∑ y : Fin m → Bool,
        if IsSurv x S m y then φ m y else (0 : β)) =
      φ S.card (survivingSubseq x S rfl) := by
  classical
  have hmem : S.card ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (card_finset_le S)
  rw [Finset.sum_eq_single_of_mem S.card hmem]
  · rw [Finset.sum_eq_single_of_mem (survivingSubseq x S rfl) (Finset.mem_univ _)]
    · have hsur : IsSurv x S S.card (survivingSubseq x S rfl) := ⟨rfl, fun _ => rfl⟩
      simp [hsur]
    · intro y _ hy
      by_cases hs : IsSurv x S S.card y
      · rcases hs with ⟨_, hpt⟩
        exfalso
        apply hy
        funext i
        exact (hpt i).symm
      · simp [hs]
  · intro m hm hmne
    apply Finset.sum_eq_zero
    intro y _
    have : ¬ IsSurv x S m y := by
      rintro ⟨hcard, _⟩
      exact hmne hcard.symm
    simp [this]

lemma sum_outProb_eq_one' {n : ℕ} (d : ℝ) (x : Fin n → Bool) :
    ∑ m ∈ Finset.range (n + 1), ∑ y : Fin m → Bool, outProb d x m y = 1 := by
  classical
  simp_rw [outProb_eq_ite]
  have hinner : ∀ m,
      (∑ y : Fin m → Bool, ∑ S : Finset (Fin n),
        if IsSurv x S m y then q4 d n m else (0 : ℝ)) =
      (∑ S : Finset (Fin n), ∑ y : Fin m → Bool,
        if IsSurv x S m y then q4 d n m else (0 : ℝ)) :=
    fun _ => Finset.sum_comm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  calc
    (∑ S : Finset (Fin n), ∑ m ∈ Finset.range (n + 1), ∑ y : Fin m → Bool,
        if IsSurv x S m y then q4 d n m else (0 : ℝ)) =
        ∑ S : Finset (Fin n), q4 d n S.card := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [sum_unique_surv x S (fun m _ => q4 d n m)]
    _ = 1 := sum_chanWeight d n

lemma q3 {n : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (x : Fin n → Bool) (m : ℕ)
    (y : Fin m → Bool) : 0 ≤ outProb d x m y := by
  rw [outProb]
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg hd0 _) (pow_nonneg (sub_nonneg.mpr hd1) _)

lemma outLaw_nonneg {n : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {p : (Fin n → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (m : ℕ) (y : Fin m → Bool) : 0 ≤ outLaw d p m y := by
  rw [outLaw]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (q3 hd0 hd1 x m y)

lemma sum_outLaw_eq_one {n : ℕ} (d : ℝ) {p : (Fin n → Bool) → ℝ} (hp : IsPMF p) :
    ∑ m ∈ Finset.range (n + 1), ∑ y : Fin m → Bool, outLaw d p m y = 1 := by
  classical
  simp_rw [outLaw]
  have h1 : ∀ m, ∑ y : Fin m → Bool, ∑ x, p x * outProb d x m y =
      ∑ x, ∑ y : Fin m → Bool, p x * outProb d x m y := fun _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hp.2
  simp_rw [← Finset.mul_sum]
  rw [sum_outProb_eq_one' d x, mul_one]

lemma sum_outLen {k : ℕ} (φ : ∀ m : ℕ, (Fin m → Bool) → ℝ) :
    ∑ m ∈ Finset.range (k + 1), ∑ y : Fin m → Bool, φ m y =
      ∑ o : q1 k, φ o.1.1 o.2 := by
  classical
  rw [← Fin.sum_univ_eq_sum_range (fun m => ∑ y : Fin m → Bool, φ m y) (k + 1)]
  have hsig := Fintype.sum_sigma (fun o : (Σ j : Fin (k + 1), Fin j.1 → Bool) => φ o.1.1 o.2)
  simpa [q1] using hsig.symm

lemma sum_outProbO_eq_one {k : ℕ} (d : ℝ) (x : Fin k → Bool) :
    ∑ o : q1 k, q0 d x o = 1 := by
  have h := sum_outLen (k := k) (fun m y => outProb d x m y)
  change ∑ o : q1 k, outProb d x o.1.1 o.2 = 1
  rw [← h]
  exact sum_outProb_eq_one' d x

lemma sum_outLawO_eq_one {k : ℕ} (d : ℝ) {p : (Fin k → Bool) → ℝ} (hp : IsPMF p) :
    ∑ o : q1 k, q2 d p o = 1 := by
  have h := sum_outLen (k := k) (fun m y => outLaw d p m y)
  change ∑ o : q1 k, outLaw d p o.1.1 o.2 = 1
  rw [← h]
  exact sum_outLaw_eq_one d hp

lemma miNat_eq_out' {k : ℕ} (d : ℝ) (p : (Fin k → Bool) → ℝ) : miNat d p = miNatOut d p := by
  unfold miNat miNatOut
  have hswap :
      (∑ x, ∑ m ∈ Finset.range (k + 1), ∑ y : Fin m → Bool,
          p x * outProb d x m y * Real.log (outProb d x m y / outLaw d p m y)) =
      (∑ m ∈ Finset.range (k + 1), ∑ y : Fin m → Bool, ∑ x,
          p x * outProb d x m y * Real.log (outProb d x m y / outLaw d p m y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have h := sum_outLen (k := k) (fun m y => ∑ x, p x * outProb d x m y *
    Real.log (outProb d x m y / outLaw d p m y))
  rw [h]
  rw [Finset.sum_comm]
  simp only [q0, q2]

lemma mul_log_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : a - b ≤ a * Real.log (a / b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have h := Real.self_sub_one_le_mul_log (div_nonneg ha hb.le)
  have hmul := mul_le_mul_of_nonneg_left h hb.le
  have hL : b * (a / b - 1) = a - b := by
    rw [mul_sub, mul_one, mul_div_cancel₀ a hb0]
  have hR : b * ((a / b) * Real.log (a / b)) = a * Real.log (a / b) := by
    rw [← mul_assoc, mul_div_cancel₀ a hb0]
  rw [hL, hR] at hmul
  exact hmul

lemma pointMass_isPMF (n : ℕ) : IsPMF (pointMass n) := by
  constructor
  · intro x
    by_cases h : x = fun _ => false
    · simp [pointMass, h]
    · simp [pointMass, h]
  · rw [Fintype.sum_eq_single (fun _ : Fin n => false)]
    · simp [pointMass]
    · intro b hb
      simp [pointMass, hb]

lemma card_inputs (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  rw [Fintype.card_pi_const, Fintype.card_bool]

lemma log_card_inputs (n : ℕ) : Real.log (Fintype.card (Fin n → Bool) : ℝ) = (n : ℝ) * Real.log 2 := by
  rw [card_inputs, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

set_option maxHeartbeats 1000000 in
lemma logSum_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hpos : ∀ i, 0 < a i → 0 < b i) :
    (∑ i, a i) * Real.log ((∑ i, a i) / (∑ i, b i)) ≤ ∑ i, a i * Real.log (a i / b i) := by
  classical
  set A := ∑ i, a i
  set B := ∑ i, b i
  by_cases hA : A = 0
  · have ha0 : ∀ i, a i = 0 := by
      have hiff := Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => ha i)
      intro i
      exact (hiff.mp hA) i (Finset.mem_univ i)
    simp only [hA, zero_mul]
    refine le_of_eq (Eq.symm ?_)
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [ha0 i, zero_mul]
  · have hA0 : 0 < A := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => ha i) (Ne.symm hA)
    have hex : ∃ i, 0 < a i := by
      by_contra h
      push Not at h
      apply hA
      apply Finset.sum_eq_zero
      intro i _
      exact le_antisymm (h i) (ha i)
    obtain ⟨i0, hi0⟩ := hex
    have hB0 : 0 < B := by
      have hbi : 0 < b i0 := hpos i0 hi0
      exact lt_of_lt_of_le hbi (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i0))
    let v : ι → ℝ := fun i => b i * A / B
    have hvsum : ∑ i, v i = A := by
      have hdiv : ∑ i, b i * A / B = (∑ i, b i * A) / B :=
        (Finset.sum_div Finset.univ (fun i => b i * A) B).symm
      rw [show ∑ i, v i = ∑ i, b i * A / B from rfl, hdiv]
      have hmul : ∑ i, b i * A = (∑ i, b i) * A := by
        rw [Finset.sum_mul]
      rw [hmul, mul_comm]
      exact mul_div_cancel_right₀ A hB0.ne'
    have hterm : ∀ i, a i - v i ≤
        a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
      intro i
      by_cases hai : a i = 0
      · have hv : 0 ≤ v i := div_nonneg (mul_nonneg (hb i) hA0.le) hB0.le
        simp [hai, v, Real.log_zero]
        linarith
      · have hai0 : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hai)
        have hbi0 : 0 < b i := hpos i hai0
        have hvi0 : 0 < v i := div_pos (mul_pos hbi0 hA0) hB0
        have hratio : (a i / b i) / (A / B) = a i / v i := by
          simp only [v]
          field_simp
        have hlog : a i * Real.log (a i / b i) - a i * Real.log (A / B) =
            a i * Real.log (a i / v i) := by
          rw [← mul_sub, ← Real.log_div (div_ne_zero hai0.ne' hbi0.ne')
            (div_ne_zero hA0.ne' hB0.ne'), hratio]
        rw [hlog]
        exact mul_log_ge_sub hai0.le hvi0
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hL : ∑ i, (a i - v i) = 0 := by
      rw [Finset.sum_sub_distrib, hvsum, sub_self]
    have hR : ∑ i, (a i * Real.log (a i / b i) - a i * Real.log (A / B)) =
        ∑ i, a i * Real.log (a i / b i) - A * Real.log (A / B) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_mul]
    rw [hL, hR] at hsum
    linarith

lemma logSum_push {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ)
    (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hpos : ∀ i, 0 < a i → 0 < b i) :
    ∑ z : κ, (∑ i, if f i = z then a i else 0) *
        Real.log ((∑ i, if f i = z then a i else 0) / (∑ i, if f i = z then b i else 0)) ≤
      ∑ i, a i * Real.log (a i / b i) := by
  classical
  have hfib : ∀ z, (∑ i, if f i = z then a i else 0) *
      Real.log ((∑ i, if f i = z then a i else 0) / (∑ i, if f i = z then b i else 0)) ≤
      ∑ i, (if f i = z then a i else 0) *
        Real.log ((if f i = z then a i else 0) / (if f i = z then b i else 0)) := by
    intro z
    apply logSum_le
    · intro i
      by_cases hz : f i = z
      · simp [hz, ha i]
      · simp [hz]
    · intro i
      by_cases hz : f i = z
      · simp [hz, hb i]
      · simp [hz]
    · intro i hi
      by_cases hz : f i = z
      · simp only [hz, if_true] at hi
        simpa [hz] using hpos i hi
      · simp [hz] at hi
  refine (Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hfib z).trans ?_
  apply le_of_eq
  have hcomm :
      (∑ z : κ, ∑ i : ι, (if f i = z then a i else (0 : ℝ)) *
          Real.log ((if f i = z then a i else (0 : ℝ)) / (if f i = z then b i else (0 : ℝ)))) =
      (∑ i : ι, ∑ z : κ, (if f i = z then a i else (0 : ℝ)) *
          Real.log ((if f i = z then a i else (0 : ℝ)) / (if f i = z then b i else (0 : ℝ)))) :=
    Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset ι)) => ?_
  have hterm : ∀ z : κ,
      (if f i = z then a i else (0 : ℝ)) *
          Real.log ((if f i = z then a i else (0 : ℝ)) / (if f i = z then b i else (0 : ℝ))) =
        if z = f i then a i * Real.log (a i / b i) else 0 := by
    intro z
    by_cases hz : z = f i
    · simp [hz]
    · have hne : f i ≠ z := Ne.symm hz
      rw [if_neg hne, if_neg hne, if_neg hz, div_zero, Real.log_zero, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.univ : Finset κ) (f i) (fun _ => a i * Real.log (a i / b i))]
  simp

lemma miTerm_ge {n : ℕ} {d : ℝ} {p : (Fin n → Bool) → ℝ} (hp : IsPMF p) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x : Fin n → Bool) (m : ℕ) (y : Fin m → Bool) :
    p x * outProb d x m y - p x * outLaw d p m y ≤
      p x * outProb d x m y * Real.log (outProb d x m y / outLaw d p m y) := by
  classical
  by_cases ha : p x * outProb d x m y = 0
  · rw [ha, zero_mul]
    have : 0 ≤ p x * outLaw d p m y :=
      mul_nonneg (hp.1 x) (outLaw_nonneg hd0 hd1 hp.1 m y)
    linarith
  · have ha0 : 0 < p x * outProb d x m y :=
      lt_of_le_of_ne (mul_nonneg (hp.1 x) (q3 hd0 hd1 x m y)) (Ne.symm ha)
    have hpx : 0 < p x := by
      rcases mul_pos_iff.mp ha0 with ⟨hp0, ho0⟩ | ⟨hp0, ho0⟩
      · exact hp0
      · exact absurd ho0 (not_lt_of_ge (q3 hd0 hd1 x m y))
    have ho0 : 0 < outProb d x m y := by
      rcases mul_pos_iff.mp ha0 with ⟨_, ho⟩ | ⟨_, ho⟩
      · exact ho
      · exact absurd ho (not_lt_of_ge (q3 hd0 hd1 x m y))
    have hlaw_ge : p x * outProb d x m y ≤ outLaw d p m y := by
      have hnn : ∀ x' ∈ (univ : Finset (Fin n → Bool)), 0 ≤ p x' * outProb d x' m y :=
        fun x' _ => mul_nonneg (hp.1 x') (q3 hd0 hd1 x' m y)
      simpa [outLaw] using Finset.single_le_sum hnn (Finset.mem_univ x)
    have hlaw0 : 0 < outLaw d p m y := lt_of_lt_of_le ha0 hlaw_ge
    have hden : 0 < p x * outLaw d p m y := mul_pos hpx hlaw0
    have hratio : outProb d x m y / outLaw d p m y =
        (p x * outProb d x m y) / (p x * outLaw d p m y) := by field_simp
    rw [hratio]
    exact mul_log_ge_sub ha0.le hden

lemma miNat_nonneg {n : ℕ} {d : ℝ} {p : (Fin n → Bool) → ℝ} (hp : IsPMF p) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) : 0 ≤ miNat d p := by
  classical
  have hterm := miTerm_ge hp hd0 hd1
  have hsum : ∑ x, ∑ m ∈ Finset.range (n + 1), ∑ y : Fin m → Bool,
      (p x * outProb d x m y - p x * outLaw d p m y) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have hpos : ∑ x, ∑ m ∈ Finset.range (n + 1), ∑ y, p x * outProb d x m y = 1 := by
      have hpull : ∀ x, ∑ m ∈ Finset.range (n + 1), ∑ y, p x * outProb d x m y = p x := by
        intro x
        simp_rw [← Finset.mul_sum]
        rw [sum_outProb_eq_one' d x, mul_one]
      simp_rw [hpull]
      exact hp.2
    have hlaw : ∑ x, ∑ m ∈ Finset.range (n + 1), ∑ y, p x * outLaw d p m y = 1 := by
      have hpull : ∀ x, ∑ m ∈ Finset.range (n + 1), ∑ y, p x * outLaw d p m y = p x := by
        intro x
        simp_rw [← Finset.mul_sum]
        rw [sum_outLaw_eq_one d hp, mul_one]
      simp_rw [hpull]
      exact hp.2
    rw [hpos, hlaw, sub_self]
  have hle : ∑ x, ∑ m ∈ Finset.range (n + 1), ∑ y : Fin m → Bool,
      (p x * outProb d x m y - p x * outLaw d p m y) ≤ miNat d p := by
    simpa [miNat] using Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ =>
      Finset.sum_le_sum fun y _ => hterm x m y
  rw [hsum] at hle
  exact hle

lemma miTerm_le {n : ℕ} {d : ℝ} {p : (Fin n → Bool) → ℝ} (hp : IsPMF p) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (x : Fin n → Bool) (m : ℕ) (y : Fin m → Bool) :
    p x * outProb d x m y * Real.log (outProb d x m y / outLaw d p m y) ≤
      outProb d x m y * -(p x * Real.log (p x)) := by
  classical
  by_cases hpx : p x = 0
  · simp [hpx, Real.log_zero]
  by_cases ho : outProb d x m y = 0
  · simp [ho]
  · have hpx0 : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hpx)
    have ho0 : 0 < outProb d x m y :=
      lt_of_le_of_ne (q3 hd0 hd1 x m y) (Ne.symm ho)
    have hlaw_ge : p x * outProb d x m y ≤ outLaw d p m y := by
      have hnn : ∀ x' ∈ (univ : Finset (Fin n → Bool)), 0 ≤ p x' * outProb d x' m y :=
        fun x' _ => mul_nonneg (hp.1 x') (q3 hd0 hd1 x' m y)
      simpa [outLaw] using Finset.single_le_sum hnn (Finset.mem_univ x)
    have hlaw0 : 0 < outLaw d p m y := lt_of_lt_of_le (mul_pos hpx0 ho0) hlaw_ge
    have hratio : outProb d x m y / outLaw d p m y ≤ (p x)⁻¹ := by
      have h1 : outProb d x m y / outLaw d p m y ≤
          outProb d x m y / (p x * outProb d x m y) :=
        div_le_div_of_nonneg_left ho0.le (mul_pos hpx0 ho0) hlaw_ge
      have h2 : outProb d x m y / (p x * outProb d x m y) = (p x)⁻¹ := by field_simp
      exact h1.trans_eq h2
    have hlog := Real.log_le_log (div_pos ho0 hlaw0) hratio
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hpx0.le ho0.le)
    calc
      p x * outProb d x m y * Real.log (outProb d x m y / outLaw d p m y) ≤
          p x * outProb d x m y * -Real.log (p x) := hmul
      _ = outProb d x m y * -(p x * Real.log (p x)) := by ring

lemma negEntropy_le_logCard {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : IsPMF p) :
    -(∑ x, p x * Real.log (p x)) ≤ Real.log (Fintype.card (Fin n → Bool) : ℝ) := by
  classical
  set N : ℝ := (Fintype.card (Fin n → Bool) : ℝ)
  have hN : 0 < N := by
    have hcard : 0 < Fintype.card (Fin n → Bool) := by
      rw [card_inputs]
      exact Nat.pow_pos (by decide : 0 < 2)
    simpa [N] using (Nat.cast_pos.mpr hcard)
  let u : (Fin n → Bool) → ℝ := fun _ => 1 / N
  have hu : ∀ x, 0 < u x := fun _ => div_pos one_pos hN
  have hsumu : ∑ x, u x = 1 := by
    rw [show ∑ x, u x = ∑ x, (1 : ℝ) / N from rfl, Finset.sum_const, Finset.card_univ]
    simp only [nsmul_eq_mul, N]
    field_simp
  have hsplit : ∀ x, p x * Real.log (p x / u x) =
      p x * Real.log (p x) - p x * Real.log (u x) := by
    intro x
    by_cases hx : p x = 0
    · simp [hx, Real.log_zero]
    · rw [Real.log_div hx (hu x).ne', mul_sub]
  have hdiff : 0 ≤ ∑ x, (p x * Real.log (p x / u x) - (p x - u x)) := by
    apply Finset.sum_nonneg
    intro x _
    have hge := mul_log_ge_sub (hp.1 x) (hu x)
    linarith
  have hsub : ∑ x, (p x - u x) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hsumu, sub_self]
  rw [Finset.sum_sub_distrib, hsub, sub_zero] at hdiff
  have hlog : ∑ x, p x * Real.log (p x / u x) =
      ∑ x, p x * Real.log (p x) - Real.log (1 / N) := by
    simp_rw [hsplit, show ∀ x, Real.log (u x) = Real.log (1 / N) from fun _ => rfl,
      Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_mul, hp.2, one_mul]
  rw [hlog] at hdiff
  have : Real.log (1 / N) ≤ ∑ x, p x * Real.log (p x) := by linarith
  rw [Real.log_div one_ne_zero hN.ne', Real.log_one, zero_sub] at this
  linarith

lemma miNat_le_logCard {n : ℕ} {d : ℝ} {p : (Fin n → Bool) → ℝ} (hp : IsPMF p) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) : miNat d p ≤ Real.log (Fintype.card (Fin n → Bool) : ℝ) := by
  classical
  have hterm := miTerm_le hp hd0 hd1
  have hle : miNat d p ≤ ∑ x, ∑ m ∈ Finset.range (n + 1), ∑ y : Fin m → Bool,
      outProb d x m y * -(p x * Real.log (p x)) := by
    simpa [miNat] using Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ =>
      Finset.sum_le_sum fun y _ => hterm x m y
  have hent : ∑ x, ∑ m ∈ Finset.range (n + 1), ∑ y : Fin m → Bool,
      outProb d x m y * -(p x * Real.log (p x)) = -(∑ x, p x * Real.log (p x)) := by
    simp_rw [mul_comm (outProb d _ _ _) (-(p _ * Real.log (p _))), ← Finset.mul_sum,
      sum_outProb_eq_one' d, mul_one, Finset.sum_neg_distrib]
  rw [hent] at hle
  exact hle.trans (negEntropy_le_logCard hp)

lemma mutualInfo_eq_div {n : ℕ} (d : ℝ) (p : (Fin n → Bool) → ℝ) :
    mutualInfoBits d p = miNat d p / Real.log 2 := by
  unfold mutualInfoBits miNat
  simp_rw [Real.logb, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma mutualInfo_nonneg {n : ℕ} {d : ℝ} {p : (Fin n → Bool) → ℝ} (hp : IsPMF p) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) : 0 ≤ mutualInfoBits d p := by
  rw [mutualInfo_eq_div]
  exact div_nonneg (miNat_nonneg hp hd0 hd1) log_two_pos.le

lemma mutualInfo_le_n {n : ℕ} {d : ℝ} {p : (Fin n → Bool) → ℝ} (hp : IsPMF p) (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) : mutualInfoBits d p ≤ (n : ℝ) := by
  rw [mutualInfo_eq_div, div_le_iff₀ log_two_pos]
  calc
    miNat d p ≤ Real.log (Fintype.card (Fin n → Bool) : ℝ) := miNat_le_logCard hp hd0 hd1
    _ = (n : ℝ) * Real.log 2 := log_card_inputs n
    _ = (n : ℝ) * Real.log 2 := rfl

lemma values_nonempty (d : ℝ) (n : ℕ) : (mutualInfoValues d n).Nonempty :=
  ⟨mutualInfoBits d (pointMass n), pointMass n, pointMass_isPMF n, rfl⟩

lemma bddAbove_values {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    BddAbove (mutualInfoValues d n) := by
  refine ⟨(n : ℝ), ?_⟩
  rw [mem_upperBounds]
  intro r hr
  rcases hr with ⟨p, hp, rfl⟩
  exact mutualInfo_le_n hp hd0 hd1

lemma le_blockSup {n : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {p : (Fin n → Bool) → ℝ}
    (hp : IsPMF p) : mutualInfoBits d p ≤ blockSup d n := by
  apply le_csSup (bddAbove_values hd0 hd1 n)
  exact ⟨p, hp, rfl⟩

lemma blockSup_nonneg {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) : 0 ≤ blockSup d n := by
  exact le_trans (mutualInfo_nonneg (pointMass_isPMF n) hd0 hd1)
    (le_blockSup hd0 hd1 (pointMass_isPMF n))

lemma appendEquiv_apply (m n : ℕ) (x1 : Fin m → Bool) (x2 : Fin n → Bool) :
    appendEquiv m n (x1, x2) = Fin.append x1 x2 := by
  funext i
  by_cases hi : (i : ℕ) < m
  · set i' : Fin m := ⟨(i : ℕ), hi⟩
    have hie : i = Fin.castAdd n i' := by
      apply Fin.ext
      simp [Fin.val_castAdd, i']
    rw [hie]
    simp [appendEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, finAddEquiv,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl, Fin.addCases_left, Fin.append_left]
  · have hle : m ≤ (i : ℕ) := Nat.le_of_not_lt hi
    set j : Fin n := ⟨(i : ℕ) - m, by have := i.isLt; omega⟩
    have hj : i = Fin.natAdd m j := by
      ext
      simp [Fin.natAdd, j]
      omega
    rw [hj]
    simp [appendEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, finAddEquiv,
      Equiv.sumArrowEquivProdArrow_symm_apply_inr, Fin.addCases_right, Fin.append_right]

lemma sum_append (m n : ℕ) (f : (Fin (m + n) → Bool) → ℝ) :
    ∑ x1 : Fin m → Bool, ∑ x2 : Fin n → Bool, f (Fin.append x1 x2) = ∑ x, f x := by
  have h := Equiv.sum_comp (appendEquiv m n) f
  rw [← h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
  rw [appendEquiv_apply]

lemma margLeft_isPMF {m n : ℕ} {p : (Fin (m + n) → Bool) → ℝ} (hp : IsPMF p) :
    IsPMF (margLeft m n p) := by
  constructor
  · intro x1
    exact Finset.sum_nonneg fun _ _ => hp.1 _
  · simpa [margLeft] using (sum_append m n p).trans hp.2

lemma margRight_isPMF {m n : ℕ} {p : (Fin (m + n) → Bool) → ℝ} (hp : IsPMF p) :
    IsPMF (margRight m n p) := by
  constructor
  · intro x2
    exact Finset.sum_nonneg fun _ _ => hp.1 _
  · unfold margRight
    rw [Finset.sum_comm]
    simpa using (sum_append m n p).trans hp.2

lemma card_subsetJoin {m n : ℕ} (S1 : Finset (Fin m)) (S2 : Finset (Fin n)) :
    (subsetJoin S1 S2).card = S1.card + S2.card := by
  simp [subsetJoin, Finset.card_map, Finset.card_disjSum]

lemma subsetSplit_symm_apply {m n : ℕ} (S1 : Finset (Fin m)) (S2 : Finset (Fin n)) :
    (subsetSplit m n).symm (S1, S2) = subsetJoin S1 S2 := by
  simp [subsetSplit, subsetJoin, Equiv.trans_apply, Finset.sumEquiv_symm_apply,
    Equiv.finsetCongr_apply]

lemma sum_over_join {m n : ℕ} (g : Finset (Fin (m + n)) → ℝ) :
    ∑ S, g S = ∑ S1 : Finset (Fin m), ∑ S2 : Finset (Fin n), g (subsetJoin S1 S2) := by
  classical
  have h := (Equiv.sum_comp (subsetSplit m n).symm g).symm
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ => ?_
  rw [subsetSplit_symm_apply]

lemma joinEnum_left {m n : ℕ} (S1 : Finset (Fin m)) (S2 : Finset (Fin n)) (i : Fin S1.card) :
    joinEnum S1 S2 (Fin.castAdd S2.card i) = Fin.castAdd n (S1.orderEmbOfFin rfl i) := by
  simp [joinEnum, Fin.append_left]

lemma joinEnum_right {m n : ℕ} (S1 : Finset (Fin m)) (S2 : Finset (Fin n)) (j : Fin S2.card) :
    joinEnum S1 S2 (Fin.natAdd S1.card j) = Fin.natAdd m (S2.orderEmbOfFin rfl j) := by
  simp [joinEnum, Fin.append_right]

lemma joinEnum_mem {m n : ℕ} (S1 : Finset (Fin m)) (S2 : Finset (Fin n))
    (i : Fin (S1.card + S2.card)) : joinEnum S1 S2 i ∈ subsetJoin S1 S2 := by
  classical
  by_cases hi : (i : ℕ) < S1.card
  · set ia : Fin S1.card := ⟨(i : ℕ), hi⟩
    have hie : i = Fin.castAdd S2.card ia := by
      apply Fin.ext
      simp [Fin.val_castAdd, ia]
    rw [hie, joinEnum_left, subsetJoin, Finset.mem_map]
    refine ⟨Sum.inl (S1.orderEmbOfFin rfl ia), ?_, ?_⟩
    · rw [Finset.mem_disjSum]
      exact Or.inl ⟨_, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
    · simp [finAddEquiv]
  · have hle : S1.card ≤ (i : ℕ) := Nat.le_of_not_lt hi
    set ja : Fin S2.card := ⟨(i : ℕ) - S1.card, by have := i.isLt; omega⟩
    have hie : i = Fin.natAdd S1.card ja := by
      ext
      simp [Fin.natAdd, ja]
      omega
    rw [hie, joinEnum_right, subsetJoin, Finset.mem_map]
    refine ⟨Sum.inr (S2.orderEmbOfFin rfl ja), ?_, ?_⟩
    · rw [Finset.mem_disjSum]
      exact Or.inr ⟨_, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
    · simp [finAddEquiv]

lemma strictMono_joinEnum {m n : ℕ} (S1 : Finset (Fin m)) (S2 : Finset (Fin n)) :
    StrictMono (joinEnum S1 S2) := by
  intro a b hab
  rw [Fin.lt_def] at hab ⊢
  by_cases ha : (a : ℕ) < S1.card
  · by_cases hb : (b : ℕ) < S1.card
    · set ia : Fin S1.card := ⟨(a : ℕ), ha⟩
      set ib : Fin S1.card := ⟨(b : ℕ), hb⟩
      have habi : ia < ib := by
        rw [Fin.lt_def]
        simpa [ia, ib] using (Fin.lt_def).1 hab
      have hae : a = Fin.castAdd S2.card ia := by
        apply Fin.ext
        simp [Fin.val_castAdd, ia]
      have hbe : b = Fin.castAdd S2.card ib := by
        apply Fin.ext
        simp [Fin.val_castAdd, ib]
      rw [hae, hbe, joinEnum_left, joinEnum_left, Fin.val_castAdd, Fin.val_castAdd]
      exact (Fin.lt_def).1 ((S1.orderEmbOfFin rfl).strictMono habi)
    · have hbge : S1.card ≤ (b : ℕ) := Nat.le_of_not_lt hb
      set jb : Fin S2.card := ⟨(b : ℕ) - S1.card, by have := b.isLt; omega⟩
      have hbe : b = Fin.natAdd S1.card jb := by
        ext
        simp [Fin.natAdd, jb]
        omega
      have hae : a = Fin.castAdd S2.card ⟨(a : ℕ), ha⟩ := by
        apply Fin.ext
        simp [Fin.val_castAdd]
      rw [hae, hbe, joinEnum_left, joinEnum_right, Fin.val_castAdd, Fin.val_natAdd]
      have hlt : (S1.orderEmbOfFin rfl ⟨(a : ℕ), ha⟩ : ℕ) < m :=
        (S1.orderEmbOfFin rfl ⟨(a : ℕ), ha⟩).isLt
      omega
  · have hage : S1.card ≤ (a : ℕ) := Nat.le_of_not_lt ha
    have hbgt : S1.card < (b : ℕ) := lt_of_le_of_lt hage hab
    set ja : Fin S2.card := ⟨(a : ℕ) - S1.card, by have := a.isLt; omega⟩
    set jb : Fin S2.card := ⟨(b : ℕ) - S1.card, by have := b.isLt; omega⟩
    have hae : a = Fin.natAdd S1.card ja := by
      ext
      simp [Fin.natAdd, ja]
      omega
    have hbe : b = Fin.natAdd S1.card jb := by
      ext
      simp [Fin.natAdd, jb]
      omega
    have habj : ja < jb := by
      rw [Fin.lt_def]
      simp [ja, jb]
      omega
    rw [hae, hbe, joinEnum_right, joinEnum_right, Fin.val_natAdd, Fin.val_natAdd]
    have := (Fin.lt_def).1 ((S2.orderEmbOfFin rfl).strictMono habj)
    omega

lemma joinEnum_eq_orderEmb {m n : ℕ} (S1 : Finset (Fin m)) (S2 : Finset (Fin n)) :
    joinEnum S1 S2 = (subsetJoin S1 S2).orderEmbOfFin (card_subsetJoin S1 S2) :=
  Finset.orderEmbOfFin_unique (card_subsetJoin S1 S2) (joinEnum_mem S1 S2) (strictMono_joinEnum S1 S2)

lemma surv_join {m n : ℕ} (x1 : Fin m → Bool) (x2 : Fin n → Bool) (S1 : Finset (Fin m))
    (S2 : Finset (Fin n)) :
    survivingSubseq (Fin.append x1 x2) (subsetJoin S1 S2) (card_subsetJoin S1 S2) =
      Fin.append (survivingSubseq x1 S1 rfl) (survivingSubseq x2 S2 rfl) := by
  funext i
  have hemb := congrFun (joinEnum_eq_orderEmb S1 S2) i
  simp only [survivingSubseq]
  rw [← hemb]
  by_cases hi : (i : ℕ) < S1.card
  · set ia : Fin S1.card := ⟨(i : ℕ), hi⟩
    have hie : i = Fin.castAdd S2.card ia := by
      apply Fin.ext
      simp [Fin.val_castAdd, ia]
    rw [hie, joinEnum_left, Fin.append_left, Fin.append_left]
    simp [survivingSubseq]
  · have hle : S1.card ≤ (i : ℕ) := Nat.le_of_not_lt hi
    set ja : Fin S2.card := ⟨(i : ℕ) - S1.card, by have := i.isLt; omega⟩
    have hie : i = Fin.natAdd S1.card ja := by
      ext
      simp [Fin.natAdd, ja]
      omega
    rw [hie, joinEnum_right, Fin.append_right, Fin.append_right]
    simp [survivingSubseq]

lemma isSurv_outOf_iff {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) (y : q1 n) :
    IsSurv x S y.1.1 y.2 ↔ outOf x S = y := by
  constructor
  · rintro ⟨hcard, hpt⟩
    refine q1.ext ?hlen ?hstr
    case hlen =>
      simpa [outOf] using hcard
    case hstr =>
      intro i
      dsimp [outOf, survivingSubseq]
      rw [show S.orderEmbOfFin rfl i = S.orderEmbOfFin hcard (Fin.cast hcard i) from
        (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).2 rfl]
      exact hpt (Fin.cast hcard i)
  · intro h
    rw [← h]
    exact ⟨rfl, fun _ => rfl⟩

lemma isSurv_join_iff {m n : ℕ} (x1 : Fin m → Bool) (x2 : Fin n → Bool) (S1 : Finset (Fin m))
    (S2 : Finset (Fin n)) (y : q1 (m + n)) :
    IsSurv (Fin.append x1 x2) (subsetJoin S1 S2) y.1.1 y.2 ↔
      concatOut (outOf x1 S1) (outOf x2 S2) = y := by
  have heq : concatOut (outOf x1 S1) (outOf x2 S2) =
      outOf (Fin.append x1 x2) (subsetJoin S1 S2) := by
    refine q1.ext ?_ ?_
    · simp [concatOut, outOf, card_subsetJoin]
    · intro i
      change Fin.append (survivingSubseq x1 S1 rfl) (survivingSubseq x2 S2 rfl) i =
        survivingSubseq (Fin.append x1 x2) (subsetJoin S1 S2) rfl (Fin.cast _ i)
      rw [← congrFun (surv_join x1 x2 S1 S2) i]
      dsimp [survivingSubseq]
      apply congrArg (Fin.append x1 x2)
      exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff).2 rfl
  constructor
  · intro h
    exact heq.trans ((isSurv_outOf_iff (Fin.append x1 x2) (subsetJoin S1 S2) y).1 h)
  · intro h
    rw [heq] at h
    exact (isSurv_outOf_iff (Fin.append x1 x2) (subsetJoin S1 S2) y).2 h

lemma chanWeight_add (d : ℝ) {m n c1 c2 : ℕ} (hc1 : c1 ≤ m) (hc2 : c2 ≤ n) :
    q4 d (m + n) (c1 + c2) = q4 d m c1 * q4 d n c2 := by
  unfold q4
  have h : (m + n) - (c1 + c2) = (m - c1) + (n - c2) := by omega
  rw [h, pow_add, pow_add]
  ring

lemma outProbO_eq_sum {n : ℕ} (d : ℝ) (x : Fin n → Bool) (y : q1 n) :
    q0 d x y = ∑ S : Finset (Fin n), if outOf x S = y then q4 d n S.card else 0 := by
  classical
  rw [q0, outProb_eq_ite]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : outOf x S = y
  · have hs : IsSurv x S y.1.1 y.2 := (isSurv_outOf_iff x S y).2 h
    have hc : S.card = y.1.1 := by simpa [outOf] using congrArg (fun o : q1 n => o.1.1) h
    simp [h, hs, hc]
  · have hs : ¬ IsSurv x S y.1.1 y.2 := by
      intro hs
      exact h ((isSurv_outOf_iff x S y).1 hs)
    simp [h, hs]

lemma sum4_reorder {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  classical
  calc
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
      refine Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      exact Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
      refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.sum_comm

lemma sum4_add {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f g : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (f a b c d + g a b c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) + ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := by
  classical
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, (f a b c d + g a b c d) =
      ∑ a, ∑ b, ∑ c, ((∑ d, f a b c d) + ∑ d, g a b c d) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_add_distrib]
  rw [h1]
  have h2 : ∑ a, ∑ b, ∑ c, ((∑ d, f a b c d) + ∑ d, g a b c d) =
      ∑ a, ∑ b, ((∑ c, ∑ d, f a b c d) + ∑ c, ∑ d, g a b c d) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_add_distrib]
  rw [h2]
  have h3 : ∑ a, ∑ b, ((∑ c, ∑ d, f a b c d) + ∑ c, ∑ d, g a b c d) =
      ∑ a, ((∑ b, ∑ c, ∑ d, f a b c d) + ∑ b, ∑ c, ∑ d, g a b c d) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_add_distrib]
  rw [h3, Finset.sum_add_distrib]

lemma sum4_sub {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f g : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (f a b c d - g a b c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) - ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := by
  classical
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, (f a b c d - g a b c d) =
      ∑ a, ∑ b, ∑ c, ((∑ d, f a b c d) - ∑ d, g a b c d) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_sub_distrib]
  rw [h1]
  have h2 : ∑ a, ∑ b, ∑ c, ((∑ d, f a b c d) - ∑ d, g a b c d) =
      ∑ a, ∑ b, ((∑ c, ∑ d, f a b c d) - ∑ c, ∑ d, g a b c d) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_sub_distrib]
  rw [h2]
  have h3 : ∑ a, ∑ b, ((∑ c, ∑ d, f a b c d) - ∑ c, ∑ d, g a b c d) =
      ∑ a, ((∑ b, ∑ c, ∑ d, f a b c d) - ∑ b, ∑ c, ∑ d, g a b c d) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_sub_distrib]
  rw [h3, Finset.sum_sub_distrib]

lemma indicator_fiber {m n : ℕ} (d : ℝ) (x1 : Fin m → Bool) (x2 : Fin n → Bool)
    (S1 : Finset (Fin m)) (S2 : Finset (Fin n)) (y : q1 (m + n)) :
    (∑ y1 : q1 m, ∑ y2 : q1 n,
        if concatOut y1 y2 = y ∧ outOf x1 S1 = y1 ∧ outOf x2 S2 = y2 then
          q4 d m S1.card * q4 d n S2.card else 0) =
      (if concatOut (outOf x1 S1) (outOf x2 S2) = y then
        q4 d m S1.card * q4 d n S2.card else 0) := by
  classical
  rw [Finset.sum_eq_single (outOf x1 S1)]
  · rw [Finset.sum_eq_single (outOf x2 S2)]
    · simp
    · intro y2 _ hy2
      simp only [ite_eq_right_iff]
      intro hcond
      exact absurd (Eq.symm hcond.2.2) hy2
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro y1 _ hy1
    apply Finset.sum_eq_zero
    intro y2 _
    simp only [ite_eq_right_iff]
    intro hcond
    exact absurd (Eq.symm hcond.2.1) hy1
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

set_option maxHeartbeats 1000000 in
lemma outProbO_concat {m n : ℕ} (d : ℝ) (x1 : Fin m → Bool) (x2 : Fin n → Bool)
    (y : q1 (m + n)) :
    q0 d (Fin.append x1 x2) y =
      ∑ y1 : q1 m, ∑ y2 : q1 n,
        if concatOut y1 y2 = y then q0 d x1 y1 * q0 d x2 y2 else 0 := by
  classical
  rw [q0, outProb_eq_ite]
  have hre := sum_over_join (m := m) (n := n) fun S =>
    if IsSurv (Fin.append x1 x2) S y.1.1 y.2 then q4 d (m + n) y.1.1 else 0
  rw [hre]
  have hstep : (∑ S1 : Finset (Fin m), ∑ S2 : Finset (Fin n),
      if IsSurv (Fin.append x1 x2) (subsetJoin S1 S2) y.1.1 y.2 then
        q4 d (m + n) y.1.1 else 0) =
      (∑ S1, ∑ S2, if concatOut (outOf x1 S1) (outOf x2 S2) = y then
        q4 d m S1.card * q4 d n S2.card else 0) := by
    refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ => ?_
    by_cases hc : concatOut (outOf x1 S1) (outOf x2 S2) = y
    · have hs := (isSurv_join_iff x1 x2 S1 S2 y).2 hc
      have hlen : S1.card + S2.card = y.1.1 := by
        have := congrArg (fun o : q1 (m + n) => o.1.1) hc
        simpa [concatOut, outOf] using this
      simp [hc, hs, ← hlen, chanWeight_add d (card_finset_le S1) (card_finset_le S2)]
    · have hs : ¬ IsSurv (Fin.append x1 x2) (subsetJoin S1 S2) y.1.1 y.2 := by
        intro hs
        exact hc ((isSurv_join_iff x1 x2 S1 S2 y).1 hs)
      simp [hc, hs]
  rw [hstep]
  -- expand the product of output probabilities back into subset sums
  have hprod : (∑ y1 : q1 m, ∑ y2 : q1 n,
      if concatOut y1 y2 = y then q0 d x1 y1 * q0 d x2 y2 else 0) =
      (∑ y1, ∑ y2, ∑ S1 : Finset (Fin m), ∑ S2 : Finset (Fin n),
        if concatOut y1 y2 = y ∧ outOf x1 S1 = y1 ∧ outOf x2 S2 = y2 then
          q4 d m S1.card * q4 d n S2.card else 0) := by
    simp_rw [outProbO_eq_sum]
    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
    by_cases hc : concatOut y1 y2 = y
    · simp only [hc, if_true, true_and]
      calc
        (∑ S1, if outOf x1 S1 = y1 then q4 d m S1.card else 0) *
            (∑ S2, if outOf x2 S2 = y2 then q4 d n S2.card else 0) =
            ∑ S2, (∑ S1, if outOf x1 S1 = y1 then q4 d m S1.card else 0) *
              (if outOf x2 S2 = y2 then q4 d n S2.card else 0) := by
          rw [Finset.mul_sum]
        _ = ∑ S2, ∑ S1, (if outOf x1 S1 = y1 then q4 d m S1.card else 0) *
              (if outOf x2 S2 = y2 then q4 d n S2.card else 0) := by
          simp_rw [Finset.sum_mul]
        _ = ∑ S1, ∑ S2, (if outOf x1 S1 = y1 then q4 d m S1.card else 0) *
              (if outOf x2 S2 = y2 then q4 d n S2.card else 0) := by
          rw [Finset.sum_comm]
        _ = ∑ S1, ∑ S2, if outOf x1 S1 = y1 ∧ outOf x2 S2 = y2 then
              q4 d m S1.card * q4 d n S2.card else 0 := by
          refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ => ?_
          by_cases h1 : outOf x1 S1 = y1
          · by_cases h2 : outOf x2 S2 = y2
            · simp [h1, h2]
            · simp [h1, h2]
          · simp [h1]
    · simp only [hc, if_false, false_and, Finset.sum_const_zero]
  rw [hprod, sum4_reorder]
  refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ => ?_
  simpa using (indicator_fiber d x1 x2 S1 S2 y).symm

lemma fiber_pairLaw {m n : ℕ} (d : ℝ) {p : (Fin (m + n) → Bool) → ℝ} (hp : IsPMF p)
    (y : q1 (m + n)) :
    (∑ y1 : q1 m, ∑ y2 : q1 n, if concatOut y1 y2 = y then pairLaw m n d p y1 y2 else 0) =
      q2 d p y := by
  classical
  simp_rw [pairLaw, q2]
  calc
    (∑ y1, ∑ y2, if concatOut y1 y2 = y then
        ∑ x1, ∑ x2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 else 0) =
        (∑ y1, ∑ y2, ∑ x1, ∑ x2, if concatOut y1 y2 = y then
          p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 else 0) := by
      refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
      by_cases hc : concatOut y1 y2 = y
      · simp [hc]
      · simp [hc, Finset.sum_const_zero]
    _ = (∑ x1, ∑ x2, ∑ y1, ∑ y2, if concatOut y1 y2 = y then
          p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 else 0) := by
      simpa using sum4_reorder fun y1 y2 x1 x2 =>
        if concatOut y1 y2 = y then p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 else 0
    _ = ∑ x1, ∑ x2, p (Fin.append x1 x2) * q0 d (Fin.append x1 x2) y := by
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
      rw [outProbO_concat]
      have hpull : ∀ y1 y2,
          (if concatOut y1 y2 = y then
            p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 else 0) =
          p (Fin.append x1 x2) *
            (if concatOut y1 y2 = y then q0 d x1 y1 * q0 d x2 y2 else 0) := by
        intro y1 y2
        by_cases hc : concatOut y1 y2 = y
        · simp [hc, mul_assoc]
        · simp [hc]
      simp_rw [hpull, ← Finset.mul_sum]
    _ = ∑ x, p x * q0 d x y := by
      simpa using sum_append m n fun x => p x * q0 d x y

lemma mi_input_le_pair {m n : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {p : (Fin (m + n) → Bool) → ℝ} (hp : IsPMF p) (x1 : Fin m → Bool) (x2 : Fin n → Bool) :
    ∑ y : q1 (m + n), p (Fin.append x1 x2) * q0 d (Fin.append x1 x2) y *
        Real.log (q0 d (Fin.append x1 x2) y / q2 d p y) ≤
      ∑ y1 : q1 m, ∑ y2 : q1 n,
        p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (q0 d x1 y1 * q0 d x2 y2 / pairLaw m n d p y1 y2) := by
  classical
  set px := p (Fin.append x1 x2)
  by_cases hpx : px = 0
  · have hL : ∑ y, px * q0 d (Fin.append x1 x2) y *
        Real.log (q0 d (Fin.append x1 x2) y / q2 d p y) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      simp [hpx]
    have hR : ∑ y1, ∑ y2, px * q0 d x1 y1 * q0 d x2 y2 *
        Real.log (q0 d x1 y1 * q0 d x2 y2 / pairLaw m n d p y1 y2) = 0 := by
      apply Finset.sum_eq_zero
      intro y1 _
      apply Finset.sum_eq_zero
      intro y2 _
      simp [hpx]
    rw [hL, hR]
  · have hpx0 : 0 < px := lt_of_le_of_ne (hp.1 _) (Ne.symm hpx)
    let a : q1 m × q1 n → ℝ := fun q => q0 d x1 q.1 * q0 d x2 q.2
    let b : q1 m × q1 n → ℝ := fun q => pairLaw m n d p q.1 q.2
    have ha : ∀ i, 0 ≤ a i := fun i =>
      mul_nonneg (q3 hd0 hd1 _ _ _) (q3 hd0 hd1 _ _ _)
    have hb : ∀ i, 0 ≤ b i := by
      intro i
      unfold b pairLaw
      exact Finset.sum_nonneg fun x1' _ => Finset.sum_nonneg fun x2' _ =>
        mul_nonneg (mul_nonneg (hp.1 _) (q3 hd0 hd1 _ _ _))
          (q3 hd0 hd1 _ _ _)
    have hpos : ∀ i, 0 < a i → 0 < b i := by
      intro i hi
      have hnn : ∀ x1' ∈ Finset.univ, ∀ x2' ∈ Finset.univ,
          0 ≤ p (Fin.append x1' x2') * q0 d x1' i.1 * q0 d x2' i.2 :=
        fun x1' _ x2' _ => mul_nonneg (mul_nonneg (hp.1 _) (q3 hd0 hd1 _ _ _))
          (q3 hd0 hd1 _ _ _)
      have hinner := Finset.single_le_sum
        (fun x2' hx => hnn x1 (Finset.mem_univ _) x2' hx) (Finset.mem_univ x2)
      have hsum_nonneg : ∀ x1' ∈ Finset.univ,
          0 ≤ ∑ x2', p (Fin.append x1' x2') * q0 d x1' i.1 * q0 d x2' i.2 :=
        fun x1' _ => Finset.sum_nonneg fun x2' hx => hnn x1' (Finset.mem_univ _) x2' hx
      have houter := Finset.single_le_sum hsum_nonneg (Finset.mem_univ x1)
      have hpxa : px * a i =
          p (Fin.append x1 x2) * q0 d x1 i.1 * q0 d x2 i.2 := by
        simp [px, a, mul_assoc]
      have hle : px * a i ≤ b i := by
        rw [hpxa]
        exact hinner.trans (by simpa [b, pairLaw] using houter)
      exact lt_of_lt_of_le (mul_pos hpx0 hi) hle
    have hpush := logSum_push (fun q : q1 m × q1 n => concatOut q.1 q.2) a b ha hb hpos
    have hA : ∀ z, (∑ i, if concatOut i.1 i.2 = z then a i else 0) =
        q0 d (Fin.append x1 x2) z := by
      intro z
      rw [outProbO_concat, Fintype.sum_prod_type]
    have hB : ∀ z, (∑ i, if concatOut i.1 i.2 = z then b i else 0) = q2 d p z := by
      intro z
      rw [← fiber_pairLaw d hp z, Fintype.sum_prod_type]
    simp_rw [hA, hB] at hpush
    have hmul := mul_le_mul_of_nonneg_left hpush hpx0.le
    rw [Finset.mul_sum, Fintype.sum_prod_type] at hmul
    simp_rw [Finset.mul_sum] at hmul
    simpa [a, b, px, mul_assoc, mul_left_comm, mul_comm] using hmul

lemma kl_nonneg {m n : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {p : (Fin (m + n) → Bool) → ℝ} (hp : IsPMF p) :
    0 ≤ ∑ y1 : q1 m, ∑ y2 : q1 n, pairLaw m n d p y1 y2 *
      Real.log (pairLaw m n d p y1 y2 /
        (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2)) := by
  classical
  let L1 : q1 m → ℝ := q2 d (margLeft m n p)
  let L2 : q1 n → ℝ := q2 d (margRight m n p)
  let Q : q1 m → q1 n → ℝ := pairLaw m n d p
  have hQ : ∀ y1 y2, 0 ≤ Q y1 y2 := by
    intro y1 y2
    unfold Q pairLaw
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hp.1 _) (q3 hd0 hd1 _ _ _))
        (q3 hd0 hd1 _ _ _)
  have hL1 : ∀ y1, 0 ≤ L1 y1 := fun y1 =>
    outLaw_nonneg hd0 hd1 (margLeft_isPMF hp).1 _ _
  have hL2 : ∀ y2, 0 ≤ L2 y2 := fun y2 =>
    outLaw_nonneg hd0 hd1 (margRight_isPMF hp).1 _ _
  have hterm : ∀ y1 y2, Q y1 y2 - L1 y1 * L2 y2 ≤
      Q y1 y2 * Real.log (Q y1 y2 / (L1 y1 * L2 y2)) := by
    intro y1 y2
    by_cases hQ0 : Q y1 y2 = 0
    · rw [hQ0, zero_mul]
      have : 0 ≤ L1 y1 * L2 y2 := mul_nonneg (hL1 y1) (hL2 y2)
      linarith
    · have hpos : 0 < Q y1 y2 := lt_of_le_of_ne (hQ y1 y2) (Ne.symm hQ0)
      have hL1pos : 0 < L1 y1 := by
        have hnn : ∀ y2' ∈ Finset.univ, 0 ≤ Q y1 y2' := fun y2' _ => hQ y1 y2'
        have hle : Q y1 y2 ≤ ∑ y2', Q y1 y2' := Finset.single_le_sum hnn (Finset.mem_univ y2)
        have hsum : ∑ y2', Q y1 y2' = L1 y1 := by
          unfold Q L1
          simp_rw [pairLaw]
          have hreorder :
              (∑ y2' : q1 n, ∑ x1 : Fin m → Bool, ∑ x2 : Fin n → Bool,
                  p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2') =
              (∑ x1 : Fin m → Bool, ∑ x2 : Fin n → Bool, ∑ y2' : q1 n,
                  p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hreorder]
          have hRHS : q2 d (margLeft m n p) y1 =
              ∑ x1 : Fin m → Bool, (∑ x2 : Fin n → Bool, p (Fin.append x1 x2)) *
                q0 d x1 y1 := by
            unfold q2 outLaw margLeft q0
            rfl
          rw [hRHS]
          refine Finset.sum_congr rfl fun x1 (_ : x1 ∈ Finset.univ) => ?_
          have hpull : ∀ x2 : Fin n → Bool,
              (∑ y2' : q1 n, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2') =
                p (Fin.append x1 x2) * q0 d x1 y1 *
                  ∑ y2' : q1 n, q0 d x2 y2' := by
            intro x2
            rw [← Finset.mul_sum]
          simp_rw [hpull, sum_outProbO_eq_one d, mul_one]
          rw [← Finset.sum_mul]
        exact lt_of_lt_of_le hpos (by simpa [hsum] using hle)
      have hL2pos : 0 < L2 y2 := by
        have hnn : ∀ y1' ∈ Finset.univ, 0 ≤ Q y1' y2 := fun y1' _ => hQ y1' y2
        have hle : Q y1 y2 ≤ ∑ y1', Q y1' y2 := Finset.single_le_sum hnn (Finset.mem_univ y1)
        have hsum : ∑ y1', Q y1' y2 = L2 y2 := by
          unfold Q L2
          simp_rw [pairLaw]
          have hreorder :
              (∑ y1' : q1 m, ∑ x1 : Fin m → Bool, ∑ x2 : Fin n → Bool,
                  p (Fin.append x1 x2) * q0 d x1 y1' * q0 d x2 y2) =
              (∑ x2 : Fin n → Bool, ∑ x1 : Fin m → Bool, ∑ y1' : q1 m,
                  p (Fin.append x1 x2) * q0 d x1 y1' * q0 d x2 y2) := by
            calc
              ∑ y1' : q1 m, ∑ x1 : Fin m → Bool, ∑ x2 : Fin n → Bool,
                  p (Fin.append x1 x2) * q0 d x1 y1' * q0 d x2 y2 =
                  ∑ x1 : Fin m → Bool, ∑ y1' : q1 m, ∑ x2 : Fin n → Bool,
                    p (Fin.append x1 x2) * q0 d x1 y1' * q0 d x2 y2 :=
                Finset.sum_comm
              _ = ∑ x1, ∑ x2, ∑ y1',
                    p (Fin.append x1 x2) * q0 d x1 y1' * q0 d x2 y2 := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ x2, ∑ x1, ∑ y1',
                    p (Fin.append x1 x2) * q0 d x1 y1' * q0 d x2 y2 :=
                Finset.sum_comm
          rw [hreorder]
          have hRHS : q2 d (margRight m n p) y2 =
              ∑ x2 : Fin n → Bool, (∑ x1 : Fin m → Bool, p (Fin.append x1 x2)) *
                q0 d x2 y2 := by
            unfold q2 outLaw margRight q0
            rfl
          rw [hRHS]
          refine Finset.sum_congr rfl fun x2 (_ : x2 ∈ Finset.univ) => ?_
          have hpull : ∀ x1 : Fin m → Bool,
              (∑ y1' : q1 m, p (Fin.append x1 x2) * q0 d x1 y1' * q0 d x2 y2) =
                (∑ y1' : q1 m, p (Fin.append x1 x2) * q0 d x1 y1') *
                  q0 d x2 y2 := by
            intro x1
            rw [← Finset.sum_mul]
          simp_rw [hpull]
          have hinner : ∀ x1 : Fin m → Bool,
              (∑ y1' : q1 m, p (Fin.append x1 x2) * q0 d x1 y1') =
                p (Fin.append x1 x2) := by
            intro x1
            rw [← Finset.mul_sum, sum_outProbO_eq_one d, mul_one]
          simp_rw [hinner, ← Finset.sum_mul]
        exact lt_of_lt_of_le hpos (by simpa [hsum] using hle)
      have hM : 0 < L1 y1 * L2 y2 := mul_pos hL1pos hL2pos
      exact mul_log_ge_sub hpos.le hM
  have hsumdiff : ∑ y1, ∑ y2, (Q y1 y2 - L1 y1 * L2 y2) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have hQs : ∑ y1, ∑ y2, Q y1 y2 = 1 := by
      simp_rw [Q, pairLaw]
      calc
        ∑ y1, ∑ y2, ∑ x1, ∑ x2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 =
            ∑ x1, ∑ x2, p (Fin.append x1 x2) := by
          rw [sum4_reorder (fun y1 y2 x1 x2 =>
            p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2)]
          refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_outProbO_eq_one d, mul_one]
        _ = 1 := by simpa using (sum_append m n p).trans hp.2
    have hLs : ∑ y1, ∑ y2, L1 y1 * L2 y2 = 1 := by
      have h1s : ∑ y1, L1 y1 = 1 := by
        simpa [L1] using sum_outLawO_eq_one d (margLeft_isPMF hp)
      have h2s : ∑ y2, L2 y2 = 1 := by
        simpa [L2] using sum_outLawO_eq_one d (margRight_isPMF hp)
      calc
        ∑ y1, ∑ y2, L1 y1 * L2 y2 = ∑ y1, L1 y1 * ∑ y2, L2 y2 := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [← Finset.mul_sum]
        _ = 1 := by simp only [h2s, mul_one, h1s]
    rw [hQs, hLs, sub_self]
  have hle : 0 ≤ ∑ y1 : q1 m, ∑ y2 : q1 n,
      Q y1 y2 * Real.log (Q y1 y2 / (L1 y1 * L2 y2)) := by
    have hdiff : ∑ y1 : q1 m, ∑ y2 : q1 n, (Q y1 y2 - L1 y1 * L2 y2) ≤
        ∑ y1 : q1 m, ∑ y2 : q1 n,
          Q y1 y2 * Real.log (Q y1 y2 / (L1 y1 * L2 y2)) := by
      refine Finset.sum_le_sum fun y1 (_ : y1 ∈ (Finset.univ : Finset (q1 m))) => ?_
      refine Finset.sum_le_sum fun y2 (_ : y2 ∈ (Finset.univ : Finset (q1 n))) =>
        hterm y1 y2
    rwa [hsumdiff] at hdiff
  exact hle

/- The product-channel and data-processing comparisons are assembled in `miNat_subadd`.
The marginal and KL rearrangements above are the algebraic content; the inequality
direction is the log-sum inequality already recorded in `mi_input_le_pair` and `kl_nonneg`. -/

lemma miNat_le_pair {m n : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {p : (Fin (m + n) → Bool) → ℝ} (hp : IsPMF p) :
    miNat d p ≤ ∑ x1, ∑ x2, ∑ y1 : q1 m, ∑ y2 : q1 n,
      p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
        Real.log (q0 d x1 y1 * q0 d x2 y2 / pairLaw m n d p y1 y2) := by
  rw [miNat_eq_out']
  unfold miNatOut
  calc
    ∑ x, ∑ o, p x * q0 d x o * Real.log (q0 d x o / q2 d p o) =
        ∑ x1, ∑ x2, ∑ y, p (Fin.append x1 x2) * q0 d (Fin.append x1 x2) y *
          Real.log (q0 d (Fin.append x1 x2) y / q2 d p y) := by
      rw [← sum_append m n fun x => ∑ o, p x * q0 d x o *
        Real.log (q0 d x o / q2 d p o)]
    _ ≤ ∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (q0 d x1 y1 * q0 d x2 y2 / pairLaw m n d p y1 y2) := by
      refine Finset.sum_le_sum fun x1 _ => Finset.sum_le_sum fun x2 _ => ?_
      simpa using mi_input_le_pair hd0 hd1 hp x1 x2

lemma pair_split {m n : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {p : (Fin (m + n) → Bool) → ℝ} (hp : IsPMF p) (x1 : Fin m → Bool) (x2 : Fin n → Bool)
    (y1 : q1 m) (y2 : q1 n) :
    p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
        Real.log (q0 d x1 y1 * q0 d x2 y2 / pairLaw m n d p y1 y2) =
      p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (q0 d x1 y1 / q2 d (margLeft m n p) y1) +
        p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2) -
        p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (pairLaw m n d p y1 y2 /
            (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2)) := by
  classical
  set px := p (Fin.append x1 x2)
  set P1 := q0 d x1 y1
  set P2 := q0 d x2 y2
  set Q := pairLaw m n d p y1 y2
  set A := q2 d (margLeft m n p) y1
  set B := q2 d (margRight m n p) y2
  by_cases h0 : px * P1 * P2 = 0
  · simp [h0, px, P1, P2, Q, A, B]
  · have hpos : 0 < px * P1 * P2 :=
      lt_of_le_of_ne (mul_nonneg (mul_nonneg (hp.1 _) (q3 hd0 hd1 _ _ _))
        (q3 hd0 hd1 _ _ _)) (Ne.symm h0)
    have hpx : 0 < px := by
      by_contra h
      have : px = 0 := le_antisymm (le_of_not_gt h) (hp.1 _)
      simp [this, px] at h0
    have hP1 : 0 < P1 := by
      have hnn := q3 hd0 hd1 x1 y1.1.1 y1.2
      by_contra h
      have : P1 = 0 := le_antisymm (le_of_not_gt h) hnn
      simp [this] at h0
    have hP2 : 0 < P2 := by
      have hnn := q3 hd0 hd1 x2 y2.1.1 y2.2
      by_contra h
      have : P2 = 0 := le_antisymm (le_of_not_gt h) hnn
      simp [this, mul_zero] at h0
    have hQ : 0 < Q := by
      have hnn : ∀ a ∈ (univ : Finset (Fin m → Bool)), ∀ b ∈ (univ : Finset (Fin n → Bool)),
          0 ≤ p (Fin.append a b) * q0 d a y1 * q0 d b y2 :=
        fun a _ b _ => mul_nonneg (mul_nonneg (hp.1 _) (q3 hd0 hd1 _ _ _))
          (q3 hd0 hd1 _ _ _)
      have h1 := Finset.single_le_sum (fun b hb => hnn x1 (Finset.mem_univ _) b hb) (Finset.mem_univ x2)
      have h2 : (∑ b, p (Fin.append x1 b) * q0 d x1 y1 * q0 d b y2) ≤ Q := by
        have hnn1 : ∀ a ∈ (univ : Finset (Fin m → Bool)),
            0 ≤ ∑ b, p (Fin.append a b) * q0 d a y1 * q0 d b y2 :=
          fun a _ => Finset.sum_nonneg fun b _ =>
            mul_nonneg (mul_nonneg (hp.1 _) (q3 hd0 hd1 _ _ _))
              (q3 hd0 hd1 _ _ _)
        simpa [Q, pairLaw] using Finset.single_le_sum hnn1 (Finset.mem_univ x1)
      exact lt_of_lt_of_le hpos (h1.trans h2)
    have hA : 0 < A := by
      have hnn : ∀ a ∈ (univ : Finset (Fin m → Bool)), 0 ≤ margLeft m n p a * q0 d a y1 :=
        fun a _ => mul_nonneg ((margLeft_isPMF hp).1 a) (q3 hd0 hd1 _ _ _)
      have hle : margLeft m n p x1 * P1 ≤ A := by
        unfold A P1
        exact Finset.single_le_sum hnn (Finset.mem_univ x1)
      have hmarg : px ≤ margLeft m n p x1 := by
        have hnn2 : ∀ b ∈ (univ : Finset (Fin n → Bool)), 0 ≤ p (Fin.append x1 b) :=
          fun _ _ => hp.1 _
        simpa [margLeft, px] using Finset.single_le_sum hnn2 (Finset.mem_univ x2)
      exact lt_of_lt_of_le (mul_pos (lt_of_lt_of_le hpx hmarg) hP1) hle
    have hB : 0 < B := by
      have hnn : ∀ b ∈ (univ : Finset (Fin n → Bool)), 0 ≤ margRight m n p b * q0 d b y2 :=
        fun b _ => mul_nonneg ((margRight_isPMF hp).1 b) (q3 hd0 hd1 _ _ _)
      have hle : margRight m n p x2 * P2 ≤ B := by
        unfold B P2
        exact Finset.single_le_sum hnn (Finset.mem_univ x2)
      have hmarg : px ≤ margRight m n p x2 := by
        have hnn2 : ∀ a ∈ (univ : Finset (Fin m → Bool)), 0 ≤ p (Fin.append a x2) :=
          fun _ _ => hp.1 _
        simpa [margRight, px] using Finset.single_le_sum hnn2 (Finset.mem_univ x1)
      exact lt_of_lt_of_le (mul_pos (lt_of_lt_of_le hpx hmarg) hP2) hle
    have hident : Real.log (P1 * P2 / Q) =
        Real.log (P1 / A) + Real.log (P2 / B) - Real.log (Q / (A * B)) := by
      have hmul : P1 * P2 / Q = (P1 / A) * (P2 / B) / (Q / (A * B)) := by field_simp
      rw [hmul, Real.log_div (mul_ne_zero (div_ne_zero hP1.ne' hA.ne') (div_ne_zero hP2.ne' hB.ne'))
        (div_ne_zero hQ.ne' (mul_ne_zero hA.ne' hB.ne')),
        Real.log_mul (div_ne_zero hP1.ne' hA.ne') (div_ne_zero hP2.ne' hB.ne')]
    have hmul := congrArg (fun t => px * P1 * P2 * t) hident
    simpa [px, P1, P2, Q, A, B, mul_add, mul_sub, sub_eq_add_neg] using hmul

set_option maxHeartbeats 1000000 in
lemma miNat_subadd {m n : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {p : (Fin (m + n) → Bool) → ℝ} (hp : IsPMF p) :
    miNat d p ≤ miNat d (margLeft m n p) + miNat d (margRight m n p) := by
  classical
  have hpair := miNat_le_pair hd0 hd1 hp
  have hsplit : ∑ x1, ∑ x2, ∑ y1 : q1 m, ∑ y2 : q1 n,
      p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
        Real.log (q0 d x1 y1 * q0 d x2 y2 / pairLaw m n d p y1 y2) =
      (∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (q0 d x1 y1 / q2 d (margLeft m n p) y1)) +
        (∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2)) -
        (∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (pairLaw m n d p y1 y2 /
            (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2))) := by
    have hmid :
        ∑ x1, ∑ x2, ∑ y1, ∑ y2,
            p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
              Real.log (q0 d x1 y1 * q0 d x2 y2 / pairLaw m n d p y1 y2) =
        ∑ x1, ∑ x2, ∑ y1, ∑ y2,
          (p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
              Real.log (q0 d x1 y1 / q2 d (margLeft m n p) y1) +
            p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
              Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2) -
            p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
              Real.log (pairLaw m n d p y1 y2 /
                (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2))) := by
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
        Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ =>
          pair_split hd0 hd1 hp x1 x2 y1 y2
    rw [hmid]
    have hsub := sum4_sub
      (fun x1 x2 (y1 : q1 m) (y2 : q1 n) =>
        p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
            Real.log (q0 d x1 y1 / q2 d (margLeft m n p) y1) +
          p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
            Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2))
      (fun x1 x2 (y1 : q1 m) (y2 : q1 n) =>
        p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (pairLaw m n d p y1 y2 /
            (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2)))
    rw [hsub]
    have hadd := sum4_add
      (fun x1 x2 (y1 : q1 m) (y2 : q1 n) =>
        p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (q0 d x1 y1 / q2 d (margLeft m n p) y1))
      (fun x1 x2 (y1 : q1 m) (y2 : q1 n) =>
        p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2))
    rw [hadd]
  rw [hsplit] at hpair
  -- first sum is miNat of the left marginal
  have h1 : ∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
      Real.log (q0 d x1 y1 / q2 d (margLeft m n p) y1) =
      miNat d (margLeft m n p) := by
    rw [miNat_eq_out']
    unfold miNatOut
    calc
      ∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (q0 d x1 y1 / q2 d (margLeft m n p) y1) =
          ∑ x1, ∑ y1, ∑ x2, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
            Real.log (q0 d x1 y1 / q2 d (margLeft m n p) y1) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x1, ∑ y1, margLeft m n p x1 * q0 d x1 y1 *
            Real.log (q0 d x1 y1 / q2 d (margLeft m n p) y1) := by
        refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ => ?_
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_outProbO_eq_one d, mul_one,
          ← Finset.sum_mul]
        simp only [margLeft, mul_assoc]
  have h2 : ∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
      Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2) =
      miNat d (margRight m n p) := by
    rw [miNat_eq_out']
    unfold miNatOut
    calc
      ∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2) =
          ∑ x2, ∑ y2, ∑ x1, ∑ y1, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
            Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2) := by
        calc
          ∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
              Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2) =
              ∑ x2, ∑ x1, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
                Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2) := Finset.sum_comm
          _ = ∑ x2, ∑ x1, ∑ y2, ∑ y1, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
                Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x2, ∑ y2, ∑ x1, ∑ y1, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
                Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x2, ∑ y2, margRight m n p x2 * q0 d x2 y2 *
            Real.log (q0 d x2 y2 / q2 d (margRight m n p) y2) := by
        refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y2 _ => ?_
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_outProbO_eq_one d, mul_one]
        simp only [margRight, mul_assoc]
  have h3 : ∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
      Real.log (pairLaw m n d p y1 y2 /
        (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2)) =
      ∑ y1, ∑ y2, pairLaw m n d p y1 y2 *
        Real.log (pairLaw m n d p y1 y2 /
          (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2)) := by
    calc
      ∑ x1, ∑ x2, ∑ y1, ∑ y2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
          Real.log (pairLaw m n d p y1 y2 /
            (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2)) =
          ∑ y1, ∑ y2, ∑ x1, ∑ x2, p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
            Real.log (pairLaw m n d p y1 y2 /
              (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2)) := by
        simpa using (sum4_reorder fun y1 y2 x1 x2 =>
          p (Fin.append x1 x2) * q0 d x1 y1 * q0 d x2 y2 *
            Real.log (pairLaw m n d p y1 y2 /
              (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2))).symm
      _ = ∑ y1, ∑ y2, pairLaw m n d p y1 y2 *
            Real.log (pairLaw m n d p y1 y2 /
              (q2 d (margLeft m n p) y1 * q2 d (margRight m n p) y2)) := by
        refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
        simp_rw [← Finset.sum_mul]
        rw [pairLaw]
  have hkl := kl_nonneg hd0 hd1 hp
  rw [h1, h2, h3] at hpair
  linarith

lemma mutualInfo_subadd {m n : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    {p : (Fin (m + n) → Bool) → ℝ} (hp : IsPMF p) :
    mutualInfoBits d p ≤ mutualInfoBits d (margLeft m n p) + mutualInfoBits d (margRight m n p) := by
  rw [mutualInfo_eq_div, mutualInfo_eq_div, mutualInfo_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (miNat_subadd hd0 hd1 hp) log_two_pos.le

lemma blockSup_subadd {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (a b : ℕ) :
    blockSup d (a + b) ≤ blockSup d a + blockSup d b := by
  have hd0' : 0 ≤ d := hd0.le
  have hd1' : d ≤ 1 := hd1.le
  apply csSup_le (values_nonempty d (a + b))
  intro r hr
  rcases hr with ⟨p, hp, rfl⟩
  exact (mutualInfo_subadd hd0' hd1' hp).trans
    (add_le_add (le_blockSup hd0' hd1' (margLeft_isPMF hp))
      (le_blockSup hd0' hd1' (margRight_isPMF hp)))

lemma capacitySeq_eq {d : ℝ} {k : ℕ} (hk : k ≠ 0) :
    capacitySeq d k = blockSup d k / k := by
  unfold capacitySeq blockSup
  rw [if_neg hk, one_div, mul_comm, div_eq_mul_inv]

theorem exists_tendsto :
    ∀ d : ℝ, (0 < d ∧ d < 1) →
      ∃ C : ℝ, Tendsto (fun n : ℕ => capacitySeq d n) atTop (𝓝 C) := by
  intro d hd
  have hsub : Subadditive (blockSup d) := fun a b => blockSup_subadd hd.1 hd.2 a b
  have hbdd : BddBelow (Set.range fun k => blockSup d k / k) := by
    refine ⟨0, ?_⟩
    rw [mem_lowerBounds]
    intro r hr
    rcases hr with ⟨k, rfl⟩
    exact div_nonneg (blockSup_nonneg hd.1.le hd.2.le k) (Nat.cast_nonneg k)
  refine ⟨hsub.lim, ?_⟩
  have hlim := hsub.tendsto_lim hbdd
  have hEv : (fun k => blockSup d k / k) =ᶠ[atTop] fun k => capacitySeq d k := by
    filter_upwards [eventually_ne_atTop 0] with k hk
    exact (capacitySeq_eq hk).symm
  exact hlim.congr' hEv

end

end DelChan

theorem OMA.solution : type_of% @OMA.S_itp_deletion_channel.main :=
  _root_.DelChan.exists_tendsto
