import OMAStatements.S_mo_391299

namespace OMA.P_mo_391299

open Finset

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- shift of a sequence -/
def sh (f : ℕ → K) : ℕ → K
  | 0 => 0
  | j + 1 => f j

/-- graded pieces of `(d + g)^n 1` -/
noncomputable def B (d : Derivation k K K) (g : K) : ℕ → ℕ → K
  | 0 => fun j => if j = 0 then 1 else 0
  | n + 1 => fun j => d (B d g n j) + g * sh (B d g n) j

/-- `0, g, d g, d^2 g, ...` -/
noncomputable def Gs (d : Derivation k K K) (g : K) : ℕ → K
  | 0 => 0
  | a + 1 => d^[a] g

theorem dmul (d : Derivation k K K) (a b : K) : d (a * b) = d a * b + a * d b := by
  rw [d.leibniz]; simp only [smul_eq_mul]; ring

theorem dnat (d : Derivation k K K) (n : ℕ) (a : K) : d ((n : K) * a) = (n : K) * d a := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem sh_succ (d : Derivation k K K) (g : K) (b j : ℕ) :
    sh (B d g (b + 1)) j = d (sh (B d g b) j) + g * sh (sh (B d g b)) j := by
  cases j with
  | zero => simp [sh]
  | succ j => rfl

theorem Gs_succ (d : Derivation k K K) (g : K) (a : ℕ) :
    Gs d g (a + 1) = d (Gs d g a) + if a = 0 then g else 0 := by
  cases a with
  | zero => simp [Gs]
  | succ a => simp [Gs, Function.iterate_succ_apply']

theorem star (d : Derivation k K K) (g : K) : ∀ n j : ℕ, (j : K) * B d g n j =
    ∑ x ∈ antidiagonal n, (n.choose x.1 : K) * (Gs d g x.1 * sh (B d g x.2) j) := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j <;> simp [B, Gs]
  | succ n ih =>
    intro j
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun a b => Gs d g a * sh (B d g b) j)]
    have h1 : (j : K) * sh (B d g n) j = sh (B d g n) j +
        ∑ x ∈ antidiagonal n, (n.choose x.1 : K) * (Gs d g x.1 * sh (sh (B d g x.2)) j) := by
      cases j with
      | zero => simp [sh]
      | succ j =>
        have := ih j
        simp only [sh] at this ⊢
        rw [← this]; push_cast; ring
    have h2 : ∑ x ∈ antidiagonal n, (n.choose x.2 : K) * (Gs d g (x.1 + 1) * sh (B d g x.2) j)
        = ∑ x ∈ antidiagonal n, (n.choose x.1 : K) * (d (Gs d g x.1) * sh (B d g x.2) j)
          + g * sh (B d g n) j := by
      have h3 : ∑ x ∈ antidiagonal n, (n.choose x.2 : K) *
          ((if x.1 = 0 then g else 0) * sh (B d g x.2) j) = g * sh (B d g n) j := by
        rw [Finset.sum_eq_single (0, n)]
        · simp
        · rintro ⟨a, b⟩ hab hne
          have : a ≠ 0 := by
            rintro rfl
            simp only [HasAntidiagonal.mem_antidiagonal, zero_add] at hab
            exact hne (by rw [hab])
          simp [this]
        · intro h; exact absurd (by simp) h
      rw [← h3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Gs_succ, Nat.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.mp hx).symm]
      ring
    have h4 : (j : K) * d (B d g n j) = ∑ x ∈ antidiagonal n, (n.choose x.1 : K) *
        (d (Gs d g x.1) * sh (B d g x.2) j + Gs d g x.1 * d (sh (B d g x.2) j)) := by
      rw [← dnat, ih j, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dnat, dmul]
    rw [h2]
    simp only [sh_succ]
    change (j : K) * (d (B d g n j) + g * sh (B d g n) j) = _
    rw [mul_add, h4, mul_left_comm, h1, mul_add, Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib]
    have e : ∀ x : ℕ × ℕ, g * ((n.choose x.1 : K) * (Gs d g x.1 * sh (sh (B d g x.2)) j))
        = (n.choose x.1 : K) * (Gs d g x.1 * (g * sh (sh (B d g x.2)) j)) := fun x => by ring
    simp only [e]
    ring

theorem B_zero (d : Derivation k K K) (g : K) (n : ℕ) : B d g (n + 1) 0 = 0 := by
  induction n with
  | zero => simp [B, sh]
  | succ n ih => rw [B]; simp [ih, sh]

theorem B_hi (d : Derivation k K K) (g : K) : ∀ n j : ℕ, n < j → B d g n j = 0 := by
  intro n
  induction n with
  | zero => intro j hj; simp [B, Nat.pos_iff_ne_zero.mp hj]
  | succ n ih =>
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp [B, sh, ih (j + 1) (by omega), ih j (by omega)]

theorem B_diag (d : Derivation k K K) (g : K) (n : ℕ) : B d g n n = g ^ n := by
  induction n with
  | zero => simp [B]
  | succ n ih => simp [B, sh, ih, B_hi d g n (n + 1) (by omega), pow_succ, mul_comm]

theorem B_sum (d : Derivation k K K) (g : K) (n : ℕ) :
    (fun f => d f + g * f)^[n] 1 = ∑ j ∈ range (n + 1), B d g n j := by
  induction n with
  | zero => simp [B]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [B, sh]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j => d (B d g n j)) n]
    rw [Finset.sum_range_succ (fun j => d (B d g n (j + 1))) n]
    simp [B_hi d g n (n + 1) (by omega)]
    ring

theorem bell (p : ℕ) [Fact p.Prime] [CharP K p] (d : Derivation k K K) (g : K) :
    (fun f => d f + g * f)^[p] 1 = g ^ p + d^[p - 1] g := by
  have hp := (Fact.out : p.Prime)
  have key : ∀ j : ℕ, (j : K) * B d g p j = if j = 1 then d^[p - 1] g else 0 := by
    intro j
    rw [star, Finset.sum_eq_single (p, 0)]
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      cases j with
      | zero => simp [sh]
      | succ j => cases j <;> simp [sh, B, Gs]
    · rintro ⟨a, b⟩ hab hne
      rw [HasAntidiagonal.mem_antidiagonal] at hab
      simp only at hab
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp [Gs]
      · have hap : a < p := by
          rcases Nat.eq_zero_or_pos b with rfl | hb
          · exact absurd (by simp at hab; rw [hab]) hne
          · omega
        have : (p.choose a : K) = 0 :=
          (CharP.cast_eq_zero_iff K p _).mpr (hp.dvd_choose_self ha.ne' hap)
        simp [this]
    · intro h; exact absurd (by simp) h
  have hz : ∀ j, j < p → j ≠ 1 → B d g p j = 0 := by
    intro j hj hj1
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      exact B_zero d g q
    · have h := key j
      rw [if_neg hj1] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd ((CharP.cast_eq_zero_iff K p j).mp h) (Nat.not_dvd_of_pos_of_lt hj0 hj)
      · exact h
  rw [B_sum, Finset.sum_range_succ, B_diag, Finset.sum_eq_single 1]
  · have := key 1
    simp at this
    rw [this]; ring
  · intro j hj hj1
    exact hz j (Finset.mem_range.mp hj) hj1
  · intro h; exact absurd (Finset.mem_range.mpr hp.one_lt) h

theorem kernel (L : K → K) (n : ℕ) (hn : L^[n] 1 = 0) :
    ∃ h : K, h ≠ 0 ∧ L h = 0 := by
  induction n with
  | zero => exact absurd hn one_ne_zero
  | succ n ih =>
    by_cases h0 : L^[n] 1 = 0
    · exact ih h0
    · exact ⟨_, h0, (Function.iterate_succ_apply' L n 1).symm.trans hn⟩

theorem iter (d : Derivation k K K) (x c : K) (hx : d x = 1) (hc : d c = 0) (i : ℕ) :
    ∀ j : ℕ, d^[j] (c * x ^ i) = c * (i.descFactorial j : K) * x ^ (i - j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Nat.descFactorial_succ, mul_comm c, mul_assoc, dnat,
      dmul, hc, d.leibniz_pow, hx]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.sub_add_eq]
    ring

theorem closure_top (p : ℕ) [Fact p.Prime] [CharP K p] [IsAlgClosed k] (S : Set K) (x : K)
    (hS : S = {x}) [Algebra.IsSeparable (IntermediateField.adjoin k S) K] :
    Subring.closure (Set.range (fun a : K => a ^ p) ∪ {x}) = ⊤ := by
  have hp := (Fact.out : p.Prime)
  subst hS
  set R := Subring.closure (Set.range (fun a : K => a ^ p) ∪ {x}) with hR
  have hinv : ∀ f ∈ R, f⁻¹ ∈ R := by
    intro f hf
    by_cases hf0 : f = 0
    · rw [hf0, inv_zero]; exact R.zero_mem
    · have e : f⁻¹ = f ^ (p - 1) * (f⁻¹) ^ p := by
        have h1 : f ^ (p - 1) * f = f ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
        refine inv_eq_of_mul_eq_one_left ?_
        rw [mul_right_comm, h1, ← mul_pow, mul_inv_cancel₀ hf0, one_pow]
      rw [e]
      exact R.mul_mem (R.pow_mem hf _) (Subring.subset_closure (Or.inl ⟨f⁻¹, rfl⟩))
  let E : Subfield K := { R with inv_mem' := hinv }
  have hk : ∀ c : k, algebraMap k K c ∈ E := by
    intro c
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    rw [map_pow]
    exact Subring.subset_closure (Or.inl ⟨algebraMap k K z, rfl⟩)
  let E' : IntermediateField k K := E.toIntermediateField hk
  have hle : IntermediateField.adjoin k {x} ≤ E' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y rfl
    exact Subring.subset_closure (Or.inr rfl)
  let E2 := IntermediateField.extendScalars hle
  have : CharP E2 p := (RingHom.charP_iff (algebraMap E2 K) (algebraMap E2 K).injective p).mpr inferInstance
  have : ExpChar E2 p := ExpChar.prime hp
  have : IsPurelyInseparable E2 K :=
    (isPurelyInseparable_iff_pow_mem E2 p).mpr fun y =>
      ⟨1, ⟨⟨y ^ p, Subring.subset_closure (Or.inl ⟨y, rfl⟩)⟩, by simp⟩⟩
  have surj := IsPurelyInseparable.surjective_algebraMap_of_isSeparable E2 K
  rw [Subring.eq_top_iff']
  intro y
  obtain ⟨⟨z, hz⟩, rfl⟩ := surj y
  exact hz

theorem span_top (p : ℕ) [Fact p.Prime] (x : K)
    (hR : Subring.closure (Set.range (fun a : K => a ^ p) ∪ {x}) = ⊤) (f : K) :
    f ∈ AddSubgroup.closure {y : K | ∃ c : K, ∃ i : ℕ, i < p ∧ y = c ^ p * x ^ i} := by
  have hp := (Fact.out : p.Prime)
  set T := AddSubgroup.closure {y : K | ∃ c : K, ∃ i : ℕ, i < p ∧ y = c ^ p * x ^ i} with hT
  have key : ∀ f : K, ∀ t ∈ T, f * t ∈ T := by
    intro f
    have hf : f ∈ Subring.closure (Set.range (fun a : K => a ^ p) ∪ {x}) := hR ▸ trivial
    induction hf using Subring.closure_induction with
    | mem f hf =>
      intro t ht
      induction ht using AddSubgroup.closure_induction with
      | mem t ht =>
        obtain ⟨c, i, hi, rfl⟩ := ht
        rcases hf with ⟨a, rfl⟩ | rfl
        · exact AddSubgroup.subset_closure ⟨a * c, i, hi, by simp only; ring⟩
        · by_cases hi' : i + 1 < p
          · exact AddSubgroup.subset_closure ⟨c, i + 1, hi', by ring⟩
          · have e : i + 1 = p := by omega
            refine AddSubgroup.subset_closure ⟨c * f, 0, hp.pos, ?_⟩
            rw [← e]; ring
      | zero => rw [mul_zero]; exact T.zero_mem
      | add t1 t2 _ _ h1 h2 => rw [mul_add]; exact T.add_mem h1 h2
      | neg t _ h => rw [mul_neg]; exact T.neg_mem h
    | zero => intro t _; rw [zero_mul]; exact T.zero_mem
    | one => intro t ht; rwa [one_mul]
    | add f1 f2 _ _ h1 h2 => intro t ht; rw [add_mul]; exact T.add_mem (h1 t ht) (h2 t ht)
    | neg f _ h => intro t ht; rw [neg_mul]; exact T.neg_mem (h t ht)
    | mul f1 f2 _ _ h1 h2 => intro t ht; rw [mul_assoc]; exact h1 _ (h2 t ht)
  have h1 : (1 : K) ∈ T := AddSubgroup.subset_closure ⟨1, 0, hp.pos, by simp⟩
  simpa using key f 1 h1

open KaehlerDifferential in
theorem core (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] (x : K)
    (hR : Subring.closure (Set.range (fun a : K => a ^ p) ∪ {x}) = ⊤)
    (𝒞 : Ω[K⁄k] →+ Ω[K⁄k]) (h𝒞 : OMA.S_mo_391299.IsCartierOperator p k K 𝒞)
    (ω : Ω[K⁄k]) (hfix : 𝒞 ω = ω) : ∃ f : K, f ≠ 0 ∧ ω = f⁻¹ • D k K f := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hC1, hC2, hC3⟩ := h𝒞
  have hpow : ∀ a : K, D k K (a ^ p) = 0 := fun a => by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  have hD : ∀ f : K, ∃ c : K, D k K f = c • D k K x := by
    intro f
    have hf : f ∈ Subring.closure (Set.range (fun a : K => a ^ p) ∪ {x}) := hR ▸ trivial
    induction hf using Subring.closure_induction with
    | mem f hf =>
      rcases hf with ⟨a, rfl⟩ | rfl
      · exact ⟨0, by simp only [hpow, zero_smul]⟩
      · exact ⟨1, by rw [one_smul]⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨0, by simp⟩
    | add f1 f2 _ _ h1 h2 =>
      obtain ⟨c1, h1⟩ := h1
      obtain ⟨c2, h2⟩ := h2
      exact ⟨c1 + c2, by rw [map_add, h1, h2, add_smul]⟩
    | neg f _ h =>
      obtain ⟨c, h⟩ := h
      exact ⟨-c, by rw [map_neg, h, neg_smul]⟩
    | mul f1 f2 _ _ h1 h2 =>
      obtain ⟨c1, h1⟩ := h1
      obtain ⟨c2, h2⟩ := h2
      exact ⟨f1 * c2 + f2 * c1, by rw [Derivation.leibniz, h1, h2, add_smul, mul_smul, mul_smul]⟩
  have hω : ∀ ω : Ω[K⁄k], ∃ g : K, ω = g • D k K x := by
    intro ω
    have hmem : ω ∈ Submodule.span K (Set.range (D k K)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hmem using Submodule.span_induction with
    | mem ω h =>
      obtain ⟨f, rfl⟩ := h
      exact hD f
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ h1 h2 =>
      obtain ⟨c1, h1⟩ := h1
      obtain ⟨c2, h2⟩ := h2
      exact ⟨c1 + c2, by rw [h1, h2, add_smul]⟩
    | smul r a _ h =>
      obtain ⟨c, h⟩ := h
      exact ⟨r * c, by rw [h, mul_smul]⟩
  by_cases hx0 : D k K x = 0
  · obtain ⟨g, rfl⟩ := hω ω
    exact ⟨1, one_ne_zero, by simp [hx0]⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hx0
  let d : Derivation k K K := φ.compDer (D k K)
  have hdx : d x = 1 := hφ
  have hd : ∀ f : K, D k K f = d f • D k K x := by
    intro f
    obtain ⟨c, hc⟩ := hD f
    have : d f = c := by
      change φ (D k K f) = c
      rw [hc, map_smul, hφ, smul_eq_mul, mul_one]
    rw [this, hc]
  have hdp : ∀ a : K, d (a ^ p) = 0 := fun a => by
    change φ (D k K (a ^ p)) = 0
    rw [hpow, map_zero]
  have hfac : (((p - 1).factorial : ℕ) : K) = -1 := by
    have h := ZMod.wilsons_lemma (p := p)
    have h2 : (((p - 1).factorial + 1 : ℕ) : ZMod p) = 0 := by
      push_cast; rw [h]; ring
    have h3 : (((p - 1).factorial + 1 : ℕ) : K) = 0 :=
      (CharP.cast_eq_zero_iff K p _).mpr ((ZMod.natCast_eq_zero_iff _ _).mp h2)
    push_cast at h3
    linear_combination h3
  have hQ : ∀ f ∈ AddSubgroup.closure {y : K | ∃ c : K, ∃ i : ℕ, i < p ∧ y = c ^ p * x ^ i},
      ∃ a : K, 𝒞 (f • D k K x) = a • D k K x ∧ a ^ p = - d^[p - 1] f := by
    intro f hf
    induction hf using AddSubgroup.closure_induction with
    | mem f hf =>
      obtain ⟨c, i, hi, rfl⟩ := hf
      rw [mul_smul, hC1, iter d x (c ^ p) hdx (hdp c)]
      by_cases hi' : i = p - 1
      · subst hi'
        refine ⟨c, by rw [hC3], ?_⟩
        rw [Nat.descFactorial_self, hfac]
        simp
      · have hlt : i < p - 1 := by omega
        have hne : ((i + 1 : ℕ) : k) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd (Nat.succ_pos i) ((CharP.cast_eq_zero_iff k p _).mp h0)
          omega
        have e : x ^ i • D k K x = D k K (((i + 1 : ℕ) : k)⁻¹ • x ^ (i + 1)) := by
          rw [Derivation.map_smul, Derivation.leibniz_pow, Nat.add_sub_cancel,
            ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hne, one_smul]
        refine ⟨0, by rw [e, hC2, smul_zero, zero_smul], ?_⟩
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
        simp [hp.ne_zero]
    | zero => exact ⟨0, by simp [hp.ne_zero]⟩
    | add f1 f2 _ _ h1 h2 =>
      obtain ⟨a1, h1, h1'⟩ := h1
      obtain ⟨a2, h2, h2'⟩ := h2
      refine ⟨a1 + a2, by rw [add_smul, map_add, h1, h2, add_smul], ?_⟩
      rw [add_pow_char, iterate_map_add, h1', h2', neg_add]
    | neg f _ h =>
      obtain ⟨a, h, h'⟩ := h
      refine ⟨-a, by rw [neg_smul, map_neg, h, neg_smul], ?_⟩
      rw [iterate_map_neg, ← h', ← frobenius_def, map_neg, frobenius_def]
  obtain ⟨g, rfl⟩ := hω ω
  obtain ⟨a, ha, hap⟩ := hQ g (span_top p x hR g)
  have hag : a = g := by
    have h := congrArg φ (ha.symm.trans hfix)
    simpa [hφ] using h
  subst hag
  have hb := bell p d (-a)
  have hz : (fun f => d f + -a * f)^[p] 1 = 0 := by
    rw [hb, iterate_map_neg, ← frobenius_def, map_neg, frobenius_def, hap]
    ring
  obtain ⟨h, hh0, hh⟩ := kernel _ p hz
  refine ⟨h, hh0, ?_⟩
  have hdh : d h = a * h := by linear_combination hh
  rw [hd h, hdh, smul_smul]
  congr 1
  field_simp

end OMA.P_mo_391299

open KaehlerDifferential in
theorem OMA.solution : type_of% @OMA.S_mo_391299.main := by
  intro p _ k _ _ _ K _ _ _ htr 𝒞 h𝒞 ω hfix
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hcard : s.card = 1 := by
    have h := hs.cardinalMk_eq_trdeg
    rw [htr, Cardinal.mk_coe_finset] at h
    exact_mod_cast h
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  have hR := OMA.P_mo_391299.closure_top (k := k) p (↑({x} : Finset K) : Set K) x
    (Finset.coe_singleton x)
  exact OMA.P_mo_391299.core p x hR 𝒞 h𝒞 ω hfix
