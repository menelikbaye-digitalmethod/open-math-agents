import OMAStatements.S_mo_263027

namespace OMA.P_mo_263027

open MvPolynomial OMA.S_mo_263027

/-! Counterexample: `A/(x, y^2) ⊕ A/(y, x^2)`, realised on `D × D` with `D = ℂ[ε]`,
`x ↦ (0, ε)`, `y ↦ (ε, 0)`. -/

abbrev D : Type := TrivSqZeroExt ℂ ℂ

noncomputable abbrev eps : D := TrivSqZeroExt.inr 1

noncomputable def phi : A →ₐ[ℂ] D × D := aeval ![((0 : D), eps), (eps, (0 : D))]

noncomputable instance instM : Module A (D × D) := Module.compHom (D × D) (phi : A →+* D × D)

theorem smul_def (a : A) (r : D × D) : a • r = phi a * r := rfl

theorem phi_fst (a : A) : (phi a).1.fst = eval 0 a ∧ (phi a).2.fst = eval 0 a := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [phi, TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [phi]

theorem phi_X0 : phi (X 0) = ((0 : D), eps) := by simp [phi]
theorem phi_X1 : phi (X 1) = (eps, (0 : D)) := by simp [phi]

section generic

variable {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

def Cyc (N : Type) [AddCommGroup N] [Module A N] : Prop := ∃ v : N, ∀ w : N, ∃ a : A, a • v = w

def Soc (v : N) : Prop := ∀ a : A, ∃ c : ℂ, a • v = (C c : A) • v

def QP (N : Type) [AddCommGroup N] [Module A N] : Prop :=
  ∃ (v : N) (W : Submodule A N), v ∉ W ∧ Soc v ∧ ∀ u : N, ∃ c : ℂ, u - (C c : A) • v ∈ W

def TP (N : Type) [AddCommGroup N] [Module A N] : Prop :=
  ∀ a b : A, (∀ n : N, a • a • n = 0) → (∀ n : N, b • b • n = 0) →
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ n : N, (C s * a + C t * b) • n = 0

def UP (N : Type) [AddCommGroup N] [Module A N] : Prop :=
  ∀ v w : N, Soc v → Soc w → ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ (C s : A) • v + (C t : A) • w = 0

theorem sigC (σ : A ≃ₐ[ℂ] A) (c : ℂ) : σ (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]; exact σ.commutes c

theorem cyc_tr (h : IsoUpToCoord M N) (hN : Cyc N) : Cyc M := by
  obtain ⟨σ, f, hf⟩ := h
  obtain ⟨v, hv⟩ := hN
  refine ⟨f.symm v, fun w => ?_⟩
  obtain ⟨a, ha⟩ := hv (f w)
  refine ⟨σ.symm a, f.injective ?_⟩
  rw [hf, AlgEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ha]

theorem tp_tr (h : IsoUpToCoord M N) (hN : TP N) : TP M := by
  obtain ⟨σ, f, hf⟩ := h
  intro a b ha hb
  have ha' : ∀ n : N, σ a • σ a • n = 0 := fun n => by
    obtain ⟨m, rfl⟩ := f.surjective n
    rw [← hf, ← hf, ha, map_zero]
  have hb' : ∀ n : N, σ b • σ b • n = 0 := fun n => by
    obtain ⟨m, rfl⟩ := f.surjective n
    rw [← hf, ← hf, hb, map_zero]
  obtain ⟨s, t, hst, h0⟩ := hN (σ a) (σ b) ha' hb'
  refine ⟨s, t, hst, fun m => f.injective ?_⟩
  rw [hf, map_zero, map_add, map_mul, map_mul, sigC, sigC]
  exact h0 _

theorem soc_tr (σ : A ≃ₐ[ℂ] A) (f : M ≃+ N) (hf : ∀ (a : A) (m : M), f (a • m) = σ a • f m)
    (v : M) (hv : Soc v) : Soc (f v) := by
  intro a
  obtain ⟨c, hc⟩ := hv (σ.symm a)
  refine ⟨c, ?_⟩
  rw [← sigC σ c, ← hf, ← hc, hf, AlgEquiv.apply_symm_apply]

theorem up_tr (h : IsoUpToCoord M N) (hN : UP N) : UP M := by
  obtain ⟨σ, f, hf⟩ := h
  intro v w hv hw
  obtain ⟨s, t, hst, h0⟩ := hN (f v) (f w) (soc_tr σ f hf v hv) (soc_tr σ f hf w hw)
  refine ⟨s, t, hst, f.injective ?_⟩
  rw [map_add, hf, hf, sigC, sigC, h0, map_zero]

theorem qp_tr (h : IsoUpToCoord M N) (hN : QP N) : QP M := by
  obtain ⟨σ, f, hf⟩ := h
  obtain ⟨v, W, hvW, hsoc, hsp⟩ := hN
  refine ⟨f.symm v,
    { carrier := {m | f m ∈ W}
      add_mem' := fun {a b} ha hb => by
        show f (a + b) ∈ W
        rw [map_add]; exact W.add_mem ha hb
      zero_mem' := by
        show f 0 ∈ W
        rw [map_zero]; exact W.zero_mem
      smul_mem' := fun c m hm => by
        show f (c • m) ∈ W
        rw [hf]; exact W.smul_mem _ hm }, ?_, ?_, ?_⟩
  · show ¬ f (f.symm v) ∈ W
    rwa [AddEquiv.apply_symm_apply]
  · intro a
    obtain ⟨c, hc⟩ := hsoc (σ a)
    exact ⟨c, f.injective (by rw [hf, hf, sigC, AddEquiv.apply_symm_apply, hc])⟩
  · intro u
    obtain ⟨c, hc⟩ := hsp (f u)
    refine ⟨c, ?_⟩
    show f (u - (C c : A) • f.symm v) ∈ W
    rw [map_sub, hf, sigC, AddEquiv.apply_symm_apply]
    exact hc

end generic

/-! Facts about the listed modules. -/

theorem qsmul (I : Ideal A) (a : A) (w : A ⧸ I) : a • w = Ideal.Quotient.mk I a * w := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
  rfl

theorem cyc_quot (I : Ideal A) : Cyc (A ⧸ I) := by
  refine ⟨1, fun w => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
  exact ⟨a, by rw [qsmul, mul_one]⟩

theorem ev (a : A) : a - C (eval 0 a) ∈ maxIdeal := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have e : p + q - C (eval 0 (p + q)) = (p - C (eval 0 p)) + (q - C (eval 0 q)) := by
      simp; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have e : p * X i - C (eval 0 (p * X i)) = p * X i := by simp
    rw [e]
    exact Ideal.mul_mem_left _ p (Ideal.subset_span (by fin_cases i <;> simp))

theorem mI_le : maxIdeal ≤ RingHom.ker (eval (0 : Fin 2 → ℂ)) :=
  Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> simp)

theorem one_ne : (1 : k) ≠ 0 := by
  intro h
  have h1 : (1 : A) ∈ maxIdeal := Ideal.Quotient.eq_zero_iff_mem.mp h
  have := mI_le h1
  simp at this

theorem ksmul (a : A) : a • (1 : k) = (C (eval 0 a) : A) • (1 : k) := by
  rw [qsmul, qsmul, mul_one, mul_one]
  exact Ideal.Quotient.eq.mpr (ev a)

theorem qp_of {N : Type} [AddCommGroup N] [Module A N] (π : N →ₗ[A] k) (v : N)
    (hπ : π v = 1) (hs : ∀ a : A, a • v = (C (eval 0 a) : A) • v) : QP N := by
  refine ⟨v, LinearMap.ker π, ?_, fun a => ⟨_, hs a⟩, fun u => ?_⟩
  · rw [LinearMap.mem_ker, hπ]; exact one_ne
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (π u)
    refine ⟨eval 0 b, ?_⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, hπ, ← ksmul, ← hb, qsmul, mul_one]
    exact sub_self _

theorem qp_k (N : Type) [AddCommGroup N] [Module A N] : QP (k × N) :=
  qp_of (LinearMap.fst A k N) (1, 0) rfl fun a => by
    ext
    · exact ksmul a
    · simp

theorem qp_kk (N : Type) [AddCommGroup N] [Module A N] : QP ((k × k) × N) :=
  qp_of ((LinearMap.fst A k k).comp (LinearMap.fst A (k × k) N)) ((1, 0), 0) rfl fun a => by
    ext
    · exact ksmul a
    · simp
    · simp

noncomputable abbrev I9 : Ideal A := Ideal.span {x, y ^ 2}

theorem x_mem9 : (X 0 : A) ∈ I9 := Ideal.subset_span (by simp)
theorem y_mem9 : (X 1 : A) ^ 2 ∈ I9 := Ideal.subset_span (by simp)

theorem I9_le : I9 ≤ RingHom.ker (eval (0 : Fin 2 → ℂ)) :=
  Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> simp)

theorem nf9 (a : A) : ∃ p q : ℂ, a - (C p + C q * X 1) ∈ I9 := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨c, 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨p, q, h⟩ := ha
    obtain ⟨p', q', h'⟩ := hb
    refine ⟨p + p', q + q', ?_⟩
    have e : a + b - (C (p + p') + C (q + q') * X 1) =
        (a - (C p + C q * X 1)) + (b - (C p' + C q' * X 1)) := by
      simp only [map_add]; ring
    rw [e]; exact Ideal.add_mem _ h h'
  | mul_X a i ha =>
    obtain ⟨p, q, h⟩ := ha
    fin_cases i
    · exact ⟨0, 0, by simpa using Ideal.mul_mem_left _ a x_mem9⟩
    · refine ⟨0, p, ?_⟩
      have e : a * X 1 - (C 0 + C p * X 1) =
          (a - (C p + C q * X 1)) * X 1 + C q * X 1 ^ 2 := by
        simp only [map_zero]; ring
      show a * X 1 - (C 0 + C p * X 1) ∈ I9
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ y_mem9)

theorem kill9 (c : A) (hc : c ∈ I9) (n : (A ⧸ I9) × (A ⧸ I9)) : c • n = 0 := by
  have hz : ∀ w : A ⧸ I9, c • w = 0 := fun w => by
    rw [qsmul, Ideal.Quotient.eq_zero_iff_mem.mpr hc, zero_mul]
  ext
  · exact hz _
  · exact hz _

theorem key9 (a : A) (ha : ∀ n : (A ⧸ I9) × (A ⧸ I9), a • a • n = 0) :
    ∃ q : ℂ, a - C q * X 1 ∈ I9 := by
  obtain ⟨p, q, hpq⟩ := nf9 a
  have h1 : a * a ∈ I9 := by
    have h := congrArg Prod.fst (ha (1, 0))
    have h' : a • a • (1 : A ⧸ I9) = 0 := h
    rw [qsmul, qsmul, mul_one, ← map_mul] at h'
    exact Ideal.Quotient.eq_zero_iff_mem.mp h'
  have hp : p = 0 := by
    have h2 : (C p + C q * X 1) * (C p + C q * X 1) ∈ I9 := by
      have e : (C p + C q * X 1) * (C p + C q * X 1) =
          a * a - (a - (C p + C q * X 1)) * (a + (C p + C q * X 1)) := by ring
      rw [e]; exact I9.sub_mem h1 (I9.mul_mem_right _ hpq)
    have := I9_le h2
    simpa using this
  subst hp
  exact ⟨q, by simpa using hpq⟩

theorem tp9 : TP ((A ⧸ I9) × (A ⧸ I9)) := by
  intro a b ha hb
  obtain ⟨q, hq⟩ := key9 a ha
  obtain ⟨q', hq'⟩ := key9 b hb
  by_cases hq0 : q = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, fun n => kill9 _ ?_ n⟩
    simpa [hq0] using hq
  · refine ⟨q', -q, Or.inr (neg_ne_zero.mpr hq0), fun n => kill9 _ ?_ n⟩
    have e : C q' * a + C (-q) * b = C q' * (a - C q * X 1) - C q * (b - C q' * X 1) := by
      simp only [map_neg]; ring
    rw [e]; exact I9.sub_mem (I9.mul_mem_left _ hq) (I9.mul_mem_left _ hq')

/-! The dual module. -/

section dual

variable {J : Ideal A}

theorem fn_smul (a : A) (f : KDual J) (w : A ⧸ J) :
    (a • f).fn w = f.fn (Ideal.Quotient.mk J a * w) := rfl

theorem fn_add (f g : KDual J) (w : A ⧸ J) : (f + g).fn w = f.fn w + g.fn w := rfl

theorem fn_C (c : ℂ) (f : KDual J) (w : A ⧸ J) : ((C c : A) • f).fn w = c * f.fn w := by
  rw [fn_smul]
  have : Ideal.Quotient.mk J (C c) * w = c • w := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_mul, ← MvPolynomial.smul_eq_C_mul]; rfl
  rw [this, map_smul, smul_eq_mul]

theorem fn_pow (f : KDual J) (i : Fin 2) (c : ℂ) (h : (X i : A) • f = (C c : A) • f) (n : ℕ) :
    ∀ w : A ⧸ J, f.fn (Ideal.Quotient.mk J (X i) ^ n * w) = c ^ n * f.fn w := by
  induction n with
  | zero => intro w; simp
  | succ n ih =>
    intro w
    rw [pow_succ, mul_assoc, ih, ← fn_smul, h, fn_C]; ring

theorem vanish (f : KDual J) (hf : Soc f) (i : Fin 2) (n : ℕ) (h : (X i : A) ^ n ∈ J)
    (w : A ⧸ J) : f.fn (Ideal.Quotient.mk J (X i) * w) = 0 := by
  obtain ⟨c, hc⟩ := hf (X i)
  have hp := fn_pow f i c hc n
  have hz : Ideal.Quotient.mk J (X i) ^ n = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [← fn_smul, hc, fn_C]
  have := hp w
  rw [hz, zero_mul, map_zero] at this
  rcases mul_eq_zero.mp this.symm with h1 | h1
  · rw [pow_eq_zero_iff'.mp h1 |>.1, zero_mul]
  · rw [h1, mul_zero]

theorem soc_val (f : KDual J) (hf : Soc f) (n0 n1 : ℕ) (h0 : (X 0 : A) ^ n0 ∈ J)
    (h1 : (X 1 : A) ^ n1 ∈ J) (b : A) :
    f.fn (Ideal.Quotient.mk J b) = eval 0 b * f.fn 1 := by
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (ev b)
  have e : b = C (eval 0 b) * 1 + (X 0 * u + X 1 * v) := by
    have : u * X 0 + v * X 1 = b - C (eval 0 b) := huv
    linear_combination -this
  have e2 : f.fn (Ideal.Quotient.mk J b) = f.fn (Ideal.Quotient.mk J (C (eval 0 b)) * 1) +
      (f.fn (Ideal.Quotient.mk J (X 0) * Ideal.Quotient.mk J u) +
        f.fn (Ideal.Quotient.mk J (X 1) * Ideal.Quotient.mk J v)) := by
    conv_lhs => rw [e]
    simp only [map_add, map_mul, map_one]
  rw [e2, vanish f hf 0 n0 h0, vanish f hf 1 n1 h1, ← fn_smul, fn_C]
  ring

theorem up_dual (n0 n1 : ℕ) (h0 : (X 0 : A) ^ n0 ∈ J) (h1 : (X 1 : A) ^ n1 ∈ J) :
    UP (KDual J) := by
  intro f g hf hg
  have vf := soc_val f hf n0 n1 h0 h1
  have vg := soc_val g hg n0 n1 h0 h1
  by_cases hz : f.fn 1 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    refine LinearMap.ext fun w => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    show ((C 1 : A) • f + (C 0 : A) • g).fn (Ideal.Quotient.mk J b) = 0
    rw [fn_add, fn_C, fn_C, vf, hz]; ring
  · refine ⟨g.fn 1, -f.fn 1, Or.inr (neg_ne_zero.mpr hz), ?_⟩
    refine LinearMap.ext fun w => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    show ((C (g.fn 1) : A) • f + (C (-f.fn 1) : A) • g).fn (Ideal.Quotient.mk J b) = 0
    rw [fn_add, fn_C, fn_C, vf, vg]; ring

end dual

/-! Facts about the counterexample `D × D`. -/

theorem c1 (a : A) : (phi a).1.fst = eval 0 a := (phi_fst a).1
theorem c2 (a : A) : (phi a).2.fst = eval 0 a := (phi_fst a).2

theorem X0_smul (r : D × D) : (X 0 : A) • r = (0, eps * r.2) := by
  rw [smul_def, phi_X0]; ext <;> simp

theorem X1_smul (r : D × D) : (X 1 : A) • r = (eps * r.1, 0) := by
  rw [smul_def, phi_X1]; ext <;> simp

theorem C_smul (c : ℂ) (r : D × D) : (C c : A) • r = c • r := by
  rw [smul_def, Algebra.smul_def]
  simp only [phi, aeval_C]

theorem not_cyc : ¬ Cyc (D × D) := by
  rintro ⟨v, hv⟩
  obtain ⟨a, ha⟩ := hv (1, 0)
  obtain ⟨b, hb⟩ := hv (0, 1)
  have h1 := congrArg (fun r : D × D => r.1.fst) ha
  have h2 := congrArg (fun r : D × D => r.2.fst) ha
  have h3 := congrArg (fun r : D × D => r.2.fst) hb
  simp [smul_def, c1, c2] at h1 h2 h3
  rcases h2 with h | h
  · rw [h, zero_mul] at h1; exact zero_ne_one h1
  · rw [h, mul_zero] at h3; exact zero_ne_one h3

theorem not_qp : ¬ QP (D × D) := by
  rintro ⟨v, W, hvW, hsoc, hsp⟩
  obtain ⟨c0, h0⟩ := hsoc (X 0)
  obtain ⟨c1', h1⟩ := hsoc (X 1)
  rw [X0_smul, C_smul] at h0
  rw [X1_smul, C_smul] at h1
  have a1 := congrArg (fun r : D × D => r.2.fst) h0
  have a2 := congrArg (fun r : D × D => r.2.snd) h0
  have b1 := congrArg (fun r : D × D => r.1.fst) h1
  have b2 := congrArg (fun r : D × D => r.1.snd) h1
  simp at a1 a2 b1 b2
  have hv2 : v.2.fst = 0 := by
    rcases a1 with h | h
    · rw [a2, h, zero_mul]
    · exact h
  have hv1 : v.1.fst = 0 := by
    rcases b1 with h | h
    · rw [b2, h, zero_mul]
    · exact h
  have z0 : (X 0 : A) • v = 0 := by rw [X0_smul]; ext <;> simp [hv2]
  have z1 : (X 1 : A) • v = 0 := by rw [X1_smul]; ext <;> simp [hv1]
  have hW : ∀ (i : Fin 2) (u : D × D), (X i : A) • u ∈ W := by
    intro i u
    obtain ⟨c, hc⟩ := hsp u
    have := W.smul_mem (X i) hc
    have z : (X i : A) • v = 0 := by fin_cases i; exacts [z0, z1]
    rwa [smul_sub, smul_comm, z, smul_zero, sub_zero] at this
  apply hvW
  have e : v = (X 1 : A) • ((TrivSqZeroExt.inl v.1.snd, 0) : D × D) +
      (X 0 : A) • ((0, TrivSqZeroExt.inl v.2.snd) : D × D) := by
    rw [X0_smul, X1_smul]; ext <;> simp [hv1, hv2]
  rw [e]; exact W.add_mem (hW 1 _) (hW 0 _)

theorem not_tp : ¬ TP (D × D) := by
  intro h
  obtain ⟨s, t, hst, h0⟩ := h (X 0) (X 1)
    (fun n => by rw [X0_smul, X0_smul]; ext <;> simp)
    (fun n => by rw [X1_smul, X1_smul]; ext <;> simp)
  have h1 := h0 (1, 1)
  rw [add_smul, mul_smul, mul_smul, X0_smul, X1_smul, C_smul, C_smul] at h1
  have a := congrArg (fun r : D × D => r.1.snd) h1
  have b := congrArg (fun r : D × D => r.2.snd) h1
  simp at a b
  rcases hst with h | h
  · exact h b
  · exact h a

theorem soc_eps1 : Soc ((eps, 0) : D × D) := fun a => ⟨eval 0 a, by
  rw [C_smul, smul_def]; ext <;> simp [c1]⟩

theorem soc_eps2 : Soc ((0, eps) : D × D) := fun a => ⟨eval 0 a, by
  rw [C_smul, smul_def]; ext <;> simp [c2]⟩

theorem not_up : ¬ UP (D × D) := by
  intro h
  obtain ⟨s, t, hst, h0⟩ := h _ _ soc_eps1 soc_eps2
  rw [C_smul, C_smul] at h0
  have a := congrArg (fun r : D × D => r.1.snd) h0
  have b := congrArg (fun r : D × D => r.2.snd) h0
  simp at a b
  rcases hst with h | h
  · exact h a
  · exact h b

/-! Length and support of the counterexample. -/

instance instC : IsScalarTower ℂ A (D × D) := ⟨fun c a r => by
  rw [smul_def, smul_def, map_smul, smul_mul_assoc]⟩

theorem lenC : Module.length ℂ (D × D) = 4 := by
  have hD : Module.length ℂ D = 2 := by
    have e : Module.length ℂ D = Module.length ℂ (ℂ × ℂ) := rfl
    rw [e, Module.length_prod, Module.length_eq_one]
    norm_num
  rw [Module.length_prod, hD]; norm_num

theorem len_le : Module.length A (D × D) ≤ 4 := by
  have h := Submodule.length_le_length_restrictScalars ℂ (⊤ : Submodule A (D × D))
  rw [Submodule.restrictScalars_top, Module.length_top, Module.length_top, lenC] at h
  exact h

def N1 : Submodule A (D × D) where
  carrier := {r | r.1.fst = 0}
  add_mem' := fun {a b} ha hb => by
    have ha' : a.1.fst = 0 := ha
    have hb' : b.1.fst = 0 := hb
    show (a + b).1.fst = 0
    simp [ha', hb']
  zero_mem' := by
    show (0 : D × D).1.fst = 0
    simp
  smul_mem' := fun c r hr => by
    have hr' : r.1.fst = 0 := hr
    show (c • r).1.fst = 0
    simp [smul_def, hr']

def N2 : Submodule A (D × D) where
  carrier := {r | r.1.fst = 0 ∧ r.2.fst = 0}
  add_mem' := fun {a b} ha hb => by
    have ha' : a.1.fst = 0 ∧ a.2.fst = 0 := ha
    have hb' : b.1.fst = 0 ∧ b.2.fst = 0 := hb
    show (a + b).1.fst = 0 ∧ (a + b).2.fst = 0
    simp [ha'.1, ha'.2, hb'.1, hb'.2]
  zero_mem' := by
    show (0 : D × D).1.fst = 0 ∧ (0 : D × D).2.fst = 0
    simp
  smul_mem' := fun c r hr => by
    have hr' : r.1.fst = 0 ∧ r.2.fst = 0 := hr
    show (c • r).1.fst = 0 ∧ (c • r).2.fst = 0
    simp [smul_def, hr'.1, hr'.2]

def N3 : Submodule A (D × D) where
  carrier := {r | r.1.fst = 0 ∧ r.2.fst = 0 ∧ r.1.snd = 0}
  add_mem' := fun {a b} ha hb => by
    have ha' : a.1.fst = 0 ∧ a.2.fst = 0 ∧ a.1.snd = 0 := ha
    have hb' : b.1.fst = 0 ∧ b.2.fst = 0 ∧ b.1.snd = 0 := hb
    show (a + b).1.fst = 0 ∧ (a + b).2.fst = 0 ∧ (a + b).1.snd = 0
    simp [ha'.1, ha'.2.1, ha'.2.2, hb'.1, hb'.2.1, hb'.2.2]
  zero_mem' := by
    show (0 : D × D).1.fst = 0 ∧ (0 : D × D).2.fst = 0 ∧ (0 : D × D).1.snd = 0
    simp
  smul_mem' := fun c r hr => by
    have hr' : r.1.fst = 0 ∧ r.2.fst = 0 ∧ r.1.snd = 0 := hr
    show (c • r).1.fst = 0 ∧ (c • r).2.fst = 0 ∧ (c • r).1.snd = 0
    simp [smul_def, hr'.1, hr'.2.1, hr'.2.2]

theorem bot_lt_N3 : (⊥ : Submodule A (D × D)) < N3 := by
  rw [bot_lt_iff_ne_bot]
  intro h
  have hm : ((0, eps) : D × D) ∈ N3 := by
    show ((0, eps) : D × D).1.fst = 0 ∧ ((0, eps) : D × D).2.fst = 0 ∧
      ((0, eps) : D × D).1.snd = 0
    simp
  rw [h, Submodule.mem_bot] at hm
  have := congrArg (fun r : D × D => r.2.snd) hm
  simp at this

theorem N3_lt_N2 : N3 < N2 := by
  refine lt_of_le_of_ne (fun r hr => ?_) (fun h => ?_)
  · have hr' : r.1.fst = 0 ∧ r.2.fst = 0 ∧ r.1.snd = 0 := hr
    exact (⟨hr'.1, hr'.2.1⟩ : r.1.fst = 0 ∧ r.2.fst = 0)
  · have hm : ((eps, 0) : D × D) ∈ N2 := by
      show ((eps, 0) : D × D).1.fst = 0 ∧ ((eps, 0) : D × D).2.fst = 0
      simp
    rw [← h] at hm
    have hm' : ((eps, 0) : D × D).1.fst = 0 ∧ ((eps, 0) : D × D).2.fst = 0 ∧
      ((eps, 0) : D × D).1.snd = 0 := hm
    simp at hm'

theorem N2_lt_N1 : N2 < N1 := by
  refine lt_of_le_of_ne (fun r hr => ?_) (fun h => ?_)
  · have hr' : r.1.fst = 0 ∧ r.2.fst = 0 := hr
    exact (hr'.1 : r.1.fst = 0)
  · have hm : ((0, 1) : D × D) ∈ N1 := by
      show ((0, 1) : D × D).1.fst = 0
      simp
    rw [← h] at hm
    have hm' : ((0, 1) : D × D).1.fst = 0 ∧ ((0, 1) : D × D).2.fst = 0 := hm
    simp at hm'

theorem N1_lt_top : N1 < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro h
  have hm : ((1, 0) : D × D) ∈ N1 := by rw [h]; exact Submodule.mem_top
  have hm' : ((1, 0) : D × D).1.fst = 0 := hm
  simp at hm'

theorem len_eq : Module.length A (D × D) = 4 := by
  apply le_antisymm len_le
  have hfl : IsFiniteLength A (D × D) :=
    Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (by simp) len_le)
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).2
  have hs := Submodule.height_strictMono (R := A) (M := D × D)
  have a1 := Order.add_one_le_of_lt (hs bot_lt_N3)
  have a2 := Order.add_one_le_of_lt (hs N3_lt_N2)
  have a3 := Order.add_one_le_of_lt (hs N2_lt_N1)
  have a4 := Order.add_one_le_of_lt (hs N1_lt_top)
  rw [Module.length_eq_height]
  calc (4 : ℕ∞) = 0 + 1 + 1 + 1 + 1 := by norm_num
    _ ≤ Order.height (⊥ : Submodule A (D × D)) + 1 + 1 + 1 + 1 := by gcongr; exact zero_le
    _ ≤ Order.height N3 + 1 + 1 + 1 := by gcongr
    _ ≤ Order.height N2 + 1 + 1 := by gcongr
    _ ≤ Order.height N1 + 1 := by gcongr
    _ ≤ _ := a4

theorem supp : ∀ p ∈ Module.support A (D × D), p.asIdeal = maxIdeal := by
  intro p hp
  have hann := Module.annihilator_le_of_mem_support hp
  have h0 : (X 0 : A) ∈ p.asIdeal := by
    have : (X 0 * X 0 : A) ∈ p.asIdeal := hann (Module.mem_annihilator.mpr fun r => by
      rw [mul_smul, X0_smul, X0_smul]; ext <;> simp)
    exact (p.isPrime.mem_or_mem this).elim id id
  have h1 : (X 1 : A) ∈ p.asIdeal := by
    have : (X 1 * X 1 : A) ∈ p.asIdeal := hann (Module.mem_annihilator.mpr fun r => by
      rw [mul_smul, X1_smul, X1_smul]; ext <;> simp)
    exact (p.isPrime.mem_or_mem this).elim id id
  have hmp : maxIdeal ≤ p.asIdeal :=
    Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption)
  refine le_antisymm (fun a ha => ?_) hmp
  have hev := ev a
  have hc : C (eval 0 a) ∈ p.asIdeal := by
    have := p.asIdeal.sub_mem ha (hmp hev)
    simpa using this
  by_cases hz : eval (0 : Fin 2 → ℂ) a = 0
  · rw [hz] at hev
    simpa using hev
  · exfalso
    apply p.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have := p.asIdeal.mul_mem_left (C (eval 0 a)⁻¹) hc
    rwa [← C_mul, inv_mul_cancel₀ hz, C_1] at this

end OMA.P_mo_263027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263027.main) := by
  intro h
  rcases h (OMA.P_mo_263027.D × OMA.P_mo_263027.D) OMA.P_mo_263027.len_eq
    OMA.P_mo_263027.supp with h | h | h | h | h | h | h | h | h | h
  · exact OMA.P_mo_263027.not_cyc (OMA.P_mo_263027.cyc_tr h (OMA.P_mo_263027.cyc_quot _))
  · exact OMA.P_mo_263027.not_cyc (OMA.P_mo_263027.cyc_tr h (OMA.P_mo_263027.cyc_quot _))
  · exact OMA.P_mo_263027.not_cyc (OMA.P_mo_263027.cyc_tr h (OMA.P_mo_263027.cyc_quot _))
  · exact OMA.P_mo_263027.not_qp (OMA.P_mo_263027.qp_tr h (OMA.P_mo_263027.qp_k _))
  · exact OMA.P_mo_263027.not_qp (OMA.P_mo_263027.qp_tr h (OMA.P_mo_263027.qp_k _))
  · exact OMA.P_mo_263027.not_qp (OMA.P_mo_263027.qp_tr h (OMA.P_mo_263027.qp_k _))
  · exact OMA.P_mo_263027.not_qp (OMA.P_mo_263027.qp_tr h (OMA.P_mo_263027.qp_k _))
  · exact OMA.P_mo_263027.not_qp (OMA.P_mo_263027.qp_tr h (OMA.P_mo_263027.qp_kk _))
  · exact OMA.P_mo_263027.not_tp (OMA.P_mo_263027.tp_tr h OMA.P_mo_263027.tp9)
  · exact OMA.P_mo_263027.not_up (OMA.P_mo_263027.up_tr h
      (OMA.P_mo_263027.up_dual 3 2 (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))))
