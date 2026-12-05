import OMAStatements.S_mo_478193

namespace MO478193Proof

open Polynomial Real OMA.S_mo_478193 Matrix

section Mono
variable {d : ℕ} {α : Type*} [CommRing α]

private def Mono (f : Fin d → Fin d) (P : Fin d → Matrix (Fin 2) (Fin 2) α) :
    Matrix (Fin d × Fin 2) (Fin d × Fin 2) α :=
  fun x y => if y.1 = f x.1 then P x.1 x.2 y.2 else 0

private lemma Mono_mul (f g : Fin d → Fin d) (P Q : Fin d → Matrix (Fin 2) (Fin 2) α) :
    Mono f P * Mono g Q = Mono (g ∘ f) (fun i => P i * Q (f i)) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single (f x.1)]
  · simp only [Mono, if_true, Function.comp, mul_ite, mul_zero]
    split_ifs <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro k _ hk
    simp [Mono, hk]
  · simp

private lemma Mono_one :
    Mono (id : Fin d → Fin d) (fun _ => (1 : Matrix (Fin 2) (Fin 2) α)) = 1 := by
  ext x y
  simp only [Mono, id, Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all [eq_comm]

private lemma Mono_map {β : Type*} [CommRing β] (φ : α →+* β) (f : Fin d → Fin d)
    (P : Fin d → Matrix (Fin 2) (Fin 2) α) :
    (Mono f P).map φ = Mono f (fun i => (P i).map φ) := by
  ext x y
  simp only [Mono, Matrix.map_apply]
  split_ifs <;> simp

end Mono

private lemma R_add (x y : ℝ) : R x * R y = R (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, Matrix.mul_apply, Fin.sum_univ_two, mul_add, Real.cos_add, Real.sin_add] <;> ring

private lemma R_zero : R 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R]

private lemma charpoly_blockDiagonal' {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o]
    [DecidableEq o] (M : o → Matrix n n ℂ) :
    (blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  unfold Matrix.charpoly
  rw [← det_blockDiagonal]
  congr 1
  ext ⟨i, k⟩ ⟨j, k'⟩
  simp only [charmatrix_apply, blockDiagonal_apply, diagonal_apply, Prod.ext_iff]
  split_ifs <;> simp_all

private lemma charpoly_of_eigen {L : ℕ} (Mt : Matrix (Fin L) (Fin L) ℂ) (μ : Fin L → ℂ)
    (hμ : Function.Injective μ)
    (hv : ∀ k, ∃ v : Fin L → ℂ, v ≠ 0 ∧ Mt *ᵥ v = μ k • v) :
    Mt.charpoly = ∏ k, (X - C (μ k)) := by
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
  · exact monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  · exact Mt.charpoly_monic
  · apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hμ)
    intro k
    rw [dvd_iff_isRoot, IsRoot, eval_charpoly]
    obtain ⟨v, hv0, hvk⟩ := hv k
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨v, hv0, ?_⟩
    rw [sub_mulVec, hvk, scalar_apply]
    ext i
    simp
  · rw [charpoly_natDegree_eq_dim, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
    simp

private def Cyc {L : ℕ} (w : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  fun t t' => if (t' : ℕ) = ((t : ℕ) + 1) % L then w t else 0

private lemma exp_int (n : ℤ) (x : ℂ) : Complex.exp (2 * π * Complex.I * (n + x)) =
    Complex.exp (2 * π * Complex.I * x) := by
  rw [mul_add, Complex.exp_add, mul_comm (2 * π * Complex.I) (n : ℂ),
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma charpoly_Cyc {L : ℕ} (hL : 0 < L) (ψ : ℕ → ℝ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (Cyc (fun t : Fin L => Complex.exp (2 * π * Complex.I * (ψ t : ℂ)))).charpoly =
      ∏ k : Fin L, (X - C (Complex.exp (2 * π * Complex.I *
        ((((ε * (k : ℕ) : ℤ) : ℝ) + ∑ u ∈ Finset.range L, ψ u) / L : ℝ)))) := by
  apply charpoly_of_eigen
  · intro k k' h
    simp only at h
    rw [Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    have h2 : ((((((ε * (k : ℕ) : ℤ) : ℝ) + ∑ u ∈ Finset.range L, ψ u) / L : ℝ)) : ℂ) =
        ((((((ε * (k' : ℕ) : ℤ) : ℝ) + ∑ u ∈ Finset.range L, ψ u) / L : ℝ)) : ℂ) + n := by
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      rw [hn]; ring
    have h3 : (((ε * (k : ℕ) : ℤ) : ℝ) + ∑ u ∈ Finset.range L, ψ u) / L =
        (((ε * (k' : ℕ) : ℤ) : ℝ) + ∑ u ∈ Finset.range L, ψ u) / L + n := by
      exact_mod_cast h2
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    field_simp at h3
    have h4 : ((ε * (k : ℕ) : ℤ) : ℝ) = ((ε * (k' : ℕ) + n * L : ℤ) : ℝ) := by
      push_cast at h3 ⊢; linarith
    have h5 : ε * (k : ℕ) = ε * (k' : ℕ) + n * L := by exact_mod_cast h4
    have hk := k.2
    have hk' := k'.2
    apply Fin.ext
    rcases hε with rfl | rfl
    · rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · nlinarith
      · subst hn0; simp at h5; exact_mod_cast h5
      · nlinarith
    · rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · nlinarith
      · subst hn0; simp at h5; exact_mod_cast h5
      · nlinarith
  · intro k
    set S := ∑ u ∈ Finset.range L, ψ u with hS
    set α : ℝ := (((ε * (k : ℕ) : ℤ) : ℝ) + S) / L with hα
    refine ⟨fun t => Complex.exp (2 * π * Complex.I *
      (((t : ℕ) * α - ∑ u ∈ Finset.range t, ψ u : ℝ) : ℂ)), ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, hL⟩
      simp at this
    · ext t
      simp only [mulVec, dotProduct, Cyc, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨((t : ℕ) + 1) % L, Nat.mod_lt _ hL⟩]
      · simp only [if_true]
        rw [← Complex.exp_add, ← Complex.exp_add]
        rcases Nat.lt_or_ge ((t : ℕ) + 1) L with ht | ht
        · rw [Nat.mod_eq_of_lt ht]
          congr 1
          push_cast
          rw [Finset.sum_range_succ]
          ring
        · have htL : (t : ℕ) + 1 = L := le_antisymm (by omega) ht
          rw [htL, Nat.mod_self]
          have hLα : (L : ℝ) * α = ((ε * (k : ℕ) : ℤ) : ℝ) + S := by
            rw [hα]; field_simp
          have hSL : S = ∑ u ∈ Finset.range (t : ℕ), ψ u + ψ t := by
            rw [hS, show Finset.range L = Finset.range ((t : ℕ) + 1) by rw [htL],
              Finset.sum_range_succ]
          have : (2 * π * Complex.I * ((α : ℂ) + ((((t : ℕ) : ℝ) * α -
              ∑ u ∈ Finset.range (t : ℕ), ψ u : ℝ) : ℂ))) =
              2 * π * Complex.I * (((ε * (k : ℕ) : ℤ) : ℂ) + (ψ t : ℂ)) := by
            have hLt : ((t : ℕ) : ℝ) + 1 = L := by exact_mod_cast htL
            have : α + (((t : ℕ) : ℝ) * α - ∑ u ∈ Finset.range (t : ℕ), ψ u) =
                ((ε * (k : ℕ) : ℤ) : ℝ) + ψ t := by
              have : α + ((t : ℕ) : ℝ) * α = (L : ℝ) * α := by rw [← hLt]; ring
              linarith
            rw [show ((α : ℂ) + ((((t : ℕ) : ℝ) * α - ∑ u ∈ Finset.range (t : ℕ), ψ u : ℝ) : ℂ))
              = ((α + (((t : ℕ) : ℝ) * α - ∑ u ∈ Finset.range (t : ℕ), ψ u) : ℝ) : ℂ) by
                push_cast; ring, this]
            push_cast; ring
          rw [← mul_add, ← mul_add, this, exp_int]
          congr 1
          simp
      · intro t' _ ht'
        rw [if_neg]
        intro h; exact ht' (Fin.ext h)
      · simp

section Part2
variable {d : ℕ}

private def sh (hd : 0 < d) (b : ℕ) : Fin d → Fin d :=
  fun i => ⟨((i : ℕ) + b) % d, Nat.mod_lt _ hd⟩

private lemma A_eq (d m r : ℕ) :
    A d m r = Mono id (fun i : Fin d => R ((r : ℝ) ^ (i : ℕ) / m)) := by
  ext x y
  simp only [A, Mono, id, eq_comm]

private lemma A_pow (d m r a : ℕ) :
    A d m r ^ a = Mono id (fun i : Fin d => R (a * (r : ℝ) ^ (i : ℕ) / m)) := by
  induction a with
  | zero => simp [R_zero, Mono_one]
  | succ a ih =>
    rw [pow_succ, ih, A_eq, Mono_mul]
    congr 1
    funext i
    simp only [id, R_add]
    congr 1; push_cast; ring

private lemma B_eq (hd : 0 < d) (n : ℕ) : B d n = Mono (sh hd 1)
    (fun i : Fin d => if (i : ℕ) + 1 < d then 1 else R ((d : ℝ) / n)) := by
  ext x y
  simp only [B, Mono, sh, Fin.ext_iff]
  by_cases h : (x.1 : ℕ) + 1 < d
  · rw [Nat.mod_eq_of_lt h]; simp [h]
  · have : (x.1 : ℕ) + 1 = d := by omega
    rw [this, Nat.mod_self]; simp

private lemma divmod_succ (x d : ℕ) (hd : 0 < d) (h : x % d + 1 < d) : (x + 1) / d = x / d := by
  have e : x + 1 = (x % d + 1) + d * (x / d) := by have := Nat.mod_add_div x d; linarith
  rw [e, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt h, zero_add]

private lemma divmod_succ' (x d : ℕ) (hd : 0 < d) (h : ¬ x % d + 1 < d) :
    (x + 1) / d = x / d + 1 := by
  have hk := Nat.mod_lt x hd
  have h2 : x % d + 1 = d := by omega
  have e : x + 1 = d * (x / d + 1) := by have := Nat.mod_add_div x d; rw [Nat.mul_add]; linarith
  rw [e, Nat.mul_div_cancel_left _ hd]

private lemma B_pow (hd : 0 < d) (n b : ℕ) : B d n ^ b = Mono (sh hd b)
    (fun i : Fin d => R ((((i : ℕ) + b) / d : ℕ) * d / n)) := by
  induction b with
  | zero =>
    have : sh hd 0 = id := by funext i; ext; simp [sh, Nat.mod_eq_of_lt i.2]
    rw [this, pow_zero, ← Mono_one]
    congr 1; funext i; rw [Nat.add_zero, Nat.div_eq_of_lt i.2]; simp [R_zero]
  | succ b ih =>
    rw [pow_succ, ih, B_eq hd, Mono_mul]
    have hsh : sh hd 1 ∘ sh hd b = sh hd (b + 1) := by
      funext i; ext
      simp only [sh, Function.comp]
      have := Nat.ModEq.add_right 1 (Nat.mod_modEq ((i : ℕ) + b) d)
      unfold Nat.ModEq at this
      rw [this, Nat.add_assoc]
    rw [hsh]
    congr 1; funext i
    rw [← Nat.add_assoc]
    by_cases h : (sh hd b i : ℕ) + 1 < d
    · rw [if_pos h, mul_one]
      simp only [sh] at h
      rw [divmod_succ _ _ hd h]
    · rw [if_neg h, R_add]
      simp only [sh] at h
      rw [divmod_succ' _ _ hd h]
      congr 1; push_cast; ring

private noncomputable def φ' (d m n r a b : ℕ) (j : ℕ) : ℝ :=
  a * (r : ℝ) ^ j / m + (((j + b) / d : ℕ) : ℝ) * d / n

private lemma AB_eq (hd : 0 < d) (m n r a b : ℕ) :
    A d m r ^ a * B d n ^ b = Mono (sh hd b) (fun i => R (φ' d m n r a b i)) := by
  rw [A_pow, B_pow hd, Mono_mul]
  simp only [Function.comp_id, id, R_add, φ']

private noncomputable def U0 : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, Complex.I; 1, 1]
private noncomputable def U1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I / 2, 1 / 2; -Complex.I / 2, 1 / 2]

private lemma U01 : U0 * U1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U0, U1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
  simp [Complex.I_sq]

private def sg (c : Fin 2) : ℤ := if c = 0 then 1 else -1

private lemma key2 (θ : ℝ) : U1 * (R θ).map (fun x : ℝ => (x : ℂ)) * U0 =
    diagonal (fun c => Complex.exp (2 * π * Complex.I * (((sg c : ℝ) * θ : ℝ) : ℂ))) := by
  have e1 : Complex.exp (2 * π * Complex.I * (((sg 0 : ℝ) * θ : ℝ) : ℂ)) =
      Complex.cos (2 * π * θ) + Complex.sin (2 * π * θ) * Complex.I := by
    rw [← Complex.exp_mul_I]; congr 1; simp [sg]; ring
  have e2 : Complex.exp (2 * π * Complex.I * (((sg 1 : ℝ) * θ : ℝ) : ℂ)) =
      Complex.cos (2 * π * θ) - Complex.sin (2 * π * θ) * Complex.I := by
    rw [show Complex.cos (2 * π * θ) - Complex.sin (2 * π * θ) * Complex.I =
      Complex.cos (-(2 * π * θ)) + Complex.sin (-(2 * π * θ)) * Complex.I by
        rw [Complex.cos_neg, Complex.sin_neg]; ring, ← Complex.exp_mul_I]
    congr 1; simp [sg]; ring
  have hD : diagonal (fun c => Complex.exp (2 * π * Complex.I * (((sg c : ℝ) * θ : ℝ) : ℂ))) =
      !![Complex.cos (2 * π * θ) + Complex.sin (2 * π * θ) * Complex.I, 0;
        0, Complex.cos (2 * π * θ) - Complex.sin (2 * π * θ) * Complex.I] := by
    rw [← e1, ← e2]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hD]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U0, U1, R, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma conj_eq (f : Fin d → Fin d) (φ : Fin d → ℝ) :
    Mono id (fun _ => U1) * ((Mono f (fun i => R (φ i))).map (fun x : ℝ => (x : ℂ))) *
        Mono id (fun _ => U0) =
      Mono f (fun i => diagonal (fun c =>
        Complex.exp (2 * π * Complex.I * (((sg c : ℝ) * φ i : ℝ) : ℂ)))) := by
  have := Mono_map Complex.ofRealHom f (fun i => R (φ i))
  rw [show (fun x : ℝ => (x : ℂ)) = ⇑Complex.ofRealHom from rfl, this, Mono_mul, Mono_mul]
  simp only [Function.comp_id, Function.id_comp, id]
  congr 1
  funext i
  rw [← key2]
  rfl

private lemma charpoly_conj' {ι : Type*} [Fintype ι] [DecidableEq ι] (M V W : Matrix ι ι ℂ)
    (h : V * W = 1) : (W * M * V).charpoly = M.charpoly := by
  rw [mul_assoc, charpoly_mul_comm, mul_assoc, h, mul_one]

private def emb (hd : 0 < d) (b : ℕ) : Fin (d / Nat.gcd b d) × Fin (Nat.gcd b d) → Fin d :=
  fun p => ⟨((p.2 : ℕ) + (p.1 : ℕ) * b) % d, Nat.mod_lt _ hd⟩

private lemma emb_inj (hd : 0 < d) (b : ℕ) : Function.Injective (emb hd b) := by
  rintro ⟨t, s⟩ ⟨t', s'⟩ h
  simp only [emb, Fin.mk.injEq] at h
  have hgd := Nat.gcd_dvd_right b d
  have hgb := Nat.gcd_dvd_left b d
  have hg : 0 < Nat.gcd b d := Nat.gcd_pos_of_pos_right _ hd
  have hs : (s : ℕ) = s' := by
    have h1 := congrArg (· % Nat.gcd b d) h
    simp only [Nat.mod_mod_of_dvd _ hgd] at h1
    have z1 : ((t : ℕ) * b) % Nat.gcd b d = 0 :=
      (Nat.dvd_iff_mod_eq_zero ..).1 (Dvd.dvd.mul_left hgb _)
    have z2 : ((t' : ℕ) * b) % Nat.gcd b d = 0 :=
      (Nat.dvd_iff_mod_eq_zero ..).1 (Dvd.dvd.mul_left hgb _)
    rw [Nat.add_mod, z1, Nat.add_mod (s' : ℕ), z2] at h1
    simpa [Nat.mod_eq_of_lt s.2, Nat.mod_eq_of_lt s'.2] using h1
  have hs' : s = s' := Fin.ext hs
  subst hs'
  have h2 : (t : ℕ) * b ≡ (t' : ℕ) * b [MOD d] := Nat.ModEq.add_left_cancel' (s : ℕ) h
  have h3 := Nat.ModEq.cancel_right_div_gcd hd h2
  rw [Nat.gcd_comm] at h3
  have := h3.eq_of_lt_of_lt t.2 t'.2
  rw [Fin.ext this]

private lemma emb_bij (hd : 0 < d) (b : ℕ) : Function.Bijective (emb hd b) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨emb_inj hd b, ?_⟩
  simp [Nat.div_mul_cancel (Nat.gcd_dvd_right b d)]

private lemma hL_pos (hd : 0 < d) (b : ℕ) : 0 < d / Nat.gcd b d :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right b d)) (Nat.gcd_pos_of_pos_right _ hd)

private lemma dvd_Lb (b : ℕ) : d ∣ (d / Nat.gcd b d) * b := by
  have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_right b d)
  have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left b d)
  refine ⟨b / Nat.gcd b d, ?_⟩
  calc d / Nat.gcd b d * b = d / Nat.gcd b d * (b / Nat.gcd b d * Nat.gcd b d) := by rw [h2]
    _ = (d / Nat.gcd b d * Nat.gcd b d) * (b / Nat.gcd b d) := by ring
    _ = d * (b / Nat.gcd b d) := by rw [h1]

private lemma emb_succ (hd : 0 < d) (b : ℕ) (t : Fin (d / Nat.gcd b d)) (s : Fin (Nat.gcd b d)) :
    sh hd b (emb hd b (t, s)) =
      emb hd b (⟨((t : ℕ) + 1) % (d / Nat.gcd b d), Nat.mod_lt _ (hL_pos hd b)⟩, s) := by
  apply Fin.ext
  simp only [sh, emb]
  have e1 := Nat.ModEq.add_right b (Nat.mod_modEq ((s : ℕ) + (t : ℕ) * b) d)
  unfold Nat.ModEq at e1
  rw [e1]
  let L := d / Nat.gcd b d
  obtain ⟨c, hc⟩ := dvd_Lb (d := d) b
  have e2 : (s : ℕ) + (t : ℕ) * b + b =
      ((s : ℕ) + ((t : ℕ) + 1) % L * b) + d * (c * (((t : ℕ) + 1) / L)) := by
    have := Nat.mod_add_div ((t : ℕ) + 1) L
    calc (s : ℕ) + (t : ℕ) * b + b = (s : ℕ) + ((t : ℕ) + 1) * b := by ring
      _ = (s : ℕ) + (((t : ℕ) + 1) % L + L * (((t : ℕ) + 1) / L)) * b := by rw [this]
      _ = ((s : ℕ) + ((t : ℕ) + 1) % L * b) + (L * b) * (((t : ℕ) + 1) / L) := by ring
      _ = _ := by rw [hc]; ring
  rw [e2, Nat.add_mul_mod_self_left]

private noncomputable def eqv (hd : 0 < d) (b : ℕ) :
    Fin (d / Nat.gcd b d) × Fin (Nat.gcd b d) ≃ Fin d :=
  Equiv.ofBijective (emb hd b) (emb_bij hd b)

private noncomputable def ee (hd : 0 < d) (b : ℕ) :
    Fin d × Fin 2 ≃ Fin (d / Nat.gcd b d) × (Fin (Nat.gcd b d) × Fin 2) :=
  ((eqv hd b).symm.prodCongr (Equiv.refl (Fin 2))).trans (Equiv.prodAssoc _ _ _)

private lemma reindex_eq (hd : 0 < d) (b : ℕ) (ew : Fin d → Fin 2 → ℂ) :
    reindex (ee hd b) (ee hd b) (Mono (sh hd b) (fun i => diagonal (ew i))) =
      blockDiagonal (fun sc : Fin (Nat.gcd b d) × Fin 2 =>
        Cyc (fun t : Fin (d / Nat.gcd b d) => ew (emb hd b (t, sc.1)) sc.2)) := by
  ext ⟨t, s, c⟩ ⟨t', s', c'⟩
  have hsymm : ∀ (t : Fin (d / Nat.gcd b d)) s c,
      (ee hd b).symm (t, (s, c)) = (emb hd b (t, s), c) := by
    intro t s c; rfl
  rw [reindex_apply, submatrix_apply, hsymm, hsymm, blockDiagonal_apply]
  simp only [Mono, Cyc, diagonal_apply, emb_succ, (emb_inj hd b).eq_iff, Prod.ext_iff, Fin.ext_iff]
  split_ifs <;> simp_all

private lemma telescope (d b s L : ℕ) (hLb : d ∣ L * b) :
    d * ∑ t ∈ Finset.range L, (((s + t * b) % d + b) / d) = L * b := by
  have key : ∀ t, (s + t * b) % d + b =
      d * (((s + t * b) % d + b) / d) + (s + (t + 1) * b) % d := by
    intro t
    have h1 := Nat.div_add_mod ((s + t * b) % d + b) d
    have h2 : ((s + t * b) % d + b) % d = (s + (t + 1) * b) % d := by
      have := Nat.ModEq.add_right b (Nat.mod_modEq (s + t * b) d)
      unfold Nat.ModEq at this
      rw [this]; congr 1; ring
    rw [h2] at h1
    exact h1.symm
  have hsum := Finset.sum_congr rfl (fun t (_ : t ∈ Finset.range L) => key t)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, smul_eq_mul] at hsum
  have h3 := Finset.sum_range_succ (fun t => (s + t * b) % d) L
  have h4 := Finset.sum_range_succ' (fun t => (s + t * b) % d) L
  have h5 : (s + L * b) % d = (s + 0 * b) % d := by
    obtain ⟨c, hc⟩ := hLb
    rw [hc, zero_mul, add_zero, Nat.add_mul_mod_self_left]
  linarith

private lemma theta_eq (d m n r a b s k : ℕ) (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) :
    theta d m n r a b s k = ((k : ℝ) + ∑ t ∈ Finset.range (d / Nat.gcd b d),
      φ' d m n r a b ((s + t * b) % d)) / (d / Nat.gcd b d : ℕ) := by
  have hT := telescope d b s (d / Nat.gcd b d) (dvd_Lb b)
  have hT' : (d : ℝ) * ∑ t ∈ Finset.range (d / Nat.gcd b d),
      ((((s + t * b) % d + b) / d : ℕ) : ℝ) = ((d / Nat.gcd b d : ℕ) : ℝ) * b := by
    exact_mod_cast hT
  have hL : (0 : ℝ) < ((d / Nat.gcd b d : ℕ) : ℝ) := by exact_mod_cast hL_pos hd b
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold theta φ'
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul,
    ← Finset.mul_sum]
  field_simp
  linear_combination -(m : ℝ) * hT'

theorem solution_main :
    ∀ d m n r a b : ℕ, 0 < d → 0 < m → 0 < n → 0 < r → r ^ d ≡ 1 [MOD m] → a < m → b < n →
      ((A d m r ^ a * B d n ^ b).map (fun x : ℝ => (x : ℂ))).charpoly =
        ∏ s : Fin (Nat.gcd b d), ∏ k : Fin (d / Nat.gcd b d),
          (X - C (Complex.exp (2 * π * Complex.I * theta d m n r a b s k))) *
            (X - C (Complex.exp (-(2 * π * Complex.I * theta d m n r a b s k)))) := by
  intro d m n r a b hd hm hn _ _ _ _
  have hVW : Mono id (fun _ : Fin d => U0) * Mono id (fun _ => U1) = 1 := by
    rw [Mono_mul]; simp only [Function.comp_id, U01]; exact Mono_one
  rw [AB_eq hd, ← charpoly_conj' _ _ _ hVW, conj_eq, ← charpoly_reindex (ee hd b), reindex_eq,
    charpoly_blockDiagonal', Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_two]
  have hc : ∀ c : Fin 2, sg c = 1 ∨ sg c = -1 := by
    intro c; fin_cases c <;> simp [sg]
  have hblk : ∀ c : Fin 2,
      (Cyc (fun t : Fin (d / Nat.gcd b d) => Complex.exp (2 * π * Complex.I *
        (((sg c : ℝ) * φ' d m n r a b (emb hd b (t, s)) : ℝ) : ℂ)))).charpoly =
      ∏ k : Fin (d / Nat.gcd b d), (X - C (Complex.exp (2 * π * Complex.I *
        (((sg c : ℝ) * theta d m n r a b s k : ℝ) : ℂ)))) := by
    intro c
    have := charpoly_Cyc (hL_pos hd b)
      (fun u => (sg c : ℝ) * φ' d m n r a b (((s : ℕ) + u * b) % d)) (sg c) (hc c)
    refine this.trans (Finset.prod_congr rfl fun k _ => ?_)
    congr 4
    rw [theta_eq d m n r a b s k hd hm hn, ← Finset.mul_sum]
    push_cast
    ring
  rw [hblk 0, hblk 1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 4
  · simp [sg]
  · simp [sg]

end Part2

end MO478193Proof

theorem OMA.solution : type_of% @OMA.S_mo_478193.main := MO478193Proof.solution_main
