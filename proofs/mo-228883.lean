import OMAStatements.S_mo_228883

namespace Mo228883Proof

noncomputable section

private def shift {R : Type} [CommRing R] (k : ℤ) (f : ℤ →₀ R) : ℤ →₀ R :=
  Finsupp.mapDomain (· + k) f

private lemma shift_zero {R : Type} [CommRing R] (f : ℤ →₀ R) :
    shift 0 f = f := by
  have h : (fun x : ℤ => x + 0) = id := by ext x; simp
  rw [shift, h, Finsupp.mapDomain_id]

private lemma shift_add_param {R : Type} [CommRing R] (k₁ k₂ : ℤ) (f : ℤ →₀ R) :
    shift (k₁ + k₂) f = shift k₁ (shift k₂ f) := by
  rw [shift, shift, shift, ← Finsupp.mapDomain_comp]
  congr 1
  ext x
  simp only [Function.comp_apply]
  ring

private lemma shift_map_zero {R : Type} [CommRing R] (k : ℤ) :
    shift k (0 : ℤ →₀ R) = 0 := by
  simp [shift]

private lemma shift_add {R : Type} [CommRing R] (k : ℤ) (f g : ℤ →₀ R) :
    shift k (f + g) = shift k f + shift k g := by
  simp [shift, Finsupp.mapDomain_add]

private lemma shift_neg {R : Type} [CommRing R] (k : ℤ) (f : ℤ →₀ R) :
    shift k (-f) = -shift k f := by
  ext x
  have h := congrFun (congrArg DFunLike.coe (shift_add k (-f) f)) x
  rw [neg_add_cancel, shift_map_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma shift_single {R : Type} [CommRing R] (k i : ℤ) (c : R) :
    shift k (Finsupp.single i c) = Finsupp.single (i + k) c := by
  simp [shift]

private lemma shift_apply_add {R : Type} [CommRing R] (k i : ℤ) (f : ℤ →₀ R) :
    shift k f (i + k) = f i :=
  Finsupp.mapDomain_apply (add_left_injective k) f i

private lemma mem_support_shift {R : Type} [CommRing R] {k j : ℤ} {f : ℤ →₀ R}
    (hj : j ∈ (shift k f).support) : ∃ i ∈ f.support, j = i + k := by
  have hm : j ∈ Finset.image (· + k) f.support := Finsupp.mapDomain_support hj
  rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
  exact ⟨i, hi, rfl⟩

private structure W (R : Type) [Zero R] where
  f : ℤ →₀ R
  k : ℤ

private lemma W.ext {R : Type} [Zero R] {p q : W R} (hf : p.f = q.f) (hk : p.k = q.k) :
    p = q := by
  cases p; cases q; cases hf; cases hk; rfl

private lemma W.ext_iff {R : Type} [Zero R] {p q : W R} :
    p = q ↔ p.f = q.f ∧ p.k = q.k := by
  cases p; cases q; simp

private def Wmul {R : Type} [CommRing R] (p q : W R) : W R :=
  ⟨p.f + shift p.k q.f, p.k + q.k⟩

private def Wone {R : Type} [CommRing R] : W R := ⟨0, 0⟩

private def Winv {R : Type} [CommRing R] (p : W R) : W R :=
  ⟨-shift (-p.k) p.f, -p.k⟩

private lemma Wmul_assoc {R : Type} [CommRing R] (p q r : W R) :
    Wmul (Wmul p q) r = Wmul p (Wmul q r) := by
  apply W.ext
  · simp [Wmul, shift_add, shift_add_param, add_assoc]
  · simp [Wmul, add_assoc]

private lemma Wone_mul {R : Type} [CommRing R] (p : W R) :
    Wmul Wone p = p := by
  apply W.ext <;> simp [Wmul, Wone, shift_zero]

private lemma Wmul_one {R : Type} [CommRing R] (p : W R) :
    Wmul p Wone = p := by
  apply W.ext <;> simp [Wmul, Wone, shift_map_zero]

private lemma Winv_mul_cancel {R : Type} [CommRing R] (p : W R) :
    Wmul (Winv p) p = Wone := by
  apply W.ext <;> simp [Wmul, Winv, Wone]

private instance W.instGroup {R : Type} [CommRing R] : Group (W R) where
  mul := Wmul
  one := Wone
  inv := Winv
  mul_assoc := Wmul_assoc
  one_mul := Wone_mul
  mul_one := Wmul_one
  inv_mul_cancel := Winv_mul_cancel

private lemma W.mul_def {R : Type} [CommRing R] (p q : W R) :
    p * q = ⟨p.f + shift p.k q.f, p.k + q.k⟩ := rfl

private lemma W.one_def {R : Type} [CommRing R] : (1 : W R) = ⟨0, 0⟩ := rfl

private lemma W.inv_def {R : Type} [CommRing R] (p : W R) :
    p⁻¹ = ⟨-shift (-p.k) p.f, -p.k⟩ := rfl

private lemma W.pow_fst_zero {R : Type} [CommRing R] (f g : ℤ →₀ R) :
    (⟨f, 0⟩ : W R) * ⟨g, 0⟩ = ⟨f + g, 0⟩ := by
  simp [W.mul_def, shift_zero]

private lemma W.zpow_shift_gen {R : Type} [CommRing R] (k : ℤ) :
    (⟨0, 1⟩ : W R) ^ k = ⟨0, k⟩ := by
  have h1 : ∀ n : ℕ, (⟨0, 1⟩ : W R) ^ n = ⟨0, n⟩ := by
    intro n
    induction n with
    | zero => simp [W.one_def]
    | succ n ih =>
      rw [pow_succ, ih, W.mul_def, shift_map_zero]
      exact W.ext (by simp) (by simp [Nat.cast_succ])
  rcases k with n | n
  · exact h1 n
  · rw [zpow_negSucc, h1 (n + 1), W.inv_def, shift_map_zero, neg_zero]
    rfl

private lemma W.zpow_single_gen {R : Type} [CommRing R] (k c : ℤ) :
    (⟨Finsupp.single k (1 : R), 0⟩ : W R) ^ c = ⟨Finsupp.single k (c : R), 0⟩ := by
  have h1 : ∀ n : ℕ, (⟨Finsupp.single k (1 : R), 0⟩ : W R) ^ n =
      ⟨Finsupp.single k (n : R), 0⟩ := by
    intro n
    induction n with
    | zero => simp [W.one_def]
    | succ n ih =>
      rw [pow_succ, ih, W.pow_fst_zero, ← Finsupp.single_add, Nat.cast_succ]
  rcases c with n | n
  · simpa using h1 n
  · rw [zpow_negSucc, h1 (n + 1), W.inv_def, neg_zero, shift_zero]
    dsimp only
    rw [← Finsupp.single_neg, Int.cast_negSucc]

private lemma W.conj_single {R : Type} [CommRing R] (k : ℤ) :
    (⟨0, 1⟩ : W R) ^ k * ⟨Finsupp.single 0 (1 : R), 0⟩ * ((⟨0, 1⟩ : W R) ^ k)⁻¹ =
      ⟨Finsupp.single k 1, 0⟩ := by
  rw [W.zpow_shift_gen, W.inv_def, W.mul_def, W.mul_def]
  simp [shift_map_zero, shift_single]

private def W.gen {R : Type} [CommRing R] : Fin 2 → W R
  | 0 => ⟨Finsupp.single 0 1, 0⟩
  | 1 => ⟨0, 1⟩

private def W.phi (R : Type) [CommRing R] : FreeGroup (Fin 2) →* W R :=
  FreeGroup.lift W.gen

private lemma W.phi_surjective {R : Type} [CommRing R]
    (hcast : Function.Surjective (Int.cast : ℤ → R)) :
    Function.Surjective (W.phi R) := by
  have in_range_single : ∀ (k : ℤ) (r : R),
      (⟨Finsupp.single k r, 0⟩ : W R) ∈ Set.range (W.phi R) := by
    intro k r
    rcases hcast r with ⟨c, rfl⟩
    have ha : (⟨Finsupp.single 0 (1 : R), 0⟩ : W R) ∈ Set.range (W.phi R) :=
      ⟨FreeGroup.of 0, by simp [W.phi, W.gen]⟩
    have ht : (⟨0, 1⟩ : W R) ∈ Set.range (W.phi R) :=
      ⟨FreeGroup.of 1, by simp [W.phi, W.gen]⟩
    rcases ha with ⟨wa, hwa⟩
    rcases ht with ⟨wt, hwt⟩
    refine ⟨(wt ^ k * wa * (wt ^ k)⁻¹) ^ c, ?_⟩
    simp only [map_zpow, map_mul, map_inv, hwa, hwt, W.conj_single, W.zpow_single_gen]
  have in_range_fst : ∀ f : ℤ →₀ R, (⟨f, 0⟩ : W R) ∈ Set.range (W.phi R) := by
    intro f
    induction f using Finsupp.induction with
    | zero => exact ⟨1, by simp [W.one_def]⟩
    | single_add k r f _ _ ih =>
      rcases in_range_single k r with ⟨w₁, hw₁⟩
      rcases ih with ⟨w₂, hw₂⟩
      refine ⟨w₁ * w₂, ?_⟩
      rw [map_mul, hw₁, hw₂, W.pow_fst_zero]
  intro ⟨f, k⟩
  rcases in_range_fst f with ⟨wf, hwf⟩
  refine ⟨wf * (FreeGroup.of 1) ^ k, ?_⟩
  have ht : W.phi R (FreeGroup.of 1) = ⟨0, 1⟩ := by simp [W.phi, W.gen]
  rw [map_mul, map_zpow, hwf, ht, W.zpow_shift_gen, W.mul_def]
  simp [shift_map_zero]

private lemma W.fg_of_surj {R : Type} [CommRing R]
    (hcast : Function.Surjective (Int.cast : ℤ → R)) : Group.FG (W R) := by
  classical
  refine ⟨⟨Finset.image W.gen Finset.univ, ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  rcases W.phi_surjective hcast x with ⟨w, rfl⟩
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    rw [W.phi, FreeGroup.lift_apply_of]
    exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  | inv_of i hi =>
    rw [map_inv]
    exact Subgroup.inv_mem _ hi
  | mul x y hx hy =>
    rw [map_mul]
    exact Subgroup.mul_mem _ hx hy

private lemma mapRange_shift (k : ℤ) (f : ℤ →₀ ℤ) :
    (shift k f).mapRange (Int.cast : ℤ → ZMod 2) (by simp) =
      shift k (f.mapRange (Int.cast : ℤ → ZMod 2) (by simp)) := by
  ext j
  have hj : j = (j - k) + k := by omega
  rw [hj, Finsupp.mapRange_apply, shift_apply_add, shift_apply_add, Finsupp.mapRange_apply]

private def qHom : W ℤ →* W (ZMod 2) where
  toFun p := ⟨p.f.mapRange Int.cast (by simp), p.k⟩
  map_one' := by simp [W.one_def]
  map_mul' p q :=
    W.ext (by simp [W.mul_def, Finsupp.mapRange_add, mapRange_shift]) rfl

private lemma qHom_apply (p : W ℤ) :
    qHom p = ⟨p.f.mapRange Int.cast (by simp), p.k⟩ := rfl

private lemma qHom_comp_phi : qHom.comp (W.phi ℤ) = W.phi (ZMod 2) := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i <;> simp [W.phi, W.gen, qHom_apply]

private lemma not_surj_ZMod2_to_Z :
    ¬ ∃ f : W (ZMod 2) →* W ℤ, Function.Surjective f := by
  rintro ⟨f, hf⟩
  have h2_zero : ∀ p : W ℤ, p ^ 2 = 1 → p = 1 := by
    rintro ⟨g, k⟩ hp
    rw [sq, W.mul_def, W.one_def, W.ext_iff] at hp
    have hk : k = 0 := by
      have hk2 : k + k = 0 := hp.2
      omega
    subst hk
    rw [shift_zero, ← two_smul ℤ g] at hp
    have hg : g = 0 := by
      ext i
      have hi : (2 : ℤ) * g i = 0 := by
        simpa [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] using DFunLike.congr_fun hp.1 i
      simp only [Finsupp.zero_apply]
      omega
    subst hg
    rfl
  have hf_single : ∀ k : ℤ, f ⟨Finsupp.single k (1 : ZMod 2), 0⟩ = 1 := by
    intro k
    apply h2_zero
    rw [← map_pow, sq, W.pow_fst_zero, ← Finsupp.single_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, Finsupp.single_zero, ← W.one_def, map_one]
  have hf_fst : ∀ g : ℤ →₀ ZMod 2, f ⟨g, 0⟩ = 1 := by
    intro g
    induction g using Finsupp.induction with
    | zero => exact map_one f
    | single_add k r g _ _ ih =>
      have hr : r = 1 ∨ r = 0 := by
        fin_cases r
        · exact Or.inr rfl
        · exact Or.inl rfl
      rcases hr with rfl | rfl
      · have hsplit : (⟨Finsupp.single k (1 : ZMod 2) + g, 0⟩ : W (ZMod 2)) =
            ⟨Finsupp.single k 1, 0⟩ * ⟨g, 0⟩ := (W.pow_fst_zero _ _).symm
        rw [hsplit, map_mul, hf_single, ih, mul_one]
      · simpa using ih
  have hf_eq : ∀ p : W (ZMod 2), f p = f ⟨0, 1⟩ ^ p.k := by
    rintro ⟨g, k⟩
    have hsplit : (⟨g, k⟩ : W (ZMod 2)) = ⟨g, 0⟩ * ⟨0, 1⟩ ^ k := by
      rw [W.zpow_shift_gen, W.mul_def, shift_map_zero, add_zero, zero_add]
    conv_lhs => rw [hsplit]
    rw [map_mul, map_zpow, hf_fst, one_mul]
  have comm : ∀ x y : W ℤ, x * y = y * x := by
    intro x y
    rcases hf x with ⟨px, rfl⟩
    rcases hf y with ⟨py, rfl⟩
    rw [hf_eq px, hf_eq py, ← zpow_add, add_comm px.k py.k, zpow_add]
  have hbad := comm (⟨0, 1⟩ : W ℤ) ⟨Finsupp.single 0 1, 0⟩
  rw [W.mul_def, W.mul_def] at hbad
  dsimp only at hbad
  rw [shift_map_zero, zero_add, add_zero, shift_single, zero_add, W.ext_iff] at hbad
  have h01 := congrFun (congrArg DFunLike.coe hbad.1) 1
  simp at h01

private def beta {R : Type} [CommRing R] (L : ℕ) (f g : ℤ →₀ R) : R :=
  f.sum (fun i a => a * g (i + L))

private lemma beta_zero_left {R : Type} [CommRing R] (L : ℕ) (g : ℤ →₀ R) :
    beta L 0 g = 0 := by
  simp [beta]

private lemma beta_zero_right {R : Type} [CommRing R] (L : ℕ) (f : ℤ →₀ R) :
    beta L f 0 = 0 := by
  simp [beta]

private lemma beta_add_left {R : Type} [CommRing R] (L : ℕ) (f₁ f₂ g : ℤ →₀ R) :
    beta L (f₁ + f₂) g = beta L f₁ g + beta L f₂ g := by
  simp only [beta]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

private lemma beta_add_right {R : Type} [CommRing R] (L : ℕ) (f g₁ g₂ : ℤ →₀ R) :
    beta L f (g₁ + g₂) = beta L f g₁ + beta L f g₂ := by
  simp only [beta, Finsupp.sum, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma beta_neg_left {R : Type} [CommRing R] (L : ℕ) (f g : ℤ →₀ R) :
    beta L (-f) g = -beta L f g := by
  have h := beta_add_left L (-f) f g
  rw [neg_add_cancel, beta_zero_left] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma beta_shift {R : Type} [CommRing R] (L : ℕ) (k : ℤ) (f g : ℤ →₀ R) :
    beta L (shift k f) (shift k g) = beta L f g := by
  simp only [beta, shift]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finsupp.sum_congr ?_
  intro i _
  rw [add_right_comm i k (L : ℤ), Finsupp.mapDomain_apply (add_left_injective k)]

private lemma beta_eq_zero_of_bound {R : Type} [CommRing R] {L B₁ B₂ : ℕ}
    {f g : ℤ →₀ R} (hf : ∀ i ∈ f.support, i.natAbs ≤ B₁)
    (hg : ∀ j ∈ g.support, j.natAbs ≤ B₂) (hL : B₁ + B₂ < L) :
    beta L f g = 0 := by
  simp only [beta, Finsupp.sum]
  refine Finset.sum_eq_zero ?_
  intro i hi
  by_cases hgi : i + (L : ℤ) ∈ g.support
  · have h1 := hf i hi
    have h2 := hg (i + L) hgi
    omega
  · simp [Finsupp.notMem_support_iff.mp hgi]

private lemma beta_single_single {R : Type} [CommRing R] {L : ℕ} (hL : 0 < L) :
    beta L (Finsupp.single (L : ℤ) (1 : R)) (Finsupp.single 0 1) = 0 ∧
    beta L (Finsupp.single (0 : ℤ) (1 : R)) (Finsupp.single (L : ℤ) 1) = 1 := by
  constructor
  · rw [beta, Finsupp.sum_single_index (by simp), one_mul, Finsupp.single_apply,
      if_neg (by omega)]
  · simp [beta]

private structure E (_L : ℕ) (R : Type) [Zero R] where
  f : ℤ →₀ R
  z : R
  k : ℤ

private lemma E.ext {L : ℕ} {R : Type} [Zero R] {p q : E L R}
    (hf : p.f = q.f) (hz : p.z = q.z) (hk : p.k = q.k) : p = q := by
  cases p; cases q; cases hf; cases hz; cases hk; rfl

private def Emul {L : ℕ} {R : Type} [CommRing R] (p q : E L R) : E L R :=
  ⟨p.f + shift p.k q.f, p.z + q.z + beta L p.f (shift p.k q.f), p.k + q.k⟩

private def Einv {L : ℕ} {R : Type} [CommRing R] (p : E L R) : E L R :=
  ⟨-shift (-p.k) p.f, -p.z + beta L p.f p.f, -p.k⟩

private def Eone {L : ℕ} {R : Type} [CommRing R] : E L R := ⟨0, 0, 0⟩

private lemma Emul_assoc {L : ℕ} {R : Type} [CommRing R] (p q r : E L R) :
    Emul (Emul p q) r = Emul p (Emul q r) := by
  apply E.ext
  · simp [Emul, shift_add, shift_add_param, add_assoc]
  · simp only [Emul, beta_add_left, beta_add_right, shift_add, ← shift_add_param]
    rw [shift_add_param, beta_shift L p.k q.f (shift q.k r.f)]
    ring
  · simp [Emul, add_assoc]

private lemma Eone_mul {L : ℕ} {R : Type} [CommRing R] (p : E L R) :
    Emul Eone p = p := by
  apply E.ext <;> simp [Emul, Eone, shift_zero, beta_zero_left]

private lemma Emul_one {L : ℕ} {R : Type} [CommRing R] (p : E L R) :
    Emul p Eone = p := by
  apply E.ext <;> simp [Emul, Eone, shift_map_zero, beta_zero_right]

private lemma Einv_mul_cancel {L : ℕ} {R : Type} [CommRing R] (p : E L R) :
    Emul (Einv p) p = Eone := by
  apply E.ext
  · simp [Emul, Einv, Eone]
  · simp [Emul, Einv, Eone, beta_neg_left, beta_shift]
  · simp [Emul, Einv, Eone]

private instance E.instGroup {L : ℕ} {R : Type} [CommRing R] : Group (E L R) where
  mul := Emul
  one := Eone
  inv := Einv
  mul_assoc := Emul_assoc
  one_mul := Eone_mul
  mul_one := Emul_one
  inv_mul_cancel := Einv_mul_cancel

private lemma E.mul_def {L : ℕ} {R : Type} [CommRing R] (p q : E L R) :
    p * q = ⟨p.f + shift p.k q.f, p.z + q.z + beta L p.f (shift p.k q.f), p.k + q.k⟩ :=
  rfl

private lemma E.one_def {L : ℕ} {R : Type} [CommRing R] : (1 : E L R) = ⟨0, 0, 0⟩ := rfl

private lemma E.inv_def {L : ℕ} {R : Type} [CommRing R] (p : E L R) :
    p⁻¹ = ⟨-shift (-p.k) p.f, -p.z + beta L p.f p.f, -p.k⟩ := rfl

private def piHom {L : ℕ} {R : Type} [CommRing R] : E L R →* W R where
  toFun p := ⟨p.f, p.k⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private def liftPhi {m L : ℕ} {R : Type} [CommRing R]
    (φ : FreeGroup (Fin m) →* W R) : FreeGroup (Fin m) →* E L R :=
  FreeGroup.lift (fun i => ⟨(φ (.of i)).f, 0, (φ (.of i)).k⟩)

private lemma pi_comp_liftPhi {m L : ℕ} {R : Type} [CommRing R]
    (φ : FreeGroup (Fin m) →* W R) : piHom.comp (liftPhi (L := L) φ) = φ := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  simp [liftPhi, piHom]
  exact W.ext rfl rfl

private lemma liftPhi_f {m L : ℕ} {R : Type} [CommRing R]
    (φ : FreeGroup (Fin m) →* W R) (w : FreeGroup (Fin m)) :
    (liftPhi (L := L) φ w).f = (φ w).f :=
  congrArg W.f (DFunLike.congr_fun (pi_comp_liftPhi φ) w)

private lemma liftPhi_k {m L : ℕ} {R : Type} [CommRing R]
    (φ : FreeGroup (Fin m) →* W R) (w : FreeGroup (Fin m)) :
    (liftPhi (L := L) φ w).k = (φ w).k :=
  congrArg W.k (DFunLike.congr_fun (pi_comp_liftPhi φ) w)

private lemma exists_bound_z_zero {m : ℕ} {R : Type} [CommRing R]
    (φ : FreeGroup (Fin m) →* W R) (w : FreeGroup (Fin m)) :
    ∃ B : ℕ, (∀ i ∈ (φ w).f.support, i.natAbs ≤ B) ∧
      ∀ L : ℕ, B < L → (liftPhi (L := L) φ w).z = 0 := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    refine ⟨0, ?_, ?_⟩
    · simp [map_one, W.one_def]
    · intro L _
      simp [map_one, E.one_def]
  | of j =>
    refine ⟨(φ (.of j)).f.support.sup Int.natAbs, ?_, ?_⟩
    · intro i hi
      exact Finset.le_sup hi
    · intro L _
      simp [liftPhi]
  | inv_of j _ =>
    set p := φ (.of j)
    set B0 := p.f.support.sup Int.natAbs
    refine ⟨2 * B0 + p.k.natAbs, ?_, ?_⟩
    · intro i hi
      rw [map_inv, W.inv_def] at hi
      have hi' : i ∈ (shift (-p.k) p.f).support := by simpa using hi
      rcases mem_support_shift hi' with ⟨u, hu, rfl⟩
      have huB : u.natAbs ≤ B0 := Finset.le_sup hu
      omega
    · intro L hL
      rw [map_inv, E.inv_def]
      have hz : (liftPhi (L := L) φ (.of j)).z = 0 := by simp [liftPhi]
      rw [liftPhi_f, hz, neg_zero, zero_add]
      refine beta_eq_zero_of_bound (B₁ := B0) (B₂ := B0) ?_ ?_ (by omega) <;>
        exact fun i hi => Finset.le_sup hi
  | mul x y hx hy =>
    rcases hx with ⟨Bx, hxs, hxz⟩
    rcases hy with ⟨By, hys, hyz⟩
    refine ⟨Bx + By + (φ x).k.natAbs, ?_, ?_⟩
    · intro i hi
      rw [map_mul, W.mul_def] at hi
      have hadd := Finsupp.support_add hi
      rcases Finset.mem_union.mp hadd with h1 | h2
      · have := hxs i h1
        omega
      · rcases mem_support_shift h2 with ⟨u, hu, rfl⟩
        have := hys u hu
        omega
    · intro L hL
      rw [map_mul, E.mul_def, hxz L (by omega), hyz L (by omega), zero_add, zero_add,
        liftPhi_f, liftPhi_f, liftPhi_k]
      refine beta_eq_zero_of_bound (B₁ := Bx) (B₂ := By + (φ x).k.natAbs) hxs ?_ (by omega)
      intro j hj
      rcases mem_support_shift hj with ⟨u, hu, rfl⟩
      have := hys u hu
      omega

private lemma not_finitely_presented {R : Type} [CommRing R] [Nontrivial R] :
    ¬ Group.IsFinitelyPresented (W R) := by
  intro hg
  rcases hg.out with ⟨m, φ, hφ, s, hs, hsφ⟩
  have hfin : ∀ t : Finset (FreeGroup (Fin m)),
      ∃ L0 : ℕ, ∀ r ∈ t, ∀ L : ℕ, L0 < L → (liftPhi (L := L) φ r).z = 0 := by
    intro t
    induction t using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a t _ ih =>
      rcases ih with ⟨L1, hL1⟩
      rcases exists_bound_z_zero φ a with ⟨Ba, _, ha⟩
      refine ⟨max L1 Ba, ?_⟩
      intro r hr L hL
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ha L (by omega)
      · exact hL1 r hr L (by omega)
  rcases hfin hs.toFinset with ⟨L0, hL0⟩
  set L := L0 + 1
  have hL_pos : 0 < L := by omega
  have hs_ker : s ⊆ (liftPhi (L := L) φ).ker := by
    intro r hr
    have hmem : r ∈ hs.toFinset := hs.mem_toFinset.mpr hr
    have hz : (liftPhi (L := L) φ r).z = 0 := hL0 r hmem L (by omega)
    have hrker : φ r = 1 := by
      rw [← MonoidHom.mem_ker, ← hsφ]
      exact Subgroup.subset_normalClosure hr
    have hpi : piHom (liftPhi (L := L) φ r) = 1 := by
      have := DFunLike.congr_fun (pi_comp_liftPhi (L := L) φ) r
      simpa using this.trans hrker
    have hf1 : (liftPhi (L := L) φ r).f = 0 := congrArg W.f hpi
    have hk1 : (liftPhi (L := L) φ r).k = 0 := congrArg W.k hpi
    change liftPhi (L := L) φ r = ⟨0, 0, 0⟩
    exact E.ext hf1 hz hk1
  have hker_le : φ.ker ≤ (liftPhi (L := L) φ).ker := by
    rw [← hsφ]
    exact Subgroup.normalClosure_le_normal hs_ker
  rcases hφ ⟨Finsupp.single 0 (1 : R), 0⟩ with ⟨wa, hwa⟩
  rcases hφ ⟨0, 1⟩ with ⟨wt, hwt⟩
  set wb := wt ^ (L : ℤ) * wa * (wt ^ (L : ℤ))⁻¹
  have hwb : φ wb = ⟨Finsupp.single (L : ℤ) 1, 0⟩ := by
    simp only [wb, map_mul, map_inv, map_zpow, hwa, hwt, W.conj_single]
  have hcomm_ker : (wb * wa) * (wa * wb)⁻¹ ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul φ wb wa, map_mul φ wa wb, hwb, hwa,
      W.pow_fst_zero, W.pow_fst_zero, add_comm (Finsupp.single (L : ℤ) (1 : R)) _, mul_inv_cancel]
  have hcomm_lift : liftPhi (L := L) φ (wb * wa) * (liftPhi (L := L) φ (wa * wb))⁻¹ = 1 := by
    rw [← map_inv, ← map_mul]
    exact hker_le hcomm_ker
  have heq : liftPhi (L := L) φ wb * liftPhi (L := L) φ wa =
      liftPhi (L := L) φ wa * liftPhi (L := L) φ wb := by
    rw [← map_mul, ← map_mul]
    exact mul_inv_eq_one.mp hcomm_lift
  have hzf := congrArg E.z heq
  simp only [E.mul_def, liftPhi_f, liftPhi_k, hwb, hwa, shift_zero] at hzf
  rcases beta_single_single (R := R) hL_pos with ⟨h0, h1⟩
  rw [h0, h1, add_zero, add_comm (liftPhi (L := L) φ wb).z _] at hzf
  have hone_zero : (0 : R) = 1 := by simp at hzf
  exact zero_ne_one hone_zero

end

end Mo228883Proof

theorem OMA.solution : type_of% @OMA.S_mo_228883.main := by
  refine ⟨Mo228883Proof.W ℤ, Mo228883Proof.W (ZMod 2), inferInstance, inferInstance,
    Mo228883Proof.W.fg_of_surj (fun z => ⟨z, rfl⟩),
    Mo228883Proof.W.fg_of_surj ZMod.intCast_surjective,
    Mo228883Proof.not_finitely_presented,
    Mo228883Proof.not_finitely_presented,
    ⟨2, Mo228883Proof.W.phi ℤ, Mo228883Proof.W.phi_surjective (fun z => ⟨z, rfl⟩), ?_⟩,
    ⟨fun e => Mo228883Proof.not_surj_ZMod2_to_Z ⟨e.symm.toMonoidHom, e.symm.surjective⟩⟩,
    Mo228883Proof.not_surj_ZMod2_to_Z⟩
  intro S hS
  refine ⟨Mo228883Proof.W.phi (ZMod 2),
    Mo228883Proof.W.phi_surjective ZMod.intCast_surjective, ?_⟩
  intro r hr
  have hrker : r ∈ (Mo228883Proof.W.phi ℤ).ker := hS hr
  simp only [SetLike.mem_coe, MonoidHom.mem_ker] at hrker ⊢
  rw [← Mo228883Proof.qHom_comp_phi, MonoidHom.comp_apply, hrker, map_one]
