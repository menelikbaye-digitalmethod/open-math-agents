import OMAStatements.S_mo_350434
import Mathlib

namespace OMA.P350434

open CategoryTheory OMA.S_mo_350434

variable {k : Type} [Field k] {C D : ChainComplex (ModuleCat k) ℤ}

lemma mem_Z_of (Φ : Filtration C) (r p n m q : ℤ) (x : C.X n) (hm : m = n - 1) (hq : q = p - r)
    (h1 : x ∈ Φ.F p n) (h2 : (C.d n m).hom x ∈ Φ.F q m) : x ∈ Z Φ r p n := by
  subst hm hq; exact ⟨h1, h2⟩

/-- A filtered chain map sends `Z_r^p` into `Z_r^p`. -/
lemma map_Z {Φ : Filtration C} {Ψ : Filtration D} {f : C ⟶ D} (hf : FiltHom Φ Ψ f)
    (r p n : ℤ) (x : C.X n) (hx : x ∈ Z Φ r p n) : (f.f n).hom x ∈ Z Ψ r p n := by
  refine ⟨hf p n x hx.1, ?_⟩
  have h2 : (C.d n (n - 1)).hom x ∈ Φ.F (p - r) (n - 1) := hx.2
  have h3 := hf (p - r) (n - 1) _ h2
  have h4 : (D.d n (n - 1)).hom ((f.f n).hom x) = (f.f (n - 1)).hom ((C.d n (n - 1)).hom x) :=
    congrArg (fun φ => φ.hom x) (f.comm n (n - 1))
  show (D.d n (n - 1)).hom ((f.f n).hom x) ∈ Ψ.F (p - r) (n - 1)
  rw [h4]; exact h3

lemma map_B {Φ : Filtration C} {Ψ : Filtration D} {f : C ⟶ D} (hf : FiltHom Φ Ψ f)
    (r p n : ℤ) (x : C.X n) (hx : x ∈ B Φ r p n) : (f.f n).hom x ∈ B Ψ r p n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, hc, rfl⟩ := hb
  rw [map_add]
  refine Submodule.add_mem_sup (map_Z hf _ _ _ a ha) ?_
  refine ⟨(f.f (n + 1)).hom c, map_Z hf _ _ _ c hc, ?_⟩
  exact congrArg (fun φ => φ.hom c) (f.comm (n + 1) n)

lemma htpy_mem_B {Φ : Filtration C} {φ ψ : C ⟶ C} (h : Homotopy φ ψ) (hh : FiltHtpy Φ Φ h)
    (r p n : ℤ) (hr : 1 ≤ r) (x : C.X n) (hx : x ∈ Z Φ r p n) :
    (φ.f n).hom x - (ψ.f n).hom x ∈ B Φ r p n := by
  have hc := h.comm n
  rw [dNext_eq h.hom (show (ComplexShape.down ℤ).Rel n (n - 1) by simp),
      prevD_eq h.hom (show (ComplexShape.down ℤ).Rel (n + 1) n by simp)] at hc
  have hc' : (φ.f n).hom x - (ψ.f n).hom x = (h.hom (n - 1) n).hom ((C.d n (n - 1)).hom x)
      + (C.d (n + 1) n).hom ((h.hom n (n + 1)).hom x) := by
    have := congrArg (fun t => t.hom x) hc
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
      LinearMap.comp_apply] at this
    rw [this]; abel
  rw [hc']
  refine Submodule.add_mem_sup ?_ (Submodule.mem_map_of_mem ?_)
  · have h1 := hh (p - r) (n - 1) n _ hx.2
    exact mem_Z_of Φ (r - 1) (p - 1) n (n - 1) (p - r) _ rfl (by ring)
      (Φ.mono (p - r) (p - 1) n (by omega) h1) (Φ.d_mem _ _ _ _ h1)
  · have h1 := hh p n (n + 1) _ hx.1
    exact mem_Z_of Φ (r - 1) (p + r - 1) (n + 1) n p _ (by ring) (by ring)
      (Φ.mono p (p + r - 1) (n + 1) (by omega) h1) (Φ.d_mem _ _ _ _ h1)

/-- The map induced on the page `E_r^p` by a filtered chain map. -/
noncomputable def Emap {Φ : Filtration C} {Ψ : Filtration D} {f : C ⟶ D} (hf : FiltHom Φ Ψ f)
    (r p n : ℤ) :
    (Z Φ r p n ⧸ (B Φ r p n).comap (Z Φ r p n).subtype) →ₗ[k]
      (Z Ψ r p n ⧸ (B Ψ r p n).comap (Z Ψ r p n).subtype) :=
  Submodule.mapQ _ _ ((f.f n).hom.restrict (map_Z hf r p n)) (by
    intro x hx
    exact map_B hf r p n x.1 hx)

lemma Emap_comp_id {Φ : Filtration C} {Ψ : Filtration D} {f : C ⟶ D} {g : D ⟶ C}
    (hf : FiltHom Φ Ψ f) (hg : FiltHom Ψ Φ g) (h : Homotopy (f ≫ g) (𝟙 C))
    (hh : FiltHtpy Φ Φ h) (r p n : ℤ) (hr : 1 ≤ r)
    (y : Z Φ r p n ⧸ (B Φ r p n).comap (Z Φ r p n).subtype) :
    Emap hg r p n (Emap hf r p n y) = y := by
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    change (Submodule.Quotient.mk (⟨(g.f n).hom ((f.f n).hom x.1),
      map_Z hg r p n _ (map_Z hf r p n x.1 x.2)⟩ : Z Φ r p n) :
        Z Φ r p n ⧸ (B Φ r p n).comap (Z Φ r p n).subtype) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    have := htpy_mem_B h hh r p n hr x.1 x.2
    show (g.f n).hom ((f.f n).hom x.1) - x.1 ∈ B Φ r p n
    simpa using this

/-- Invariance: the dimensions of the pages from `E_1` on agree for filtered homotopy
equivalent complexes. -/
lemma invariance {Φ : Filtration C} {Ψ : Filtration D} (h : FiltHomotopyEquivalent Φ Ψ)
    (r p n : ℤ) (hr : 1 ≤ r) : pageDim Φ r p n = pageDim Ψ r p n := by
  obtain ⟨e, hf, hg, h1, h2⟩ := h
  exact LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap (Emap hf r p n) (Emap hg r p n)
    (LinearMap.ext (Emap_comp_id hg hf e.homotopyInvHomId h2 r p n hr))
    (LinearMap.ext (Emap_comp_id hf hg e.homotopyHomInvId h1 r p n hr)))

abbrev ap (f : C ⟶ D) (n : ℤ) : C.X n →ₗ[k] D.X n := (f.f n).hom
abbrev dd (C : ChainComplex (ModuleCat k) ℤ) (i j : ℤ) : C.X i →ₗ[k] C.X j := (C.d i j).hom

lemma dd_dd (i j l : ℤ) (v : C.X i) : dd C j l (dd C i j v) = 0 := by
  exact congrArg (fun φ => φ.hom v) (C.d_comp_d i j l)

lemma ap_dd (f : C ⟶ D) (i j : ℤ) (v : C.X i) : ap f j (dd C i j v) = dd D i j (ap f i v) :=
  (congrArg (fun φ => φ.hom v) (f.comm i j)).symm

lemma ap_sub (f g : C ⟶ D) (n : ℤ) (v : C.X n) : ap (f - g) n v = ap f n v - ap g n v := by
  simp [ap]

lemma ap_add (f g : C ⟶ D) (n : ℤ) (v : C.X n) : ap (f + g) n v = ap f n v + ap g n v := by
  simp [ap]

lemma mem_Z' (Φ : Filtration C) (s q n m : ℤ) (hm : m + 1 = n) (x : C.X n) :
    x ∈ Z Φ s q n ↔ x ∈ Φ.F q n ∧ dd C n m x ∈ Φ.F (q - s) m := by
  obtain rfl : m = n - 1 := by omega
  exact Iff.rfl

noncomputable def sgl (i j : ℤ) (μ : C.X i →ₗ[k] k) (w : D.X j) (a b : ℤ) :
    C.X a →ₗ[k] D.X b :=
  if h : i = a ∧ j = b then (by obtain ⟨rfl, rfl⟩ := h; exact μ.smulRight w) else 0

lemma sgl_same (i j : ℤ) (μ : C.X i →ₗ[k] k) (w : D.X j) (v : C.X i) :
    sgl i j μ w i j v = μ v • w := by
  unfold sgl; rw [dif_pos ⟨rfl, rfl⟩]; rfl

lemma sgl_ne (i j : ℤ) (μ : C.X i →ₗ[k] k) (w : D.X j) (a b : ℤ) (h : ¬ (i = a ∧ j = b))
    (v : C.X a) : sgl i j μ w a b v = 0 := by
  unfold sgl; rw [dif_neg h]; rfl

noncomputable def barF (j : ℤ) (nu : C.X (j + 1) →ₗ[k] k) (lam : C.X j →ₗ[k] k)
    (x : D.X (j + 1)) (y : D.X j) (n : ℤ) : C.X n →ₗ[k] D.X n :=
  sgl (j + 1) (j + 1) nu x n n + sgl j j lam y n n

lemma barF_x (j : ℤ) (nu : C.X (j + 1) →ₗ[k] k) (lam : C.X j →ₗ[k] k)
    (x : D.X (j + 1)) (y : D.X j) (v : C.X (j + 1)) :
    barF j nu lam x y (j + 1) v = nu v • x := by
  unfold barF
  rw [LinearMap.add_apply, sgl_same, sgl_ne _ _ _ _ _ _ (by omega), add_zero]

lemma barF_y (j : ℤ) (nu : C.X (j + 1) →ₗ[k] k) (lam : C.X j →ₗ[k] k)
    (x : D.X (j + 1)) (y : D.X j) (v : C.X j) :
    barF j nu lam x y j v = lam v • y := by
  unfold barF
  rw [LinearMap.add_apply, sgl_same, sgl_ne _ _ _ _ _ _ (by omega), zero_add]

lemma barF_else (j : ℤ) (nu : C.X (j + 1) →ₗ[k] k) (lam : C.X j →ₗ[k] k)
    (x : D.X (j + 1)) (y : D.X j) (n : ℤ) (h1 : n ≠ j) (h2 : n ≠ j + 1) (v : C.X n) :
    barF j nu lam x y n v = 0 := by
  unfold barF
  rw [LinearMap.add_apply, sgl_ne _ _ _ _ _ _ (by omega), sgl_ne _ _ _ _ _ _ (by omega), add_zero]

noncomputable def barMap (j : ℤ) (nu : C.X (j + 1) →ₗ[k] k) (lam : C.X j →ₗ[k] k)
    (x : D.X (j + 1)) (y : D.X j)
    (h1 : ∀ w : C.X (j + 1 + 1), nu (dd C (j + 1 + 1) (j + 1) w) = 0)
    (h2 : ∀ v : C.X (j + 1), nu v • dd D (j + 1) j x = lam (dd C (j + 1) j v) • y)
    (h3 : ∀ l, dd D j l y = 0) : C ⟶ D where
  f n := ModuleCat.ofHom (barF j nu lam x y n)
  comm' a b hab := by
    have hb : b + 1 = a := hab
    subst hb
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    show dd D (b + 1) b (barF j nu lam x y (b + 1) v) = barF j nu lam x y b (dd C (b + 1) b v)
    rcases eq_or_ne b j with rfl | hbj
    · rw [barF_x, barF_y, map_smul]; exact h2 v
    · rcases eq_or_ne b (j + 1) with rfl | hbj1
      · rw [barF_x, barF_else _ _ _ _ _ _ (by omega) (by omega), h1, zero_smul, map_zero]
      · rcases eq_or_ne (b + 1) j with rfl | hbj2
        · rw [barF_y, barF_else _ _ _ _ _ _ (by omega) (by omega), map_smul, h3, smul_zero]
        · rw [barF_else _ _ _ _ _ _ hbj2 (by omega), barF_else _ _ _ _ _ _ hbj hbj1, map_zero]

def cc (k : Type) [Field k] (t : Bool) : k := if t then 1 else 0

/-- A bar inside the image of the idempotent `e`: `x` in degree `j+1`, filtration `a`; `y` in
degree `j`, filtration `b`; `d x = c y` with `c = 1` (a pair) or `c = 0`, `y = 0` (a cycle). -/
structure Bar (Φ : Filtration C) (e : C ⟶ C) (j a b : ℤ) (t : Bool) where
  x : C.X (j + 1)
  y : C.X j
  nu : C.X (j + 1) →ₗ[k] k
  lam : C.X j →ₗ[k] k
  nu_d : ∀ w : C.X (j + 1 + 1), nu (dd C (j + 1 + 1) (j + 1) w) = 0
  lam_d : ∀ v : C.X (j + 1), lam (dd C (j + 1) j v) = cc k t * nu v
  dx : dd C (j + 1) j x = cc k t • y
  dy : ∀ l, dd C j l y = 0
  nu_x : nu x = 1
  lam_y : lam y = cc k t
  cy : cc k t • y = y
  fx : x ∈ Φ.F a (j + 1)
  fnu : ∀ v ∈ Φ.F (a - 1) (j + 1), nu v = 0
  fy : y ∈ Φ.F b j
  flam : ∀ v ∈ Φ.F (b - 1) j, lam v = 0
  ex : ap e (j + 1) x = x
  ey : ap e j y = y
  nu_e : ∀ v, nu (ap e (j + 1) v) = nu v
  lam_e : ∀ v, lam (ap e j v) = lam v

section bars

variable {Φ : Filtration C} {Ψ : Filtration D} {e : C ⟶ C} {e' : D ⟶ D} {j a b : ℤ} {t : Bool}

noncomputable def Bar.tr (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) : C ⟶ D :=
  barMap j B.nu B.lam B'.x B'.y B.nu_d
    (fun v => by rw [B'.dx, B.lam_d, smul_smul, mul_comm]) B'.dy

lemma Bar.tr_x (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) (v : C.X (j + 1)) :
    ap (B.tr B') (j + 1) v = B.nu v • B'.x := barF_x _ _ _ _ _ v

lemma Bar.tr_y (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) (v : C.X j) :
    ap (B.tr B') j v = B.lam v • B'.y := barF_y _ _ _ _ _ v

lemma Bar.tr_else (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) (n : ℤ) (h1 : n ≠ j)
    (h2 : n ≠ j + 1) (v : C.X n) : ap (B.tr B') n v = 0 := barF_else _ _ _ _ _ n h1 h2 v

lemma Bar.tr_filt (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) : FiltHom Φ Ψ (B.tr B') := by
  intro p n v hv
  by_cases h1 : n = j + 1
  · subst h1
    show ap (B.tr B') (j + 1) v ∈ _
    rw [B.tr_x B']
    by_cases hp : a ≤ p
    · exact Submodule.smul_mem _ _ (Ψ.mono a p _ hp B'.fx)
    · rw [B.fnu v (Φ.mono p (a - 1) _ (by omega) hv), zero_smul]; exact zero_mem _
  · by_cases h2 : n = j
    · subst h2
      show ap (B.tr B') n v ∈ _
      rw [B.tr_y B']
      by_cases hp : b ≤ p
      · exact Submodule.smul_mem _ _ (Ψ.mono b p _ hp B'.fy)
      · rw [B.flam v (Φ.mono p (b - 1) _ (by omega) hv), zero_smul]; exact zero_mem _
    · show ap (B.tr B') n v ∈ _
      rw [B.tr_else B' n h2 h1]; exact zero_mem _

lemma Bar.tr_comp (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) (n : ℤ) (v : C.X n) :
    ap (B'.tr B) n (ap (B.tr B') n v) = ap (B.tr B) n v := by
  by_cases h1 : n = j + 1
  · subst h1
    rw [B.tr_x B', B.tr_x B, B'.tr_x B, map_smul, B'.nu_x, smul_eq_mul, mul_one]
  · by_cases h2 : n = j
    · subst h2
      rw [B.tr_y B', B.tr_y B, B'.tr_y B, map_smul, B'.lam_y, smul_eq_mul, mul_smul, B.cy]
    · rw [B.tr_else B' n h2 h1, B.tr_else B n h2 h1, map_zero]

lemma Bar.tr_e_right (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) (n : ℤ) (v : C.X n) :
    ap (B.tr B') n (ap e n v) = ap (B.tr B') n v := by
  by_cases h1 : n = j + 1
  · subst h1
    rw [B.tr_x B', B.tr_x B', B.nu_e]
  · by_cases h2 : n = j
    · subst h2
      rw [B.tr_y B', B.tr_y B', B.lam_e]
    · rw [B.tr_else B' n h2 h1, B.tr_else B' n h2 h1]

lemma Bar.tr_e_left (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) (n : ℤ) (v : C.X n) :
    ap e' n (ap (B.tr B') n v) = ap (B.tr B') n v := by
  by_cases h1 : n = j + 1
  · subst h1
    rw [B.tr_x B', map_smul, B'.ex]
  · by_cases h2 : n = j
    · subst h2
      rw [B.tr_y B', map_smul, B'.ey]
    · rw [B.tr_else B' n h2 h1, map_zero]

end bars

lemma finrank_map_split {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (S : Submodule k V) (E E1 P : V →ₗ[k] V)
    (hE : ∀ v, E v = E1 v + P v) (hS1 : ∀ v ∈ S, E1 v ∈ S) (hSP : ∀ v ∈ S, P v ∈ S)
    (hEE1 : ∀ v, E (E1 v) = E1 v) (hEP : ∀ v, E (P v) = P v)
    (h11 : ∀ v, E1 (E1 v) = E1 v) (h1P : ∀ v, E1 (P v) = 0) :
    Module.finrank k (S.map E) = Module.finrank k (S.map E1) + Module.finrank k (S.map P) := by
  have hsup : S.map E1 ⊔ S.map P = S.map E := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩; exact ⟨E1 v, hS1 v hv, hEE1 v⟩
      · rintro _ ⟨v, hv, rfl⟩; exact ⟨P v, hSP v hv, hEP v⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [hE v]
      exact Submodule.add_mem_sup ⟨v, hv, rfl⟩ ⟨v, hv, rfl⟩
  have hinf : S.map E1 ⊓ S.map P = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨⟨v, hv, rfl⟩, ⟨v', hv', h⟩⟩
    have h0 : E1 v = 0 := by rw [← h11 v, ← h, h1P]
    rw [h0]; exact zero_mem _
  have := Submodule.finrank_sup_add_finrank_inf_eq (S.map E1) (S.map P)
  rw [hsup, hinf, finrank_bot, add_zero] at this
  exact this

lemma finrank_map_rank1_pos {V : Type*} [AddCommGroup V] [Module k V]
    (S : Submodule k V) (μ : V →ₗ[k] k) (w : V) (h1 : μ w = 1) (h : w ∈ S) :
    Module.finrank k (S.map (μ.smulRight w)) = 1 := by
  have hw : w ≠ 0 := by rintro rfl; simp at h1
  have : S.map (μ.smulRight w) = Submodule.span k {w} := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨w, h, by simp [h1]⟩
  rw [this, finrank_span_singleton hw]

lemma finrank_map_rank1_neg {V : Type*} [AddCommGroup V] [Module k V]
    (S : Submodule k V) (μ : V →ₗ[k] k) (w : V) (h2 : ∀ v ∈ S, μ v • w ∈ S) (h : w ∉ S) :
    Module.finrank k (S.map (μ.smulRight w)) = 0 := by
  have : S.map (μ.smulRight w) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨v, hv, rfl⟩
    by_cases hv0 : μ v = 0
    · simp [hv0]
    · exfalso; apply h
      have := S.smul_mem (μ v)⁻¹ (h2 v hv)
      rwa [smul_smul, inv_mul_cancel₀ hv0, one_smul] at this
  rw [this, finrank_bot]

noncomputable def zr (Φ : Filtration C) (e : C ⟶ C) (s q n : ℤ) : ℕ :=
  Module.finrank k ((Z Φ s q n).map (ap e n))

def zeta (j a b : ℤ) (t : Bool) (s q n : ℤ) : ℕ :=
  (if n = j + 1 ∧ a ≤ q ∧ (t = false ∨ b ≤ q - s) then 1 else 0) +
    (if n = j ∧ t = true ∧ b ≤ q then 1 else 0)

def Idem (Φ : Filtration C) (e : C ⟶ C) : Prop :=
  FiltHom Φ Φ e ∧ ∀ n (v : C.X n), ap e n (ap e n v) = ap e n v

section bars2

variable {Φ : Filtration C} {e : C ⟶ C} {j a b : ℤ} {t : Bool}

lemma Bar.x_mem (B : Bar Φ e j a b t) (q : ℤ) : B.x ∈ Φ.F q (j + 1) ↔ a ≤ q := by
  constructor
  · intro h; by_contra hq
    have := B.fnu _ (Φ.mono q (a - 1) _ (by omega) h)
    rw [B.nu_x] at this; exact one_ne_zero this
  · intro h; exact Φ.mono a q _ h B.fx

lemma Bar.y_mem (B : Bar Φ e j a b t) (ht : t = true) (q : ℤ) : B.y ∈ Φ.F q j ↔ b ≤ q := by
  subst ht
  constructor
  · intro h; by_contra hq
    have := B.flam _ (Φ.mono q (b - 1) _ (by omega) h)
    rw [B.lam_y] at this; simp [cc] at this
  · intro h; exact Φ.mono b q _ h B.fy

lemma Bar.x_mem_Z (B : Bar Φ e j a b t) (s q : ℤ) :
    B.x ∈ Z Φ s q (j + 1) ↔ a ≤ q ∧ (t = false ∨ b ≤ q - s) := by
  rw [mem_Z' Φ s q (j + 1) j rfl, B.x_mem, B.dx]
  cases t with
  | false => simp [cc]
  | true => simp [cc, B.y_mem rfl]

lemma Bar.y_mem_Z (B : Bar Φ e j a b t) (ht : t = true) (s q : ℤ) :
    B.y ∈ Z Φ s q j ↔ b ≤ q := by
  constructor
  · intro h; exact (B.y_mem ht q).1 h.1
  · intro h
    refine ⟨(B.y_mem ht q).2 h, ?_⟩
    show dd C j (j - 1) B.y ∈ Φ.F (q - s) (j - 1)
    rw [B.dy]; exact zero_mem _

lemma Bar.zr_split (hC : ∀ n, FiniteDimensional k (C.X n)) (he : Idem Φ e)
    (B : Bar Φ e j a b t) (s q n : ℤ) :
    zr Φ e s q n = zr Φ (e - B.tr B) s q n + zeta j a b t s q n := by
  have := hC n
  have hπ := B.tr_filt B
  have key : Module.finrank k ((Z Φ s q n).map (ap (B.tr B) n)) = zeta j a b t s q n := by
    by_cases h1 : n = j + 1
    · subst h1
      have h : ap (B.tr B) (j + 1) = B.nu.smulRight B.x := LinearMap.ext (fun v => B.tr_x B v)
      rw [h]
      by_cases hx : B.x ∈ Z Φ s q (j + 1)
      · rw [finrank_map_rank1_pos _ _ _ B.nu_x hx]
        have := (B.x_mem_Z s q).1 hx
        simp [zeta, this]
      · rw [finrank_map_rank1_neg _ _ _ (fun v hv => by
          have := map_Z hπ s q (j + 1) v hv
          rwa [show ((B.tr B).f (j + 1)).hom v = B.nu v • B.x from B.tr_x B v] at this) hx]
        have := mt (B.x_mem_Z s q).2 hx
        simp [zeta, this]
    · by_cases h2 : n = j
      · subst h2
        cases t with
        | false =>
          have hy0 : B.y = 0 := by
            have := B.cy; simp [cc] at this; exact this.symm
          have h : ap (B.tr B) n = 0 :=
            LinearMap.ext (fun v => by rw [B.tr_y B, hy0, smul_zero]; rfl)
          rw [h, Submodule.map_zero, finrank_bot]
          simp [zeta]
        | true =>
          have h : ap (B.tr B) n = B.lam.smulRight B.y := LinearMap.ext (fun v => B.tr_y B v)
          have hl : B.lam B.y = 1 := by rw [B.lam_y]; simp [cc]
          rw [h]
          by_cases hy : B.y ∈ Z Φ s q n
          · rw [finrank_map_rank1_pos _ _ _ hl hy]
            have := (B.y_mem_Z rfl s q).1 hy
            simp [zeta, this]
          · rw [finrank_map_rank1_neg _ _ _ (fun v hv => by
              have := map_Z hπ s q n v hv
              rwa [show ((B.tr B).f n).hom v = B.lam v • B.y from B.tr_y B v] at this) hy]
            have := mt (B.y_mem_Z rfl s q).2 hy
            simp [zeta, this]
      · have h : ap (B.tr B) n = 0 :=
          LinearMap.ext (fun v => by rw [B.tr_else B n h2 h1]; rfl)
        rw [h, Submodule.map_zero, finrank_bot]
        simp [zeta, h1, h2]
  unfold zr
  rw [← key]
  apply finrank_map_split
  · intro v; rw [ap_sub]; abel
  · intro v hv; rw [ap_sub]
    exact Submodule.sub_mem _ (map_Z he.1 s q n v hv) (map_Z hπ s q n v hv)
  · intro v hv; exact map_Z hπ s q n v hv
  · intro v; rw [ap_sub, map_sub, he.2, B.tr_e_left B]
  · intro v; exact B.tr_e_left B n v
  · intro v
    simp only [ap_sub, map_sub, he.2, B.tr_e_left B, B.tr_e_right B, B.tr_comp B]; abel
  · intro v
    simp only [ap_sub, B.tr_e_left B, B.tr_comp B, sub_self]

end bars2

noncomputable def cz (Φ : Filtration C) (e : C ⟶ C) (r p n : ℤ) : ℤ :=
  (zr Φ e r p n : ℤ) - zr Φ e (r - 1) (p - 1) n - zr Φ e (r - 1) (p + r - 1) (n + 1)
    + zr Φ e r (p + r - 1) (n + 1)

lemma zr_id (Φ : Filtration C) (s q n : ℤ) :
    zr Φ (𝟙 C) s q n = Module.finrank k (Z Φ s q n) := by
  unfold zr
  have : ap (𝟙 C) n = LinearMap.id := rfl
  rw [this, Submodule.map_id]

lemma finrank_map_add {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k V] (δ : V →ₗ[k] W) (S : Submodule k V) :
    Module.finrank k (S.map δ) + Module.finrank k (S ⊓ LinearMap.ker δ : Submodule k V)
      = Module.finrank k S := by
  have h := LinearMap.finrank_range_add_finrank_ker (δ.domRestrict S)
  have e0 : LinearMap.range (δ.domRestrict S) = S.map δ := by
    ext w; constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
  have e1 : LinearMap.ker (δ.domRestrict S)
      = Submodule.comap S.subtype (S ⊓ LinearMap.ker δ) := by
    ext ⟨v, hv⟩; constructor
    · intro h0; exact ⟨hv, h0⟩
    · intro h0; exact h0.2
  rw [e0, e1,
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : S ⊓ LinearMap.ker δ ≤ S)).finrank_eq] at h
  exact h

lemma pd_eq (hC : ∀ n, FiniteDimensional k (C.X n)) (Φ : Filtration C) (r p n : ℤ) :
    (pageDim Φ r p n : ℤ) = cz Φ (𝟙 C) r p n := by
  have := hC n
  have := hC (n + 1)
  have hZ1 : Z Φ (r - 1) (p - 1) n ≤ Z Φ r p n := fun v hv =>
    mem_Z_of Φ r p n (n - 1) (p - 1 - (r - 1)) v rfl (by ring) (Φ.mono _ _ _ (by omega) hv.1) hv.2
  have hS2 : (Z Φ (r - 1) (p + r - 1) (n + 1)).map (dd C (n + 1) n) ≤ Z Φ r p n := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := (mem_Z' Φ (r - 1) (p + r - 1) (n + 1) n rfl v).1 hv
    refine mem_Z_of Φ r p n (n - 1) (p - r) _ rfl rfl ?_ ?_
    · have e : p + r - 1 - (r - 1) = p := by ring
      rw [e] at hv'; exact hv'.2
    · rw [dd_dd]; exact zero_mem _
  have hBeq : B Φ r p n = Z Φ (r - 1) (p - 1) n ⊔
      (Z Φ (r - 1) (p + r - 1) (n + 1)).map (dd C (n + 1) n) := rfl
  have hB : B Φ r p n ≤ Z Φ r p n := sup_le hZ1 hS2
  have hq := Submodule.finrank_quotient_add_finrank ((B Φ r p n).comap (Z Φ r p n).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hB).finrank_eq] at hq
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Z Φ (r - 1) (p - 1) n)
    ((Z Φ (r - 1) (p + r - 1) (n + 1)).map (dd C (n + 1) n))
  have hinf : Z Φ (r - 1) (p - 1) n ⊓ (Z Φ (r - 1) (p + r - 1) (n + 1)).map (dd C (n + 1) n)
      = (Z Φ r (p + r - 1) (n + 1)).map (dd C (n + 1) n) := by
    have e : p + r - 1 - r = p - 1 := by ring
    ext u; constructor
    · rintro ⟨hu1, v, hv, rfl⟩
      have hv' := (mem_Z' Φ (r - 1) (p + r - 1) (n + 1) n rfl v).1 hv
      exact ⟨v, (mem_Z' Φ r (p + r - 1) (n + 1) n rfl v).2 ⟨hv'.1, by rw [e]; exact hu1.1⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have hv' := (mem_Z' Φ r (p + r - 1) (n + 1) n rfl v).1 hv
      refine ⟨mem_Z_of Φ (r - 1) (p - 1) n (n - 1) (p - 1 - (r - 1)) _ rfl rfl ?_ ?_, v, ?_, rfl⟩
      · rw [e] at hv'; exact hv'.2
      · rw [dd_dd]; exact zero_mem _
      · exact (mem_Z' Φ (r - 1) (p + r - 1) (n + 1) n rfl v).2
          ⟨hv'.1, Φ.mono _ _ _ (by omega) hv'.2⟩
  have hker : (Z Φ (r - 1) (p + r - 1) (n + 1) ⊓ LinearMap.ker (dd C (n + 1) n) :
      Submodule k (C.X (n + 1))) = Z Φ r (p + r - 1) (n + 1) ⊓ LinearMap.ker (dd C (n + 1) n) := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, mem_Z' Φ _ _ (n + 1) n rfl]
    constructor <;> rintro ⟨⟨h1, _⟩, h0⟩ <;> exact ⟨⟨h1, by rw [h0]; exact zero_mem _⟩, h0⟩
  have rn2 := finrank_map_add (dd C (n + 1) n) (Z Φ (r - 1) (p + r - 1) (n + 1))
  have rn3 := finrank_map_add (dd C (n + 1) n) (Z Φ r (p + r - 1) (n + 1))
  rw [hker] at rn2
  rw [hinf, ← hBeq] at hsup
  unfold cz
  simp only [zr_id]
  unfold pageDim
  omega

lemma exists_bar_P {Φ : Filtration C} {e : C ⟶ C} (he : Idem Φ e) (j a b : ℤ) (x : C.X (j + 1))
    (hx : x ∈ Φ.F a (j + 1)) (hex : ap e (j + 1) x = x) (hy : dd C (j + 1) j x ∈ Φ.F b j)
    (hT : dd C (j + 1) j x ∉ Φ.F (b - 1) j ⊔
      ((Φ.F (a - 1) (j + 1)).map (ap e (j + 1))).map (dd C (j + 1) j)) :
    Nonempty (Bar Φ e j a b true) := by
  obtain ⟨f, hf, hfT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hT inferInstance
  have hf0 : ∀ v ∈ Φ.F (b - 1) j ⊔
      ((Φ.F (a - 1) (j + 1)).map (ap e (j + 1))).map (dd C (j + 1) j), f v = 0 := by
    intro v hv
    have : f v ∈ Submodule.map f _ := ⟨v, hv, rfl⟩
    rw [hfT] at this
    exact (Submodule.mem_bot k).1 this
  have hey : ap e j (dd C (j + 1) j x) = dd C (j + 1) j x := by rw [ap_dd, hex]
  refine ⟨{
    x := x
    y := dd C (j + 1) j x
    nu := (((f (dd C (j + 1) j x))⁻¹ • f).comp (ap e j)).comp (dd C (j + 1) j)
    lam := ((f (dd C (j + 1) j x))⁻¹ • f).comp (ap e j)
    nu_d := fun w => by
      show (f (dd C (j + 1) j x))⁻¹ • f (ap e j (dd C (j + 1) j (dd C (j + 1 + 1) (j + 1) w))) = 0
      rw [dd_dd, map_zero, map_zero, smul_zero]
    lam_d := fun v => by simp [cc]
    dx := by simp [cc]
    dy := fun l => dd_dd _ _ _ _
    nu_x := by
      show (f (dd C (j + 1) j x))⁻¹ • f (ap e j (dd C (j + 1) j x)) = 1
      rw [hey, smul_eq_mul, inv_mul_cancel₀ hf]
    lam_y := by
      show (f (dd C (j + 1) j x))⁻¹ • f (ap e j (dd C (j + 1) j x)) = cc k true
      rw [hey, smul_eq_mul, inv_mul_cancel₀ hf]; simp [cc]
    cy := by simp [cc]
    fx := hx
    fnu := fun v hv => by
      show (f (dd C (j + 1) j x))⁻¹ • f (ap e j (dd C (j + 1) j v)) = 0
      rw [ap_dd, hf0 _ (Submodule.mem_sup_right ⟨ap e (j + 1) v, ⟨v, hv, rfl⟩, rfl⟩), smul_zero]
    fy := hy
    flam := fun v hv => by
      show (f (dd C (j + 1) j x))⁻¹ • f (ap e j v) = 0
      rw [hf0 _ (Submodule.mem_sup_left (he.1 _ _ v hv)), smul_zero]
    ex := hex
    ey := hey
    nu_e := fun v => by
      show (f (dd C (j + 1) j x))⁻¹ • f (ap e j (dd C (j + 1) j (ap e (j + 1) v)))
        = (f (dd C (j + 1) j x))⁻¹ • f (ap e j (dd C (j + 1) j v))
      rw [← ap_dd e (j + 1) j v, he.2]
    lam_e := fun v => by
      show (f (dd C (j + 1) j x))⁻¹ • f (ap e j (ap e j v))
        = (f (dd C (j + 1) j x))⁻¹ • f (ap e j v)
      rw [he.2] }⟩

lemma exists_bar_I {Φ : Filtration C} {e : C ⟶ C} (he : Idem Φ e) (j a : ℤ) (x : C.X (j + 1))
    (hx : x ∈ Φ.F a (j + 1)) (hex : ap e (j + 1) x = x) (hdx : dd C (j + 1) j x = 0)
    (hnot : x ∉ Φ.F (a - 1) (j + 1)) (htop : ∀ w : C.X (j + 1 + 1), ap e (j + 1 + 1) w = 0) :
    Nonempty (Bar Φ e j a a false) := by
  obtain ⟨f, hf, hfT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hf0 : ∀ v ∈ Φ.F (a - 1) (j + 1), f v = 0 := by
    intro v hv
    have : f v ∈ Submodule.map f _ := ⟨v, hv, rfl⟩
    rw [hfT] at this
    exact (Submodule.mem_bot k).1 this
  refine ⟨{
    x := x
    y := 0
    nu := ((f x)⁻¹ • f).comp (ap e (j + 1))
    lam := 0
    nu_d := fun w => by
      show (f x)⁻¹ • f (ap e (j + 1) (dd C (j + 1 + 1) (j + 1) w)) = 0
      rw [ap_dd, htop, map_zero, map_zero, smul_zero]
    lam_d := fun v => by simp [cc]
    dx := by simp [cc, hdx]
    dy := fun l => map_zero _
    nu_x := by
      show (f x)⁻¹ • f (ap e (j + 1) x) = 1
      rw [hex, smul_eq_mul, inv_mul_cancel₀ hf]
    lam_y := by simp [cc]
    cy := by simp
    fx := hx
    fnu := fun v hv => by
      show (f x)⁻¹ • f (ap e (j + 1) v) = 0
      rw [hf0 _ (he.1 _ _ v hv), smul_zero]
    fy := zero_mem _
    flam := fun v hv => rfl
    ex := hex
    ey := map_zero _
    nu_e := fun v => by
      show (f x)⁻¹ • f (ap e (j + 1) (ap e (j + 1) v)) = (f x)⁻¹ • f (ap e (j + 1) v)
      rw [he.2]
    lam_e := fun v => rfl }⟩

section three

variable {E : ChainComplex (ModuleCat k) ℤ} {Φ : Filtration C} {Ψ : Filtration D}
  {Ξ : Filtration E} {e : C ⟶ C} {e' : D ⟶ D} {e'' : E ⟶ E} {j a b : ℤ} {t : Bool}

lemma Bar.tr_comp3 (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) (B'' : Bar Ξ e'' j a b t)
    (n : ℤ) (v : C.X n) : ap (B'.tr B'') n (ap (B.tr B') n v) = ap (B.tr B'') n v := by
  by_cases h1 : n = j + 1
  · subst h1
    rw [B.tr_x B', B.tr_x B'', B'.tr_x B'', map_smul, B'.nu_x, smul_eq_mul, mul_one]
  · by_cases h2 : n = j
    · subst h2
      rw [B.tr_y B', B.tr_y B'', B'.tr_y B'', map_smul, B'.lam_y, smul_eq_mul, mul_smul, B''.cy]
    · rw [B.tr_else B' n h2 h1, B.tr_else B'' n h2 h1, map_zero]

end three

section steps

variable {Φ : Filtration C} {Ψ : Filtration D} {e : C ⟶ C} {e' : D ⟶ D} {j a b : ℤ} {t : Bool}

lemma Bar.sub_e (he : Idem Φ e) (B : Bar Φ e j a b t) (n : ℤ) (v : C.X n) :
    ap (e - B.tr B) n (ap e n v) = ap (e - B.tr B) n v := by
  rw [ap_sub, ap_sub, he.2, B.tr_e_right B]

lemma Bar.e_sub (he : Idem Φ e) (B : Bar Φ e j a b t) (n : ℤ) (v : C.X n) :
    ap e n (ap (e - B.tr B) n v) = ap (e - B.tr B) n v := by
  rw [ap_sub, map_sub, he.2, B.tr_e_left B]

lemma Bar.tr_sub (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) (n : ℤ) (v : C.X n) :
    ap (B.tr B') n (ap (e - B.tr B) n v) = 0 := by
  rw [ap_sub, map_sub, B.tr_e_right B', B.tr_comp3 B B', sub_self]

lemma Bar.sub_tr (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t) (n : ℤ) (w : D.X n) :
    ap (e - B.tr B) n (ap (B'.tr B) n w) = 0 := by
  rw [ap_sub, B'.tr_e_left B, B'.tr_comp3 B B, sub_self]

lemma Bar.idem_sub (he : Idem Φ e) (B : Bar Φ e j a b t) : Idem Φ (e - B.tr B) := by
  refine ⟨fun p n v hv => ?_, fun n v => ?_⟩
  · show ap (e - B.tr B) n v ∈ _
    rw [ap_sub]; exact Submodule.sub_mem _ (he.1 p n v hv) (B.tr_filt B p n v hv)
  · simp only [ap_sub, map_sub, he.2, B.tr_e_left B, B.tr_e_right B, B.tr_comp B]; abel

def Half (Φ : Filtration C) (Ψ : Filtration D) (e : C ⟶ C) (e' : D ⟶ D) (f : C ⟶ D) (g : D ⟶ C)
    (H : ∀ i j, C.X i →ₗ[k] C.X j) : Prop :=
  FiltHom Φ Ψ f ∧ (∀ p i j, ∀ v ∈ Φ.F p i, H i j v ∈ Φ.F p j) ∧ (∀ i j, i + 1 ≠ j → H i j = 0) ∧
  (∀ n n' n'', n' + 1 = n → n + 1 = n'' → ∀ v : C.X n,
    ap g n (ap f n v) = H n' n (dd C n n' v) + dd C n'' n (H n n'' v) + ap e n v) ∧
  (∀ n (v : C.X n), ap f n (ap e n v) = ap f n v) ∧ (∀ n (v : C.X n), ap e' n (ap f n v) = ap f n v)

def Sol (Φ : Filtration C) (Ψ : Filtration D) (e : C ⟶ C) (e' : D ⟶ D) : Prop :=
  ∃ (f : C ⟶ D) (g : D ⟶ C) (H : ∀ i j, C.X i →ₗ[k] C.X j) (H' : ∀ i j, D.X i →ₗ[k] D.X j),
    Half Φ Ψ e e' f g H ∧ Half Ψ Φ e' e g f H'

lemma Sol.symm (h : Sol Φ Ψ e e') : Sol Ψ Φ e' e := by
  obtain ⟨f, g, H, H', h1, h2⟩ := h
  exact ⟨g, f, H', H, h2, h1⟩

lemma half_step1 (he : Idem Φ e) (he' : Idem Ψ e') (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t)
    {f : C ⟶ D} {g : D ⟶ C} {H : ∀ i j, C.X i →ₗ[k] C.X j} {H' : ∀ i j, D.X i →ₗ[k] D.X j}
    (h : Half Φ Ψ (e - B.tr B) (e' - B'.tr B') f g H)
    (h' : Half Ψ Φ (e' - B'.tr B') (e - B.tr B) g f H') :
    Half Φ Ψ e e' (f + B.tr B') (g + B'.tr B) H := by
  obtain ⟨hf, hH, hz, heq, s1, s2⟩ := h
  obtain ⟨hg, _, _, _, s3, s4⟩ := h'
  refine ⟨?_, hH, hz, ?_, ?_, ?_⟩
  · intro p n v hv
    show ap (f + B.tr B') n v ∈ _
    rw [ap_add]; exact Submodule.add_mem _ (hf p n v hv) (B.tr_filt B' p n v hv)
  · intro n n' n'' h1 h2 v
    have a1 : ap g n (ap (B.tr B') n v) = 0 := by
      rw [← s3, B'.sub_tr B, map_zero]
    have a2 : ap (B'.tr B) n (ap f n v) = 0 := by
      rw [← s2 n v, B'.tr_sub B]
    rw [ap_add, ap_add, map_add, map_add, a1, a2, B.tr_comp3 B' B, heq n n' n'' h1 h2 v, ap_sub]
    abel
  · intro n v
    rw [ap_add, ap_add, B.tr_e_right B', ← s1 n (ap e n v), B.sub_e he, s1]
  · intro n v
    rw [ap_add, map_add, B.tr_e_left B', ← s2 n v, B'.e_sub he']

lemma bar_htpy (B : Bar Φ e j a a true) (n n' n'' : ℤ) (h1 : n' + 1 = n) (h2 : n + 1 = n'')
    (v : C.X n) :
    ap (B.tr B) n v = sgl j (j + 1) B.lam B.x n' n (dd C n n' v)
      + dd C n'' n (sgl j (j + 1) B.lam B.x n n'' v) := by
  subst h1 h2
  by_cases hj : n' = j
  · subst hj
    rw [B.tr_x B, sgl_same, sgl_ne _ _ _ _ _ _ (by omega), map_zero, add_zero, B.lam_d]
    simp [cc]
  · by_cases hj2 : n' + 1 = j
    · subst hj2
      rw [B.tr_y B, sgl_same, sgl_ne _ _ _ _ _ _ (by omega), zero_add, map_smul, B.dx]
      simp [cc]
    · rw [B.tr_else B _ hj2 (by omega), sgl_ne _ _ _ _ _ _ (by omega),
        sgl_ne _ _ _ _ _ _ (by omega), map_zero, add_zero]

lemma bar_htpy_filt (B : Bar Φ e j a a true) (p i i' : ℤ) (v : C.X i) (hv : v ∈ Φ.F p i) :
    sgl j (j + 1) B.lam B.x i i' v ∈ Φ.F p i' := by
  by_cases h : j = i ∧ j + 1 = i'
  · obtain ⟨rfl, rfl⟩ := h
    rw [sgl_same]
    by_cases hp : a ≤ p
    · exact Submodule.smul_mem _ _ (Φ.mono a p _ hp B.fx)
    · rw [B.flam v (Φ.mono p (a - 1) _ (by omega) hv), zero_smul]; exact zero_mem _
  · rw [sgl_ne _ _ _ _ _ _ h]; exact zero_mem _

lemma half_step0 (he : Idem Φ e) (B : Bar Φ e j a a true)
    {f : C ⟶ D} {g : D ⟶ C} {H : ∀ i j, C.X i →ₗ[k] C.X j}
    (h : Half Φ Ψ (e - B.tr B) e' f g H) :
    Half Φ Ψ e e' f g (fun i i' => H i i' - sgl j (j + 1) B.lam B.x i i') := by
  obtain ⟨hf, hH, hz, heq, s1, s2⟩ := h
  refine ⟨hf, ?_, ?_, ?_, ?_, s2⟩
  · intro p i i' v hv
    exact Submodule.sub_mem _ (hH p i i' v hv) (bar_htpy_filt B p i i' v hv)
  · intro i i' hii
    show H i i' - sgl j (j + 1) B.lam B.x i i' = 0
    rw [hz i i' hii, zero_sub, neg_eq_zero]
    exact LinearMap.ext (fun v => sgl_ne _ _ _ _ _ _ (by omega) v)
  · intro n n' n'' h1 h2 v
    show ap g n (ap f n v) = (H n' n - sgl j (j + 1) B.lam B.x n' n) (dd C n n' v)
      + dd C n'' n ((H n n'' - sgl j (j + 1) B.lam B.x n n'') v) + ap e n v
    rw [heq n n' n'' h1 h2 v, ap_sub, bar_htpy B n n' n'' h1 h2 v]
    simp only [LinearMap.sub_apply, map_sub]
    abel
  · intro n v
    rw [← s1 n (ap e n v), B.sub_e he, s1]

lemma half_step0' (he : Idem Φ e) (B : Bar Φ e j a b t)
    {f : C ⟶ D} {g : D ⟶ C} {H' : ∀ i j, D.X i →ₗ[k] D.X j}
    (h : Half Ψ Φ e' (e - B.tr B) g f H') : Half Ψ Φ e' e g f H' := by
  obtain ⟨hg, hH, hz, heq, s3, s4⟩ := h
  refine ⟨hg, hH, hz, heq, s3, ?_⟩
  intro n w
  rw [← s4 n w, B.e_sub he]

lemma sol_step0 (he : Idem Φ e) (B : Bar Φ e j a a true) (h : Sol Φ Ψ (e - B.tr B) e') :
    Sol Φ Ψ e e' := by
  obtain ⟨f, g, H, H', h1, h2⟩ := h
  exact ⟨f, g, _, H', half_step0 he B h1, half_step0' he B h2⟩

lemma sol_step1 (he : Idem Φ e) (he' : Idem Ψ e') (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t)
    (h : Sol Φ Ψ (e - B.tr B) (e' - B'.tr B')) : Sol Φ Ψ e e' := by
  obtain ⟨f, g, H, H', h1, h2⟩ := h
  exact ⟨f + B.tr B', g + B'.tr B, H, H', half_step1 he he' B B' h1 h2,
    half_step1 he' he B' B h2 h1⟩

lemma half_zero (h0 : ∀ n (v : C.X n), ap e n v = 0) :
    Half Φ Ψ e e' (0 : C ⟶ D) (0 : D ⟶ C) (fun _ _ => 0) := by
  refine ⟨fun p n v hv => ?_, fun p i i' v hv => zero_mem _, fun _ _ _ => rfl,
    fun n n' n'' _ _ v => ?_, fun n v => rfl, fun n v => ?_⟩
  · show (0 : D.X n) ∈ _
    exact zero_mem _
  · show (0 : C.X n) = (0 : C.X n' →ₗ[k] C.X n) (dd C n n' v)
      + dd C n'' n ((0 : C.X n →ₗ[k] C.X n'') v) + ap e n v
    rw [h0]; simp
  · show ap e' n (0 : D.X n) = 0
    exact map_zero _

lemma sol_zero (h0 : ∀ n (v : C.X n), ap e n v = 0) (h0' : ∀ n (w : D.X n), ap e' n w = 0) :
    Sol Φ Ψ e e' :=
  ⟨0, 0, fun _ _ => 0, fun _ _ => 0, half_zero h0, half_zero h0'⟩

lemma Sol.fhe (h : Sol Φ Ψ (𝟙 C) (𝟙 D)) : FiltHomotopyEquivalent Φ Ψ := by
  obtain ⟨f, g, H, H', ⟨hf, hH, hz, heq, _, _⟩, ⟨hg, hH', hz', heq', _, _⟩⟩ := h
  refine ⟨{ hom := f, inv := g,
            homotopyHomInvId :=
              { hom := fun i j => ModuleCat.ofHom (H i j)
                zero := ?_
                comm := ?_ }
            homotopyInvHomId :=
              { hom := fun i j => ModuleCat.ofHom (H' i j)
                zero := ?_
                comm := ?_ } }, hf, hg, ?_, ?_⟩
  · intro i j hij
    have : H i j = 0 := hz i j (fun hh => hij hh)
    rw [this]; rfl
  · intro i
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact heq i (i - 1) (i + 1) (by ring) rfl v
  · intro i j hij
    have : H' i j = 0 := hz' i j (fun hh => hij hh)
    rw [this]; rfl
  · intro i
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i by simp)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact heq' i (i - 1) (i + 1) (by ring) rfl v
  · intro p i j x hx
    exact hH p i j x hx
  · intro p i j x hx
    exact hH' p i j x hx

end steps

section induct

variable {Φ : Filtration C} {Ψ : Filtration D} {e : C ⟶ C} {e' : D ⟶ D} {j a b : ℤ} {t : Bool}
  {s q n : ℤ}

lemma mem_Z0 (Φ : Filtration C) (q n : ℤ) (v : C.X n) : v ∈ Z Φ 0 q n ↔ v ∈ Φ.F q n := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    show (C.d n (n - 1)).hom v ∈ Φ.F (q - 0) (n - 1)
    rw [sub_zero]; exact Φ.d_mem q n (n - 1) v h

lemma zr_le0 (hC : ∀ n, FiniteDimensional k (C.X n)) (Φ : Filtration C) (e : C ⟶ C) (s q n : ℤ) :
    zr Φ e s q n ≤ zr Φ e 0 q n := by
  have := hC n
  exact Submodule.finrank_mono (Submodule.map_mono (fun v hv => (mem_Z0 Φ q n v).2 hv.1))

lemma zr_anti (hC : ∀ n, FiniteDimensional k (C.X n)) (Φ : Filtration C) (e : C ⟶ C)
    (s s' q n : ℤ) (h : s ≤ s') : zr Φ e s' q n ≤ zr Φ e s q n := by
  have := hC n
  refine Submodule.finrank_mono (Submodule.map_mono (fun v hv => ?_))
  have h2 : (C.d n (n - 1)).hom v ∈ Φ.F (q - s') (n - 1) := hv.2
  exact ⟨hv.1, show (C.d n (n - 1)).hom v ∈ Φ.F (q - s) (n - 1) from
    Φ.mono _ _ _ (by omega) h2⟩

lemma zr_zero_mem (hC : ∀ n, FiniteDimensional k (C.X n)) (h : zr Φ e s q n = 0) (v : C.X n)
    (hv : v ∈ Z Φ s q n) : ap e n v = 0 := by
  have := hC n
  have hm : ap e n v ∈ (Z Φ s q n).map (ap e n) := ⟨v, hv, rfl⟩
  unfold zr at h
  rw [Submodule.finrank_eq_zero.1 h] at hm
  exact (Submodule.mem_bot k).1 hm

lemma zr_bot (h : Φ.F q n = ⊥) : zr Φ e s q n = 0 := by
  have : Z Φ s q n = ⊥ := by rw [eq_bot_iff, ← h]; exact inf_le_left
  unfold zr; rw [this, Submodule.map_bot, finrank_bot]

lemma zr_subsingleton (hs : Subsingleton (C.X n)) : zr Φ e s q n = 0 := by
  have : (Z Φ s q n).map (ap e n) = ⊥ :=
    eq_bot_iff.2 (fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _)
  unfold zr; rw [this, finrank_bot]

noncomputable def msr (N : ℕ) (e : C ⟶ C) : ℕ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, Module.finrank k (LinearMap.range (ap e n))

lemma Bar.rng_split (hC : ∀ n, FiniteDimensional k (C.X n)) (he : Idem Φ e)
    (B : Bar Φ e j a b t) (n : ℤ) :
    Module.finrank k (LinearMap.range (ap e n)) =
      Module.finrank k (LinearMap.range (ap (e - B.tr B) n))
        + Module.finrank k (LinearMap.range (ap (B.tr B) n)) := by
  have := hC n
  rw [LinearMap.range_eq_map, LinearMap.range_eq_map, LinearMap.range_eq_map]
  apply finrank_map_split
  · intro v; rw [ap_sub]; abel
  · intro v hv; exact Submodule.mem_top
  · intro v hv; exact Submodule.mem_top
  · intro v; rw [ap_sub, map_sub, he.2, B.tr_e_left B]
  · intro v; exact B.tr_e_left B n v
  · intro v
    simp only [ap_sub, map_sub, he.2, B.tr_e_left B, B.tr_e_right B, B.tr_comp B]; abel
  · intro v
    simp only [ap_sub, B.tr_e_left B, B.tr_comp B, sub_self]

lemma Bar.msr_lt (hC : ∀ n, FiniteDimensional k (C.X n)) (he : Idem Φ e) (B : Bar Φ e j a b t)
    (N : ℕ) (hN : ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (C.X n)) :
    msr N (e - B.tr B) < msr N e := by
  unfold msr
  apply Finset.sum_lt_sum
  · intro n _; rw [B.rng_split hC he n]; exact Nat.le_add_right _ _
  · refine ⟨j + 1, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      by_contra hcon
      have hs := hN (j + 1) (by rw [lt_abs]; omega)
      have := B.nu_x
      rw [Subsingleton.elim B.x 0, map_zero] at this
      exact zero_ne_one this
    · rw [B.rng_split hC he (j + 1)]
      have h : ap (B.tr B) (j + 1) = B.nu.smulRight B.x := LinearMap.ext (fun v => B.tr_x B v)
      have := finrank_map_rank1_pos (⊤ : Submodule k (C.X (j + 1))) B.nu B.x B.nu_x
        Submodule.mem_top
      rw [LinearMap.range_eq_map (ap (B.tr B) (j + 1)), h, this]
      omega

lemma zeta_zero (j a r p n : ℤ) (hr : 1 ≤ r) :
    (zeta j a a true r p n : ℤ) - zeta j a a true (r - 1) (p - 1) n
      - zeta j a a true (r - 1) (p + r - 1) (n + 1) + zeta j a a true r (p + r - 1) (n + 1) = 0 := by
  have hz : ∀ s q m, (zeta j a a true s q m : ℤ) =
      (if m = j + 1 ∧ a ≤ q ∧ a ≤ q - s then 1 else 0) + (if m = j ∧ a ≤ q then 1 else 0) := by
    intro s q m; simp [zeta]
  rw [hz, hz, hz, hz]
  split_ifs <;> omega

lemma cz_step0 (hC : ∀ n, FiniteDimensional k (C.X n)) (he : Idem Φ e)
    (B : Bar Φ e j a a true) (r p n : ℤ) (hr : 1 ≤ r) :
    cz Φ (e - B.tr B) r p n = cz Φ e r p n := by
  have hz := zeta_zero j a r p n hr
  unfold cz
  rw [B.zr_split hC he r p n, B.zr_split hC he (r - 1) (p - 1) n,
    B.zr_split hC he (r - 1) (p + r - 1) (n + 1), B.zr_split hC he r (p + r - 1) (n + 1)]
  push_cast
  linarith

lemma cz_step1 (hC : ∀ n, FiniteDimensional k (C.X n)) (hD : ∀ n, FiniteDimensional k (D.X n))
    (he : Idem Φ e) (he' : Idem Ψ e') (B : Bar Φ e j a b t) (B' : Bar Ψ e' j a b t)
    (r p n : ℤ) (h : cz Φ e r p n = cz Ψ e' r p n) :
    cz Φ (e - B.tr B) r p n = cz Ψ (e' - B'.tr B') r p n := by
  unfold cz at h ⊢
  rw [B.zr_split hC he r p n, B.zr_split hC he (r - 1) (p - 1) n,
    B.zr_split hC he (r - 1) (p + r - 1) (n + 1), B.zr_split hC he r (p + r - 1) (n + 1),
    B'.zr_split hD he' r p n, B'.zr_split hD he' (r - 1) (p - 1) n,
    B'.zr_split hD he' (r - 1) (p + r - 1) (n + 1), B'.zr_split hD he' r (p + r - 1) (n + 1)] at h
  push_cast at h
  linarith

lemma mk_I (hC : ∀ n, FiniteDimensional k (C.X n)) (he : Idem Φ e) (j a R : ℤ)
    (hlow : zr Φ e 0 (a - 1) (j + 1) = 0) (htop : ∀ w : C.X (j + 1 + 1), ap e (j + 1 + 1) w = 0)
    (hR : Φ.F (a - R) j = ⊥) (h : zr Φ e R a (j + 1) ≠ 0) : Nonempty (Bar Φ e j a a false) := by
  have hne : (Z Φ R a (j + 1)).map (ap e (j + 1)) ≠ ⊥ :=
    fun hb => h (by unfold zr; rw [hb, finrank_bot])
  obtain ⟨x, ⟨v, hv, rfl⟩, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hv' := (mem_Z' Φ R a (j + 1) j rfl v).1 hv
  have hdx : dd C (j + 1) j (ap e (j + 1) v) = 0 := by
    have h1 := hv'.2
    rw [hR] at h1
    rw [← ap_dd e (j + 1) j v, (Submodule.mem_bot k).1 h1, map_zero]
  refine exists_bar_I he j a (ap e (j + 1) v) (he.1 _ _ v hv'.1) (he.2 _ v) hdx ?_ htop
  intro hx'
  apply hx0
  have := zr_zero_mem hC hlow _ ((mem_Z0 Φ (a - 1) (j + 1) _).2 hx')
  rwa [he.2] at this

lemma mk_P (hC : ∀ n, FiniteDimensional k (C.X n)) (he : Idem Φ e) (j a r : ℤ)
    (hlow : zr Φ e 0 (a - 1) (j + 1) = 0) (h : zr Φ e r a (j + 1) ≠ 0)
    (h0 : zr Φ e (r + 1) a (j + 1) = 0) : Nonempty (Bar Φ e j a (a - r) true) := by
  have hne : (Z Φ r a (j + 1)).map (ap e (j + 1)) ≠ ⊥ :=
    fun hb => h (by unfold zr; rw [hb, finrank_bot])
  obtain ⟨x, ⟨v, hv, rfl⟩, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hv' := (mem_Z' Φ r a (j + 1) j rfl v).1 hv
  have hxF := he.1 _ _ v hv'.1
  have hdx : dd C (j + 1) j (ap e (j + 1) v) ∈ Φ.F (a - r) j := by
    rw [← ap_dd e (j + 1) j v]; exact he.1 _ _ _ hv'.2
  refine exists_bar_P he j a (a - r) (ap e (j + 1) v) hxF (he.2 _ v) hdx ?_
  intro hT
  obtain ⟨t, ht, u, hu, htu⟩ := Submodule.mem_sup.1 hT
  obtain ⟨u', ⟨u'', hu'', rfl⟩, rfl⟩ := hu
  have hu0 : ap e (j + 1) u'' = 0 :=
    zr_zero_mem hC hlow _ ((mem_Z0 Φ (a - 1) (j + 1) _).2 hu'')
  rw [hu0, map_zero, add_zero] at htu
  apply hx0
  have hmem : ap e (j + 1) v ∈ Z Φ (r + 1) a (j + 1) := by
    rw [mem_Z' Φ (r + 1) a (j + 1) j rfl]
    refine ⟨hxF, ?_⟩
    have e1 : a - (r + 1) = a - r - 1 := by ring
    rw [e1, ← htu]; exact ht
  have := zr_zero_mem hC h0 _ hmem
  rwa [he.2] at this

lemma minimal_of (he : Idem Φ e) (p0 : ℤ) (hp0 : ∀ q ≤ p0, ∀ n, Φ.F q n = ⊥)
    (hA : ¬ ∃ j a, Nonempty (Bar Φ e j a a true)) (q j : ℤ) (v : C.X (j + 1))
    (hv : v ∈ Φ.F q (j + 1)) : dd C (j + 1) j (ap e (j + 1) v) ∈ Φ.F (q - 1) j := by
  by_contra hcon
  obtain ⟨a, ⟨x, hx, hxd⟩, hleast⟩ := Int.exists_least_of_bdd
    (P := fun q => ∃ v ∈ Φ.F q (j + 1), dd C (j + 1) j (ap e (j + 1) v) ∉ Φ.F (q - 1) j)
    ⟨p0, fun z ⟨w, hw, hwd⟩ => by
      by_contra hz
      rw [hp0 z (by omega) (j + 1)] at hw
      rw [(Submodule.mem_bot k).1 hw, map_zero, map_zero] at hwd
      exact hwd (zero_mem _)⟩ ⟨q, v, hv, hcon⟩
  apply hA
  refine ⟨j, a, exists_bar_P he j a a (ap e (j + 1) x) (he.1 _ _ x hx) (he.2 _ x)
    (Φ.d_mem a (j + 1) j _ (he.1 _ _ x hx)) ?_⟩
  intro hT
  obtain ⟨t, ht, u, hu, htu⟩ := Submodule.mem_sup.1 hT
  obtain ⟨u', ⟨u'', hu'', rfl⟩, rfl⟩ := hu
  have h2 : dd C (j + 1) j (ap e (j + 1) u'') ∈ Φ.F (a - 1 - 1) j := by
    by_contra h3
    have := hleast (a - 1) ⟨u'', hu'', h3⟩
    omega
  apply hxd
  rw [← htu]
  exact Submodule.add_mem _ ht (Φ.mono _ _ _ (by omega) h2)

lemma minimal_of' (he : Idem Φ e) (p0 : ℤ) (hp0 : ∀ q ≤ p0, ∀ n, Φ.F q n = ⊥)
    (hA : ¬ ∃ j a, Nonempty (Bar Φ e j a a true)) (q n m : ℤ) (h : m + 1 = n) (v : C.X n)
    (hv : v ∈ Φ.F q n) : dd C n m (ap e n v) ∈ Φ.F (q - 1) m := by
  subst h; exact minimal_of he p0 hp0 hA q m v hv

lemma zr_one (he : Idem Φ e)
    (hmin : ∀ q n m, m + 1 = n → ∀ v ∈ Φ.F q n, dd C n m (ap e n v) ∈ Φ.F (q - 1) m) (q n : ℤ) :
    zr Φ e 1 q n = zr Φ e 0 q n := by
  have : (Z Φ 1 q n).map (ap e n) = (Z Φ 0 q n).map (ap e n) := by
    apply le_antisymm
    · exact Submodule.map_mono (fun v hv => (mem_Z0 Φ q n v).2 hv.1)
    · rintro _ ⟨v, hv, rfl⟩
      have hv1 := (mem_Z0 Φ q n v).1 hv
      exact ⟨ap e n v, ⟨he.1 _ _ v hv1, hmin q n (n - 1) (by ring) v hv1⟩, he.2 n v⟩
  unfold zr
  rw [this]

lemma cz_one (h10 : ∀ q n, zr Φ e 1 q n = zr Φ e 0 q n) (p n : ℤ) :
    cz Φ e 1 p n = (zr Φ e 0 p n : ℤ) - zr Φ e 0 (p - 1) n := by
  unfold cz
  rw [h10 p n, h10 (p + 1 - 1) (n + 1)]
  have h : (1 : ℤ) - 1 = 0 := rfl
  rw [h]; ring

lemma z0_eq (p0 : ℤ) (hp0 : ∀ q ≤ p0, ∀ n, Φ.F q n = ⊥) (hp0' : ∀ q ≤ p0, ∀ n, Ψ.F q n = ⊥)
    (h10 : ∀ q n, zr Φ e 1 q n = zr Φ e 0 q n) (h10' : ∀ q n, zr Ψ e' 1 q n = zr Ψ e' 0 q n)
    (hcz : ∀ r p n, 1 ≤ r → cz Φ e r p n = cz Ψ e' r p n) (q n : ℤ) :
    zr Φ e 0 q n = zr Ψ e' 0 q n := by
  by_cases hq : q ≤ p0
  · rw [zr_bot (hp0 q hq n), zr_bot (hp0' q hq n)]
  · have key : ∀ q, p0 ≤ q → zr Φ e 0 q n = zr Ψ e' 0 q n := by
      intro q hq
      induction q, hq using Int.le_induction with
      | base => rw [zr_bot (hp0 p0 le_rfl n), zr_bot (hp0' p0 le_rfl n)]
      | succ q hq ih =>
        have h1 := hcz 1 (q + 1) n le_rfl
        rw [cz_one h10, cz_one h10'] at h1
        have e1 : q + 1 - 1 = q := by ring
        rw [e1] at h1
        omega
    exact key q (by omega)

lemma cz_top (hC : ∀ n, FiniteDimensional k (C.X n)) (htd : ∀ q, zr Φ e 0 q (j + 1 + 1) = 0)
    (hlow : zr Φ e 0 (a - 1) (j + 1) = 0) (r : ℤ) :
    cz Φ e r a (j + 1) = (zr Φ e r a (j + 1) : ℤ) := by
  have h1 : zr Φ e (r - 1) (a - 1) (j + 1) = 0 :=
    Nat.eq_zero_of_le_zero ((zr_le0 hC Φ e _ _ _).trans (le_of_eq hlow))
  have h2 : zr Φ e (r - 1) (a + r - 1) (j + 1 + 1) = 0 :=
    Nat.eq_zero_of_le_zero ((zr_le0 hC Φ e _ _ _).trans (le_of_eq (htd _)))
  have h3 : zr Φ e r (a + r - 1) (j + 1 + 1) = 0 :=
    Nat.eq_zero_of_le_zero ((zr_le0 hC Φ e _ _ _).trans (le_of_eq (htd _)))
  unfold cz; rw [h1, h2, h3]; simp

lemma main_ind (hC : ∀ n, FiniteDimensional k (C.X n)) (hD : ∀ n, FiniteDimensional k (D.X n))
    (Φ : Filtration C) (Ψ : Filtration D) (N : ℕ)
    (hN : ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (C.X n))
    (hN' : ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (D.X n))
    (p0 : ℤ) (hp0 : ∀ q ≤ p0, ∀ n, Φ.F q n = ⊥) (hp0' : ∀ q ≤ p0, ∀ n, Ψ.F q n = ⊥)
    (pt : ℤ) (hpt : ∀ n, Φ.F pt n = ⊤) (hpt' : ∀ n, Ψ.F pt n = ⊤) :
    ∀ (M : ℕ) (e : C ⟶ C) (e' : D ⟶ D), Idem Φ e → Idem Ψ e' → msr N e + msr N e' ≤ M →
      (∀ r p n, 1 ≤ r → cz Φ e r p n = cz Ψ e' r p n) → Sol Φ Ψ e e' := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro e e' he he' hM hcz
  by_cases hA : ∃ j a, Nonempty (Bar Φ e j a a true)
  · obtain ⟨j, a, ⟨B⟩⟩ := hA
    have hlt := B.msr_lt hC he N hN
    refine sol_step0 he B (ih (msr N (e - B.tr B) + msr N e') (by omega) _ _
      (B.idem_sub he) he' le_rfl ?_)
    intro r p n hr
    rw [cz_step0 hC he B r p n hr]; exact hcz r p n hr
  by_cases hA' : ∃ j a, Nonempty (Bar Ψ e' j a a true)
  · obtain ⟨j, a, ⟨B⟩⟩ := hA'
    have hlt := B.msr_lt hD he' N hN'
    refine (sol_step0 he' B (ih (msr N e + msr N (e' - B.tr B)) (by omega) _ _ he
      (B.idem_sub he') le_rfl ?_).symm).symm
    intro r p n hr
    rw [cz_step0 hD he' B r p n hr]; exact hcz r p n hr
  have hmin := fun q n m (h : m + 1 = n) => minimal_of' he p0 hp0 hA q n m h
  have hmin' := fun q n m (h : m + 1 = n) => minimal_of' he' p0 hp0' hA' q n m h
  have h10 := zr_one he hmin
  have h10' := zr_one he' hmin'
  have hz0 := z0_eq p0 hp0 hp0' h10 h10' hcz
  by_cases hall : ∀ q n, zr Φ e 0 q n = 0
  · apply sol_zero
    · intro n v
      exact zr_zero_mem hC (hall pt n) v
        ((mem_Z0 Φ pt n v).2 (by rw [hpt]; exact Submodule.mem_top))
    · intro n w
      exact zr_zero_mem hD (by rw [← hz0]; exact hall pt n) w
        ((mem_Z0 Ψ pt n w).2 (by rw [hpt']; exact Submodule.mem_top))
  simp only [not_forall] at hall
  obtain ⟨q1, n1, hq1⟩ := hall
  obtain ⟨m, ⟨qm, hqm⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ q, zr Φ e 0 q n ≠ 0)
    ⟨N, fun z ⟨q, hq⟩ => by
      by_contra hz
      exact hq (zr_subsingleton (hN z (lt_of_lt_of_le (by omega) (le_abs_self z))))⟩
    ⟨n1, q1, hq1⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by ring⟩
  obtain ⟨a, ha, hleast⟩ := Int.exists_least_of_bdd (P := fun q => zr Φ e 0 q (j + 1) ≠ 0)
    ⟨p0, fun z hz => by
      by_contra hzz
      exact hz (zr_bot (hp0 z (by omega) (j + 1)))⟩ ⟨qm, hqm⟩
  have htd : ∀ q, zr Φ e 0 q (j + 1 + 1) = 0 := by
    intro q; by_contra h
    have := hmax (j + 1 + 1) ⟨q, h⟩
    omega
  have hlow : zr Φ e 0 (a - 1) (j + 1) = 0 := by
    by_contra h
    have := hleast (a - 1) h
    omega
  have htd' : ∀ q, zr Ψ e' 0 q (j + 1 + 1) = 0 := fun q => by rw [← hz0]; exact htd q
  have hlow' : zr Ψ e' 0 (a - 1) (j + 1) = 0 := by rw [← hz0]; exact hlow
  have htop : ∀ w : C.X (j + 1 + 1), ap e (j + 1 + 1) w = 0 := fun w =>
    zr_zero_mem hC (htd pt) w ((mem_Z0 Φ pt _ w).2 (by rw [hpt]; exact Submodule.mem_top))
  have htop' : ∀ w : D.X (j + 1 + 1), ap e' (j + 1 + 1) w = 0 := fun w =>
    zr_zero_mem hD (htd' pt) w ((mem_Z0 Ψ pt _ w).2 (by rw [hpt']; exact Submodule.mem_top))
  have hu : ∀ r, 1 ≤ r → zr Φ e r a (j + 1) = zr Ψ e' r a (j + 1) := by
    intro r hr
    have h1 := hcz r a (j + 1) hr
    rw [cz_top hC htd hlow, cz_top hD htd' hlow'] at h1
    exact_mod_cast h1
  have hfin : ∀ (b : ℤ) (t : Bool), Nonempty (Bar Φ e j a b t) → Nonempty (Bar Ψ e' j a b t) →
      Sol Φ Ψ e e' := by
    rintro b t ⟨B⟩ ⟨B'⟩
    have hlt := B.msr_lt hC he N hN
    have hlt' := B'.msr_lt hD he' N hN'
    refine sol_step1 he he' B B' (ih (msr N (e - B.tr B) + msr N (e' - B'.tr B')) (by omega) _ _
      (B.idem_sub he) (B'.idem_sub he') le_rfl ?_)
    intro r p n hr
    exact cz_step1 hC hD he he' B B' r p n (hcz r p n hr)
  have hu1 : zr Φ e 1 a (j + 1) ≠ 0 := by rw [h10]; exact ha
  obtain ⟨R, hR1, hRa⟩ : ∃ R : ℤ, 1 ≤ R ∧ a - R ≤ p0 :=
    ⟨max 1 (a - p0), le_max_left _ _, by have := le_max_right 1 (a - p0); omega⟩
  by_cases hI : zr Φ e R a (j + 1) = 0
  · obtain ⟨r, ⟨hr1, hrne⟩, hgr⟩ := Int.exists_greatest_of_bdd
      (P := fun r => 1 ≤ r ∧ zr Φ e r a (j + 1) ≠ 0)
      ⟨R, fun z ⟨_, hz⟩ => by
        by_contra hzz
        have := zr_anti hC Φ e R z a (j + 1) (by omega)
        omega⟩ ⟨1, le_rfl, hu1⟩
    have h0 : zr Φ e (r + 1) a (j + 1) = 0 := by
      by_contra h
      have := hgr (r + 1) ⟨by omega, h⟩
      omega
    exact hfin (a - r) true (mk_P hC he j a r hlow hrne h0)
      (mk_P hD he' j a r hlow' (by rw [← hu r hr1]; exact hrne)
        (by rw [← hu (r + 1) (by omega)]; exact h0))
  · exact hfin a false (mk_I hC he j a R hlow htop (hp0 _ hRa j) hI)
      (mk_I hD he' j a R hlow' htop' (hp0' _ hRa j) (by rw [← hu R hR1]; exact hI))

end induct

/-- Completeness (Barannikov normal form, by induction on the total dimension). -/
lemma completeness
    (hC : ∀ n, FiniteDimensional k (C.X n))
    (hC' : ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (C.X n))
    (hD : ∀ n, FiniteDimensional k (D.X n))
    (hD' : ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| → Subsingleton (D.X n))
    (Φ : Filtration C) (Ψ : Filtration D)
    (h : ∀ r p n : ℤ, 1 ≤ r → pageDim Φ r p n = pageDim Ψ r p n) :
    FiltHomotopyEquivalent Φ Ψ := by
  obtain ⟨N1, hN1⟩ := hC'
  obtain ⟨N2, hN2⟩ := hD'
  obtain ⟨b1, hb1⟩ := Φ.bot
  obtain ⟨b2, hb2⟩ := Ψ.bot
  obtain ⟨t1, ht1⟩ := Φ.top
  obtain ⟨t2, ht2⟩ := Ψ.top
  apply Sol.fhe
  refine main_ind hC hD Φ Ψ (max N1 N2) ?_ ?_ (min b1 b2) ?_ ?_ (max t1 t2) ?_ ?_ _ (𝟙 C) (𝟙 D)
    ?_ ?_ le_rfl ?_
  · intro n hn
    exact hN1 n (lt_of_le_of_lt (by exact_mod_cast le_max_left N1 N2) hn)
  · intro n hn
    exact hN2 n (lt_of_le_of_lt (by exact_mod_cast le_max_right N1 N2) hn)
  · intro q hq n
    rw [eq_bot_iff, ← hb1 n]
    exact Φ.mono q b1 n (le_trans hq (min_le_left _ _))
  · intro q hq n
    rw [eq_bot_iff, ← hb2 n]
    exact Ψ.mono q b2 n (le_trans hq (min_le_right _ _))
  · intro n
    rw [eq_top_iff, ← ht1 n]
    exact Φ.mono t1 _ n (le_max_left _ _)
  · intro n
    rw [eq_top_iff, ← ht2 n]
    exact Ψ.mono t2 _ n (le_max_right _ _)
  · exact ⟨fun p n v hv => hv, fun n v => rfl⟩
  · exact ⟨fun p n v hv => hv, fun n v => rfl⟩
  · intro r p n hr
    rw [← pd_eq hC, ← pd_eq hD]
    exact_mod_cast h r p n hr

end OMA.P350434

theorem OMA.solution : type_of% @OMA.S_mo_350434.main := by
  intro k _ C D hC hC' hD hD' Φ Ψ
  exact ⟨fun h r p n hr => OMA.P350434.invariance h r p n hr,
    OMA.P350434.completeness hC hC' hD hD' Φ Ψ⟩
