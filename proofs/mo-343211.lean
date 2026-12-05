import OMAStatements.S_mo_343211
import Mathlib

namespace Mo343211P

open OMA.S_mo_343211

abbrev F := FreeGroup (Fin 2)

/-- The normal closure of `a` in the free group `F = ⟨a, b⟩`. -/
def La : Subgroup F := Subgroup.normalClosure {FreeGroup.of 0}

namespace Fr

abbrev G := Monoid.Coprod F (Multiplicative ℤ)

/-- The relator `t⁻¹ x t x⁻¹`. -/
def comm (x : F) : G := (t F)⁻¹ * Monoid.Coprod.inl x * t F * (Monoid.Coprod.inl x)⁻¹

def R0 : Set G := {comm (FreeGroup.of 0), comm (FreeGroup.of 1)}


lemma gl {Q : Type} [Group Q] (x y : Q) : x⁻¹ * y * x * y⁻¹ = 1 ↔ x * y = y * x := by
  rw [mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

lemma comm_mem_iff (x : F) :
    comm x ∈ Subgroup.normalClosure R0 ↔
      (QuotientGroup.mk' (Subgroup.normalClosure R0)) (Monoid.Coprod.inl x) ∈
        Subgroup.centralizer {(QuotientGroup.mk' (Subgroup.normalClosure R0)) (t F)} := by
  rw [Subgroup.mem_centralizer_singleton_iff, ← QuotientGroup.eq_one_iff, comm]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk'_apply]
  rw [gl, eq_comm]

lemma key (x : F) : comm x ∈ Subgroup.normalClosure R0 := by
  set K : Subgroup F := Subgroup.comap
    ((QuotientGroup.mk' (Subgroup.normalClosure R0)).comp Monoid.Coprod.inl)
    (Subgroup.centralizer {(QuotientGroup.mk' (Subgroup.normalClosure R0)) (t F)}) with hK
  have hgen : Set.range (FreeGroup.of : Fin 2 → F) ⊆ K := by
    rintro _ ⟨i, rfl⟩
    rw [hK, SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, ← comm_mem_iff]
    apply Subgroup.subset_normalClosure
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htop : K = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of]
    exact (Subgroup.closure_le K).mpr hgen
  have hx : x ∈ K := by rw [htop]; exact Subgroup.mem_top x
  rw [comm_mem_iff]
  rw [hK, Subgroup.mem_comap, MonoidHom.comp_apply] at hx
  exact hx


end Fr

/-- `F × ℤ` is finitely presented: it is the quotient of `F * ℤ` by the normal closure of the
two commutators of `t` with `a` and `b`. -/
lemma fpD : Group.IsFinitelyPresented (F × Multiplicative ℤ) := by
  let f : Fr.G →* F × Multiplicative ℤ :=
    Monoid.Coprod.lift (MonoidHom.inl F (Multiplicative ℤ)) (MonoidHom.inr F (Multiplicative ℤ))
  have hsurj : Function.Surjective f := by
    rintro ⟨w, n⟩
    exact ⟨Monoid.Coprod.inl w * Monoid.Coprod.inr n, by simp [f]⟩
  have hcomm : ∀ (w : F) (n : Multiplicative ℤ),
      Commute ((QuotientGroup.mk' (Subgroup.normalClosure Fr.R0)).comp Monoid.Coprod.inl w)
        ((QuotientGroup.mk' (Subgroup.normalClosure Fr.R0)).comp Monoid.Coprod.inr n) := by
    intro w n
    have h1 := (Fr.comm_mem_iff w).mp (Fr.key w)
    rw [Subgroup.mem_centralizer_singleton_iff] at h1
    have hn : n = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd n) := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    have h2 : Commute ((QuotientGroup.mk' (Subgroup.normalClosure Fr.R0)) (Monoid.Coprod.inl w))
        ((QuotientGroup.mk' (Subgroup.normalClosure Fr.R0)) (t F)) := h1
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hn, map_zpow, map_zpow]
    exact h2.zpow_right _
  let ψ := MonoidHom.noncommCoprod _ _ hcomm
  have hψ : ψ.comp f = QuotientGroup.mk' (Subgroup.normalClosure Fr.R0) := by
    apply Monoid.Coprod.hom_ext
    · ext w
      simp [ψ, f]
    · ext
      simp [ψ, f]
  have hker : f.ker = Subgroup.normalClosure Fr.R0 := by
    apply le_antisymm
    · intro x hx
      rw [MonoidHom.mem_ker] at hx
      have := DFunLike.congr_fun hψ x
      rw [MonoidHom.comp_apply, hx, map_one] at this
      exact (QuotientGroup.eq_one_iff x).mp this.symm
    · apply Subgroup.normalClosure_le_normal
      intro x hx
      simp only [Fr.R0, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [f, Fr.comm, t]
  exact Group.IsFinitelyPresented.of_surjective f hsurj
    ⟨Fr.R0, (Set.finite_singleton _).insert _, hker.symm⟩

instance : Group.IsFinitelyPresented (F × Multiplicative ℤ) := fpD

/-- Translation by one. -/
def sa : Equiv.Perm ℚ := ⟨fun x => x + 1, fun x => x - 1, fun x => by ring, fun x => by ring⟩

/-- Multiplication by two. -/
def sb : Equiv.Perm ℚ := ⟨fun x => 2 * x, fun x => x / 2, fun x => by ring, fun x => by ring⟩

def ρ : F →* Equiv.Perm ℚ := FreeGroup.lift ![sa, sb]

lemma ρa : ρ (FreeGroup.of 0) = sa := by simp [ρ]

lemma ρb : ρ (FreeGroup.of 1) = sb := by simp [ρ]

/-- Translations by dyadic rationals. -/
def Qd : Subgroup (Equiv.Perm ℚ) where
  carrier := {σ | ∃ N : ℕ, ∃ m : ℤ, ∀ x, σ x = x + m / 2 ^ N}
  one_mem' := ⟨0, 0, fun x => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨N, m, hσ⟩ ⟨K, k, hτ⟩
    refine ⟨N + K, m * 2 ^ K + k * 2 ^ N, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hσ, hτ]
    push_cast
    field_simp
    ring
  inv_mem' := by
    rintro σ ⟨N, m, hσ⟩
    refine ⟨N, -m, fun x => ?_⟩
    have := hσ (σ⁻¹ x)
    rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x] at this
    push_cast
    rw [neg_div]
    linarith

/-- Translations by multiples of `1 / 2 ^ N`. -/
def QN (N : ℕ) : Subgroup (Equiv.Perm ℚ) where
  carrier := {σ | ∃ m : ℤ, ∀ x, σ x = x + m / 2 ^ N}
  one_mem' := ⟨0, fun x => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨m, hσ⟩ ⟨k, hτ⟩
    refine ⟨m + k, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hσ, hτ]
    push_cast
    ring
  inv_mem' := by
    rintro σ ⟨m, hσ⟩
    refine ⟨-m, fun x => ?_⟩
    have := hσ (σ⁻¹ x)
    rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x] at this
    push_cast
    rw [neg_div]
    linarith

lemma QN_mono {N K : ℕ} (h : N ≤ K) {σ : Equiv.Perm ℚ} (hσ : σ ∈ QN N) : σ ∈ QN K := by
  obtain ⟨m, hm⟩ := hσ
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨m * 2 ^ j, fun x => ?_⟩
  rw [hm]
  push_cast
  rw [pow_add]
  field_simp

lemma Qd_iff (σ : Equiv.Perm ℚ) : σ ∈ Qd ↔ ∃ N, σ ∈ QN N := Iff.rfl

lemma inv_apply (σ : Equiv.Perm ℚ) (x : ℚ) : σ⁻¹ x = σ.symm x := rfl

lemma conj_mem (g : F) : ∀ σ ∈ Qd, ρ g * σ * (ρ g)⁻¹ ∈ Qd := by
  induction g using FreeGroup.induction_on with
  | C1 =>
    intro σ hσ
    simpa using hσ
  | of i =>
    rintro σ ⟨N, m, hσ⟩
    fin_cases i
    · refine ⟨N, m, fun x => ?_⟩
      simp only [Fin.zero_eta, ρa, Equiv.Perm.mul_apply, inv_apply]
      rw [hσ]
      show (x - 1 + m / 2 ^ N) + 1 = _
      ring
    · refine ⟨N, 2 * m, fun x => ?_⟩
      simp only [Fin.mk_one, ρb, Equiv.Perm.mul_apply, inv_apply]
      rw [hσ]
      show 2 * (x / 2 + m / 2 ^ N) = _
      push_cast
      ring
  | inv_of i _ =>
    rintro σ ⟨N, m, hσ⟩
    fin_cases i
    · refine ⟨N, m, fun x => ?_⟩
      simp only [Fin.zero_eta, map_inv, inv_inv, ρa, Equiv.Perm.mul_apply, inv_apply]
      rw [hσ]
      show (x + 1 + m / 2 ^ N) - 1 = _
      ring
    · refine ⟨N + 1, m, fun x => ?_⟩
      simp only [Fin.mk_one, map_inv, inv_inv, ρb, Equiv.Perm.mul_apply, inv_apply]
      rw [hσ]
      show (2 * x + m / 2 ^ N) / 2 = _
      rw [pow_succ]
      field_simp
  | mul x y hx hy =>
    intro σ hσ
    have := hx _ (hy σ hσ)
    rw [map_mul]
    convert this using 1
    group

instance : (Qd.comap ρ).Normal := ⟨fun n hn g => by
  rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
  exact conj_mem g _ hn⟩

lemma L_le : La ≤ Qd.comap ρ := by
  apply Subgroup.normalClosure_le_normal
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  rw [hx, SetLike.mem_coe, Subgroup.mem_comap, ρa]
  exact ⟨0, 1, fun x => by simp [sa]⟩

lemma sb_pow (k : ℕ) (x : ℚ) : (sb ^ k) x = 2 ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    show 2 * (2 ^ k * x) = _
    ring

lemma not_fg : ¬ Group.FG La := by
  rw [Group.fg_iff_subgroup_fg]
  rintro ⟨S, hS⟩
  have hmem : ∀ s ∈ S, ∃ N, ρ s ∈ QN N := by
    intro s hs
    have : s ∈ La := by rw [← hS]; exact Subgroup.subset_closure hs
    exact (Qd_iff _).mp (L_le this)
  choose! Nf hNf using hmem
  set N := S.sup Nf
  have hle : La ≤ (QN N).comap ρ := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    exact QN_mono (Finset.le_sup hs) (hNf s hs)
  set w : F := (FreeGroup.of 1 ^ (N + 1))⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ^ (N + 1)
  have hw : w ∈ La := by
    show w ∈ Subgroup.normalClosure {FreeGroup.of 0}
    have := (Subgroup.normalClosure_normal (s := {FreeGroup.of (0 : Fin 2)})).conj_mem
      (FreeGroup.of 0) (Subgroup.subset_normalClosure (Set.mem_singleton _))
      ((FreeGroup.of 1 ^ (N + 1))⁻¹)
    simpa [w] using this
  obtain ⟨m, hm⟩ := hle hw
  have e1 : (ρ (FreeGroup.of 1 ^ (N + 1)) * ρ w) 0 = 1 := by
    have : FreeGroup.of 1 ^ (N + 1) * w = FreeGroup.of 0 * FreeGroup.of 1 ^ (N + 1) := by
      simp only [w]
      group
    rw [← map_mul, this, map_mul, map_pow, ρa, ρb, Equiv.Perm.mul_apply, sb_pow]
    show 2 ^ (N + 1) * 0 + 1 = (1 : ℚ)
    ring
  rw [Equiv.Perm.mul_apply, hm, map_pow, ρb, sb_pow, pow_succ] at e1
  have h2 : (2 : ℚ) ^ N ≠ 0 := by positivity
  have e2 : ((2 * m : ℤ) : ℚ) = 1 := by
    push_cast
    field_simp at e1
    linarith
  have e3 : 2 * m = 1 := by exact_mod_cast e2
  omega


/-- `D = F × ⟨c⟩` with `c` of infinite order. -/
abbrev D := F × Multiplicative ℤ

abbrev G := Monoid.Coprod D (Multiplicative ℤ)

def cA : D := (FreeGroup.of 0, 1)
def cB : D := (FreeGroup.of 1, 1)
def cB' : D := (FreeGroup.of 1, Multiplicative.ofAdd 1)

/-- `L = La × 1`, normal in `D`. -/
def L : Subgroup D := La.prod ⊥

instance L_normal : L.Normal := ⟨fun n hn g => by
  rw [L, Subgroup.mem_prod] at hn ⊢
  refine ⟨?_, ?_⟩
  · exact (Subgroup.normalClosure_normal).conj_mem _ hn.1 _
  · rw [Subgroup.mem_bot] at hn ⊢
    simp [hn.2]⟩

/-- The relator `t⁻¹ x t y⁻¹`. -/
def rel (x y : D) : G := (t D)⁻¹ * Monoid.Coprod.inl x * t D * (Monoid.Coprod.inl y)⁻¹

def R0 : Set G := {rel cB cB', rel cA cA}

abbrev N0 : Subgroup G := Subgroup.normalClosure R0

abbrev π : G →* G ⧸ N0 := QuotientGroup.mk' N0

lemma rel_mem_iff (x y : D) :
    rel x y ∈ N0 ↔ (π (t D))⁻¹ * π (Monoid.Coprod.inl x) * π (t D) = π (Monoid.Coprod.inl y) := by
  rw [← QuotientGroup.eq_one_iff, rel]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk'_apply]
  rw [mul_inv_eq_one]

/-- `β` sends `a` to `(a, 1)` and `b` to `(b, c)`. -/
def β : F →* D := FreeGroup.lift ![cA, cB']

lemma fst_β (w : F) : (β w).1 = w := by
  have : (MonoidHom.fst F (Multiplicative ℤ)).comp β = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [β, cA, cB']
  exact DFunLike.congr_fun this w

lemma snd_β (w : F) (hw : w ∈ La) : (β w).2 = 1 := by
  have hle : La ≤ ((MonoidHom.snd F (Multiplicative ℤ)).comp β).ker := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, SetLike.mem_coe, MonoidHom.mem_ker]
    simp [β, cA]
  exact hle hw

lemma hom_eq :
    (MulAut.conj (π (t D))⁻¹).toMonoidHom.comp
        (π.comp ((Monoid.Coprod.inl).comp (MonoidHom.inl F (Multiplicative ℤ)))) =
      π.comp ((Monoid.Coprod.inl).comp β) := by
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    MonoidHom.inl_apply]
  fin_cases i
  · have := (rel_mem_iff cA cA).mp (Subgroup.subset_normalClosure (Or.inr rfl))
    simpa [β, cA] using this
  · have := (rel_mem_iff cB cB').mp (Subgroup.subset_normalClosure (Or.inl rfl))
    simpa [β, cB, cB'] using this

lemma key (l : D) (hl : l ∈ L) : rel l l ∈ N0 := by
  rw [L, Subgroup.mem_prod, Subgroup.mem_bot] at hl
  have hβ : β l.1 = l := Prod.ext (fst_β _) (by rw [snd_β _ hl.1, hl.2])
  have := DFunLike.congr_fun hom_eq l.1
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    MonoidHom.inl_apply, hβ] at this
  rw [rel_mem_iff]
  have hl' : ((l.1, (1 : Multiplicative ℤ)) : D) = l := Prod.ext rfl hl.2.symm
  rw [hl'] at this
  exact this

lemma closure_eq : Subgroup.normalClosure (rels D L cB cB') = N0 := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro x (hx | ⟨l, hl, rfl⟩)
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact Subgroup.subset_normalClosure (Or.inl rfl)
    · exact key l hl
  · apply Subgroup.normalClosure_mono
    rintro x (hx | hx)
    · left
      rw [hx]
      rfl
    · right
      refine ⟨cA, ?_, hx⟩
      rw [L, Subgroup.mem_prod]
      exact ⟨Subgroup.subset_normalClosure (Set.mem_singleton _), Subgroup.one_mem _⟩

lemma fp : Group.IsFinitelyPresented (H D L cB cB') :=
  Group.IsFinitelyPresented.quotient _
    ⟨R0, (Set.finite_singleton _).insert _, closure_eq.symm⟩

lemma L_not_fg : ¬ Group.FG L := by
  rw [Group.fg_iff_subgroup_fg]
  rintro ⟨S, hS⟩
  apply not_fg
  rw [Group.fg_iff_subgroup_fg]
  classical
  refine ⟨S.image Prod.fst, ?_⟩
  have h1 : L.map (MonoidHom.fst F (Multiplicative ℤ)) = La := by
    ext x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [L, Subgroup.mem_prod] at hy
      exact hy.1
    · intro hx
      refine ⟨(x, 1), ?_, rfl⟩
      rw [L, Subgroup.mem_prod]
      exact ⟨hx, Subgroup.one_mem _⟩
  rw [← h1, ← hS, MonoidHom.map_closure, Finset.coe_image]
  rfl

end Mo343211P

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343211.main) := by
  intro h
  exact Mo343211P.L_not_fg (h Mo343211P.D inferInstance Mo343211P.L Mo343211P.L_normal
    Mo343211P.cB Mo343211P.cB' Mo343211P.fp)
