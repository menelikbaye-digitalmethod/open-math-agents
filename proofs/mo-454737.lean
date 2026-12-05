import OMAStatements.S_mo_454737
import Mathlib

open OMA.S_mo_454737

namespace W319

abbrev CC (p : ℕ) : Type := (n : ℕ) → ZMod (p ^ n)

abbrev DD : Type := AddCircle (1 : ℚ)

lemma exists_psi (p : ℕ) (hp : p ≠ 0) : ∃ ψ : CC p →+ DD,
    ∀ n, ψ (Pi.single n 1) = ((1 / (p : ℚ) ^ n : ℚ) : DD) := by
  have h0 : ∀ n : ℕ, (zmultiplesHom DD ((1 / (p : ℚ) ^ n : ℚ) : DD)) ((p ^ n : ℕ) : ℤ) = 0 := by
    intro n
    rw [zmultiplesHom_apply, ← QuotientAddGroup.mk_zsmul]
    have h1 : ((p ^ n : ℕ) : ℤ) • (1 / (p : ℚ) ^ n) = 1 := by
      have : (p : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
      simp
      field_simp
    rw [h1]
    exact AddCircle.coe_period 1
  let g : (DirectSum ℕ (fun n : ℕ => ZMod (p ^ n))) →+ DD :=
    DirectSum.toAddMonoid (fun n => ZMod.lift (p ^ n)
      ⟨zmultiplesHom DD ((1 / (p : ℚ) ^ n : ℚ) : DD), h0 n⟩)
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible DD).extension_property_addMonoidHom
    (DFinsupp.coeFnAddMonoidHom : (DirectSum ℕ (fun n : ℕ => ZMod (p ^ n))) →+ CC p)
    DFunLike.coe_injective g
  refine ⟨ψ, fun n => ?_⟩
  have h1 : ψ (Pi.single n 1) = g (DirectSum.of (fun n : ℕ => ZMod (p ^ n)) n 1) := by
    rw [← hψ]
    show ψ (Pi.single n 1) = ψ (⇑(DFinsupp.single n (1 : ZMod (p ^ n))))
    rw [DFinsupp.single_eq_pi_single]
  rw [h1]
  have h2 : (1 : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) := by simp
  simp only [g, DirectSum.toAddMonoid_of]
  rw [h2, ZMod.lift_coe]
  simp

def phi {p : ℕ} (ψ : CC p →+ DD) : ℚ × CC p →+ DD :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp (AddMonoidHom.fst ℚ (CC p))
    - ψ.comp (AddMonoidHom.snd ℚ (CC p))

abbrev AA {p : ℕ} (ψ : CC p →+ DD) : Type := (phi ψ).ker

lemma mem_AA {p : ℕ} (ψ : CC p →+ DD) (x : ℚ × CC p) :
    x ∈ (phi ψ).ker ↔ ((x.1 : ℚ) : DD) = ψ x.2 := by
  simp [phi, AddMonoidHom.mem_ker, sub_eq_zero]

lemma int_mem {p : ℕ} (ψ : CC p →+ DD) (m : ℤ) : (((m : ℚ), (0 : CC p)) : ℚ × CC p) ∈ (phi ψ).ker := by
  rw [mem_AA]
  simp only [map_zero]
  exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨m, by simp⟩

lemma pPow_anti (p : ℕ) (A : Type) [AddCommGroup A] {n j : ℕ} (h : n ≤ j) :
    pPow p A j ≤ pPow p A n := by
  rintro _ ⟨y, rfl⟩
  refine ⟨p ^ (j - n) • y, ?_⟩
  simp only [nsmulAddMonoidHom_apply]
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

lemma F1 {p : ℕ} (hp : p ≠ 0) (ψ : CC p →+ DD)
    (hψ : ∀ n, ψ (Pi.single n 1) = ((1 / (p : ℚ) ^ n : ℚ) : DD)) (n : ℕ) (m : ℤ) (x : AA ψ)
    (hx : x.1 = ((m : ℚ), 0)) : x ∈ pPow p (AA ψ) n := by
  have hpn : (p : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  have hy : (((m : ℚ) / (p : ℚ) ^ n, m • (Pi.single n 1 : CC p)) : ℚ × CC p) ∈ (phi ψ).ker := by
    rw [mem_AA]
    simp only
    rw [map_zsmul, hψ, ← QuotientAddGroup.mk_zsmul]
    congr 1
    simp
    ring
  refine ⟨⟨_, hy⟩, ?_⟩
  apply Subtype.ext
  rw [hx]
  simp only [nsmulAddMonoidHom_apply, AddSubgroup.coe_nsmul]
  refine Prod.ext ?_ ?_
  · simp
    field_simp
  · funext k
    simp only [Prod.smul_snd, Pi.smul_apply, Pi.zero_apply]
    by_cases hk : k = n
    · subst hk
      have : ((p ^ k : ℕ) : ZMod (p ^ k)) = 0 := ZMod.natCast_self _
      simp only [nsmul_eq_mul, this, zero_mul]
    · simp [hk]

lemma coord_zero {p : ℕ} (ψ : CC p →+ DD) (x : AA ψ) (n k : ℕ) (hk : k ≤ n)
    (hx : x ∈ pPow p (AA ψ) n) : x.1.2 k = 0 := by
  obtain ⟨y, rfl⟩ := hx
  have h : ((p ^ n : ℕ) : ZMod (p ^ k)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p hk
  rw [nsmulAddMonoidHom_apply, AddSubgroup.coe_nsmul, Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul,
    h, zero_mul]

lemma int_of_snd_zero {p : ℕ} (ψ : CC p →+ DD) (x : AA ψ) (hx : x.1.2 = 0) :
    ∃ m : ℤ, x.1 = ((m : ℚ), 0) := by
  have h := (mem_AA ψ x.1).1 x.2
  rw [hx, map_zero, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m, Prod.ext (by rw [← hm]; simp) hx⟩

def s (p : ℕ) : ℕ → ℤ
  | 0 => 0
  | (n + 1) => s p n + (p : ℤ) ^ (2 * n)

lemma s_formula (p n : ℕ) : ((p : ℤ) ^ 2 - 1) * s p n = (p : ℤ) ^ (2 * n) - 1 := by
  induction n with
  | zero => simp [s]
  | succ k ih =>
    simp only [s]
    rw [mul_add, ih]
    ring

end W319

open W319

theorem OMA.solution : type_of% @OMA.S_mo_454737.main := by
  intro p hp
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨ψ, hψ⟩ := exists_psi p hp0
  refine ⟨AA ψ, inferInstance, ?_, ?_⟩
  · intro a ha
    have mono : ∀ n j, n ≤ j → a j - a n ∈ pPow p (AA ψ) n := by
      intro n j hnj
      induction j, hnj using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have h1 : a (j + 1) - a j ∈ pPow p (AA ψ) n := pPow_anti p _ hj (ha j)
        have := add_mem h1 ih
        simpa using this
    have hd : ∀ n, ∃ d : CC p, p ^ n • d = (fun k => (a k).1.2 k) - (a n).1.2 := by
      intro n
      have : ∀ k, ∃ dk : ZMod (p ^ k), p ^ n • dk = (a k).1.2 k - (a n).1.2 k := by
        intro k
        rcases le_total n k with h | h
        · obtain ⟨y, hy⟩ := mono n k h
          refine ⟨y.1.2 k, ?_⟩
          have := congrArg (fun z : AA ψ => z.1.2 k) hy
          simpa using this
        · refine ⟨0, ?_⟩
          have := coord_zero ψ (a n - a k) k k le_rfl (mono k n h)
          simp only [AddSubgroup.coe_sub, Prod.snd_sub, Pi.sub_apply] at this
          rw [sub_eq_zero] at this
          simp [this]
      choose d hd using this
      exact ⟨d, funext fun k => by simpa using hd k⟩
    choose d hd using hd
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (ψ (fun k => (a k).1.2 k))
    refine ⟨⟨(q, fun k => (a k).1.2 k), (mem_AA ψ _).2 hq⟩, fun n => ?_⟩
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (ψ (d n))
    have hy0 : ((r, d n) : ℚ × CC p) ∈ (phi ψ).ker := (mem_AA ψ _).2 hr
    have hz2 : ((⟨(q, fun k => (a k).1.2 k), (mem_AA ψ _).2 hq⟩ : AA ψ) - a n
        - p ^ n • (⟨(r, d n), hy0⟩ : AA ψ)).1.2 = 0 := by
      simp [hd n]
    obtain ⟨m, hm⟩ := int_of_snd_zero ψ _ hz2
    have hz := F1 hp0 ψ hψ n m _ hm
    have hy : p ^ n • (⟨(r, d n), hy0⟩ : AA ψ) ∈ pPow p (AA ψ) n := ⟨_, rfl⟩
    have := add_mem hz hy
    simpa using this
  · intro hall
    have ha : ∀ n, (⟨(((s p (n + 1) : ℤ) : ℚ), 0), int_mem ψ (s p (n + 1))⟩ : AA ψ)
        - ⟨(((s p n : ℤ) : ℚ), 0), int_mem ψ (s p n)⟩ ∈ pOmegaPlus p (AA ψ) n := by
      intro n
      refine ⟨⟨((((p : ℤ) ^ n : ℤ) : ℚ), 0), int_mem ψ _⟩, ?_, ?_⟩
      · simp only [pOmega, SetLike.mem_coe, AddSubgroup.mem_iInf]
        intro k
        exact F1 hp0 ψ hψ k _ _ rfl
      · apply Subtype.ext
        simp only [nsmulAddMonoidHom_apply, AddSubgroup.coe_nsmul, AddSubgroup.coe_sub]
        refine Prod.ext ?_ ?_
        · simp [s]
          ring
        · simp
    obtain ⟨x, hx⟩ := hall (fun n => ⟨(((s p n : ℤ) : ℚ), 0), int_mem ψ (s p n)⟩) ha
    have key : ∀ n, ∃ m : ℤ, x.1.1 - (s p n : ℚ) = (p : ℚ) ^ n * m := by
      intro n
      obtain ⟨b, hb, hbx⟩ := hx n
      have hb0 : b.1.2 = 0 := by
        funext k
        exact coord_zero ψ b k k le_rfl ((AddSubgroup.mem_iInf.1 hb) k)
      obtain ⟨m, hm⟩ := int_of_snd_zero ψ b hb0
      refine ⟨m, ?_⟩
      have h1 := congrArg (fun z : AA ψ => z.1.1) hbx
      simp only [nsmulAddMonoidHom_apply, AddSubgroup.coe_nsmul, AddSubgroup.coe_sub, hm,
        Prod.smul_fst, Prod.fst_sub] at h1
      rw [← h1]
      simp
    obtain ⟨q, hq⟩ := key 0
    have hxq : x.1.1 = q := by simpa [s] using hq
    have hdiv : ∀ n, ((p : ℤ) ^ n) ∣ ((p : ℤ) ^ 2 - 1) * q + 1 := by
      intro n
      obtain ⟨m, hm⟩ := key n
      rw [hxq] at hm
      have hm' : q - s p n = (p : ℤ) ^ n * m := by exact_mod_cast hm
      have hsf := s_formula p n
      refine ⟨((p : ℤ) ^ 2 - 1) * m + (p : ℤ) ^ n, ?_⟩
      linear_combination ((p : ℤ) ^ 2 - 1) * hm' + hsf
    have hz : ((p : ℤ) ^ 2 - 1) * q + 1 = 0 := by
      by_contra hne
      have h1 := hdiv (((p : ℤ) ^ 2 - 1) * q + 1).natAbs
      have h2 := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 h1)
      have h3 : ((((p : ℤ) ^ 2 - 1) * q + 1).natAbs : ℤ)
          < (p : ℤ) ^ (((p : ℤ) ^ 2 - 1) * q + 1).natAbs := by
        exact_mod_cast Nat.lt_pow_self hp.one_lt
      rw [Int.abs_eq_natAbs] at h2
      omega
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hp4 : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 4 := by nlinarith
    rcases le_or_gt 0 q with h | h
    · have h5 := mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 by linarith) h
      linarith
    · have h5 := mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 by linarith)
        (show (0 : ℤ) ≤ -1 - q by omega)
      nlinarith
