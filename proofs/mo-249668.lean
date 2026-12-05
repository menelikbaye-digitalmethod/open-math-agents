import OMAStatements.S_mo_249668
import Mathlib

namespace OMA.S_mo_249668

lemma fg_cyc (X : Type) [Subsingleton X] : ∃ c : FreeGroup X, ∀ w : FreeGroup X, ∃ n : ℤ, w = c ^ n := by
  by_cases hX : Nonempty X
  · obtain ⟨x⟩ := hX
    refine ⟨FreeGroup.of x, fun w => ?_⟩
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, by simp⟩
    | of z => exact ⟨1, by rw [Subsingleton.elim z x]; simp⟩
    | inv_of z => exact ⟨-1, by rw [Subsingleton.elim z x]; simp⟩
    | mul a b ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      exact ⟨n + m, by rw [hn, hm, zpow_add]⟩
  · refine ⟨1, fun w => ⟨0, ?_⟩⟩
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of z => exact absurd ⟨z⟩ hX
    | inv_of z => exact absurd ⟨z⟩ hX
    | mul a b ha hb => simp_all

lemma free_comm {G : Type} [Group G] [IsFreeGroup G] (h : ∀ a b : G, a * b = b * a) :
    ∃ c : G, ∀ w, ∃ n : ℤ, w = c ^ n := by
  classical
  let e := IsFreeGroup.toFreeGroup (G := G)
  have hs : Subsingleton (IsFreeGroup.Generators G) := by
    refine ⟨fun x y => ?_⟩
    by_contra hne
    have h1 := h (e.symm (FreeGroup.of x)) (e.symm (FreeGroup.of y))
    have h2 : FreeGroup.of x * FreeGroup.of y = FreeGroup.of y * FreeGroup.of x := by
      have := congrArg e h1
      simpa using this
    let f : IsFreeGroup.Generators G → Equiv.Perm (Fin 3) :=
      fun z => if z = x then Equiv.swap 0 1 else Equiv.swap 1 2
    have h3 := congrArg (FreeGroup.lift f) h2
    simp only [map_mul, FreeGroup.lift_apply_of, f, if_true, if_neg (Ne.symm hne)] at h3
    revert h3
    decide
  obtain ⟨c, hc⟩ := fg_cyc (IsFreeGroup.Generators G)
  refine ⟨e.symm c, fun w => ?_⟩
  obtain ⟨n, hn⟩ := hc (e w)
  exact ⟨n, by apply e.injective; simp [hn]⟩

def uu (R : Type) [CommRing R] : Multiplicative R →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun x := ⟨!![1, x.toAdd; 0, 1], by simp [Matrix.det_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    apply Subtype.ext
    show (!![1, (x * y).toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) R) = !![1, x.toAdd; 0, 1] * !![1, y.toAdd; 0, 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma uu_inj (R : Type) [CommRing R] : Function.Injective (uu R) := by
  intro x y h
  have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) R => (g : Matrix (Fin 2) (Fin 2) R) 0 1) h
  exact (this : x.toAdd = y.toAdd)

lemma uu_zpow (R : Type) [CommRing R] (x : R) (n : ℤ) :
    (uu R (Multiplicative.ofAdd x)) ^ n = uu R (Multiplicative.ofAdd ((n : R) * x)) := by
  rw [← MonoidHom.map_zpow (uu R) (Multiplicative.ofAdd x) n]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [zsmul_eq_mul]

lemma no_free (R : Type) [CommRing R] [IsDomain R] [CharZero R] (ω : R)
    (hω : ∀ p q : ℤ, q ≠ 0 → (q : R) * ω ≠ p)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R)) (hH : H.FiniteIndex) :
    ¬ IsFreeGroup H := by
  intro hfree
  have hi : H.index ≠ 0 := hH.index_ne_zero
  obtain ⟨m, hm, _, hmH⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi (uu R (Multiplicative.ofAdd 1))
  obtain ⟨k, hk, _, hkH⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi (uu R (Multiplicative.ofAdd ω))
  let a : H := ⟨_, hmH⟩
  let b : H := ⟨_, hkH⟩
  have hab : a * b = b * a := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, a, b, ← map_pow, ← map_mul, mul_comm]
  have hc : ∀ x ∈ ({a, b} : Set H), ∀ y ∈ ({a, b} : Set H), x * y = y * x := by
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | exact hab | exact hab.symm
  letI : CommGroup (Subgroup.closure ({a, b} : Set H)) := Subgroup.closureCommGroupOfComm hc
  haveI : IsFreeGroup (Subgroup.closure ({a, b} : Set H)) := subgroupIsFreeOfIsFree _
  obtain ⟨c, hcc⟩ := free_comm (G := Subgroup.closure ({a, b} : Set H)) (fun x y => mul_comm x y)
  have haS : a ∈ Subgroup.closure ({a, b} : Set H) := Subgroup.subset_closure (by simp)
  have hbS : b ∈ Subgroup.closure ({a, b} : Set H) := Subgroup.subset_closure (by simp)
  obtain ⟨i, hi'⟩ := hcc ⟨a, haS⟩
  obtain ⟨j, hj'⟩ := hcc ⟨b, hbS⟩
  have key : (⟨a, haS⟩ : Subgroup.closure ({a, b} : Set H)) ^ j = (⟨b, hbS⟩ : Subgroup.closure ({a, b} : Set H)) ^ i := by
    rw [hi', hj', ← zpow_mul, ← zpow_mul, mul_comm]
  have key2 : a ^ j = b ^ i := by
    have := congrArg (fun s : Subgroup.closure ({a, b} : Set H) => ((s : H) : Matrix.SpecialLinearGroup (Fin 2) R)) key
    apply Subtype.ext
    simpa using this
  have key3 : (uu R (Multiplicative.ofAdd 1)) ^ ((m : ℤ) * j) = (uu R (Multiplicative.ofAdd ω)) ^ ((k : ℤ) * i) := by
    have := congrArg (fun s : H => (s : Matrix.SpecialLinearGroup (Fin 2) R)) key2
    simp only [a, b, Subgroup.coe_zpow] at this
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact this
  rw [uu_zpow, uu_zpow] at key3
  have key4 := congrArg Multiplicative.toAdd (uu_inj R key3)
  simp only [toAdd_ofAdd, zsmul_eq_mul, mul_one] at key4
  have hi0 : i ≠ 0 := by
    rintro rfl
    have h1 : a = 1 := by
      have := congrArg Subtype.val hi'
      simpa using this
    have h2 : (uu R (Multiplicative.ofAdd 1)) ^ ((m : ℕ) : ℤ) = uu R (Multiplicative.ofAdd 0) := by
      have := congrArg (fun s : H => (s : Matrix.SpecialLinearGroup (Fin 2) R)) h1
      rw [zpow_natCast]
      simp only [a] at this
      rw [this]
      exact (map_one (uu R)).symm
    rw [uu_zpow] at h2
    have h4 := congrArg Multiplicative.toAdd (uu_inj R h2)
    simp only [toAdd_ofAdd, zsmul_eq_mul, mul_one] at h4
    have : (m : R) = 0 := by exact_mod_cast h4
    have : m = 0 := by exact_mod_cast this
    omega
  apply hω ((m : ℤ) * j) ((k : ℤ) * i) (mul_ne_zero (by exact_mod_cast hk.ne') hi0)
  rw [key4]

lemma exists_irr (K : Type) [Field K] [NumberField K] (h2 : 2 ≤ Module.finrank ℚ K) :
    ∃ ω : NumberField.RingOfIntegers K, ∀ p q : ℤ, q ≠ 0 → (q : NumberField.RingOfIntegers K) * ω ≠ p := by
  by_contra hcon
  push_neg at hcon
  have : Module.finrank ℚ K = 1 := by
    rw [finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero]
    intro x
    obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨pa, qa, hqa, ha⟩ := hcon a
    obtain ⟨pb, qb, hqb, hb'⟩ := hcon b
    have hpb : pb ≠ 0 := by
      rintro rfl
      have : (qb : NumberField.RingOfIntegers K) * b = 0 := by simpa using hb'
      rcases mul_eq_zero.mp this with h | h
      · exact hqb (by exact_mod_cast h)
      · exact hb0 h
    have ha' : (qa : K) * algebraMap _ K a = pa := by
      have := congrArg (algebraMap (NumberField.RingOfIntegers K) K) ha
      simpa using this
    have hb'' : (qb : K) * algebraMap _ K b = pb := by
      have := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hb'
      simpa using this
    refine ⟨((pa : ℚ) / qa) / ((pb : ℚ) / qb), ?_⟩
    rw [← hx]
    have hqa' : (qa : K) ≠ 0 := by exact_mod_cast hqa
    have hqb' : (qb : K) ≠ 0 := by exact_mod_cast hqb
    have hpb' : (pb : K) ≠ 0 := by exact_mod_cast hpb
    have hbK : algebraMap (NumberField.RingOfIntegers K) K b ≠ 0 := by
      intro h; apply hpb'; rw [← hb'', h, mul_zero]
    have e1 : algebraMap (NumberField.RingOfIntegers K) K a = (pa : K) / qa := by
      rw [eq_div_iff hqa']; linear_combination ha'
    have e2 : algebraMap (NumberField.RingOfIntegers K) K b = (pb : K) / qb := by
      rw [eq_div_iff hqb']; linear_combination hb''
    rw [e1, e2, Rat.smul_def]
    push_cast
    rw [mul_one]
  omega

end OMA.S_mo_249668

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249668.main) := by
  intro h
  rcases h with ⟨H, hH, hf⟩ | ⟨K, _, _, h2, H, hH, hf⟩
  · refine OMA.S_mo_249668.no_free GaussianInt (Zsqrtd.mk 0 1) ?_ H hH hf
    intro p q hq h
    have := congrArg Zsqrtd.im h
    simp at this
    exact hq this
  · obtain ⟨ω, hω⟩ := OMA.S_mo_249668.exists_irr K h2
    exact OMA.S_mo_249668.no_free _ ω hω H hH hf
