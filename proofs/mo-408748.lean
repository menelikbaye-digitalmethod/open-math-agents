import OMAStatements.S_mo_408748
import Mathlib

namespace OMA.S_mo_408748

section
variable (p n : ℕ) [Fact p.Prime] (hn : 1 < n)

/-- A coefficient function viewed as a power series. -/
def mkS {m : ℕ} (g : (Fin 2 →₀ ℕ) → ZMod m) : Series m := g

theorem coeff_mkS {m : ℕ} (g : (Fin 2 →₀ ℕ) → ZMod m) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (mkS g) = g d := rfl

theorem red_coeff (v : Series (p ^ n)) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (reduction p n hn v) =
      ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) (MvPowerSeries.coeff d v) := by
  simp [reduction]

theorem red_surj : Function.Surjective (reduction p n hn) := by
  intro g
  have hs : Function.Surjective (ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p)) :=
    ZMod.castHom_surjective _
  refine ⟨mkS (fun d => (hs (MvPowerSeries.coeff d g)).choose), ?_⟩
  ext d
  rw [red_coeff p n hn, coeff_mkS]
  exact (hs (MvPowerSeries.coeff d g)).choose_spec

theorem zmod_key (c : ZMod (p ^ n)) (h : (p : ZMod (p ^ n)) * c = 0) :
    ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) c = 0 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = (k : ZMod (p ^ n)) := ⟨c.val, (ZMod.natCast_zmod_val c).symm⟩
  rw [map_natCast, ZMod.natCast_eq_zero_iff]
  have h' : ((p * k : ℕ) : ZMod (p ^ n)) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h2 : p * (p * p ^ j) ∣ p * k := by
    have e : p ^ (j + 2) = p * (p * p ^ j) := by ring
    rwa [e] at h'
  have h3 := Nat.dvd_of_mul_dvd_mul_left hp h2
  exact (Dvd.intro _ rfl).trans h3

theorem zmod_ker (c : ZMod (p ^ n))
    (h : ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) c = 0) :
    ∃ c' : ZMod (p ^ n), c = (p : ZMod (p ^ n)) * c' := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = (k : ZMod (p ^ n)) := ⟨c.val, (ZMod.natCast_zmod_val c).symm⟩
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨j, rfl⟩ := h
  exact ⟨(j : ZMod (p ^ n)), by push_cast; rfl⟩

theorem red_p (v : Series (p ^ n)) (h : (p : Series (p ^ n)) * v = 0) :
    reduction p n hn v = 0 := by
  ext d
  rw [red_coeff p n hn, map_zero]
  apply zmod_key p n hn
  have := congrArg (MvPowerSeries.coeff d) h
  rw [← nsmul_eq_mul, map_nsmul, map_zero, nsmul_eq_mul] at this
  exact this

theorem ker_nil (f : Series (p ^ n)) (h : reduction p n hn f = 0) : f ^ n = 0 := by
  have hc : ∀ d, ∃ c' : ZMod (p ^ n), MvPowerSeries.coeff d f = (p : ZMod (p ^ n)) * c' := by
    intro d
    apply zmod_ker p n hn
    rw [← red_coeff p n hn, h, map_zero]
  choose g hg using hc
  have hf : f = (p : ZMod (p ^ n)) • mkS g := by
    ext d
    rw [hg d, map_smul, smul_eq_mul, coeff_mkS]
  rw [hf, smul_pow]
  have : (p : ZMod (p ^ n)) ^ n = 0 := by
    have := ZMod.natCast_self (p ^ n)
    push_cast at this
    exact this
  rw [this, zero_smul]

theorem ker_le (P : Ideal (Series (p ^ n))) [hP : P.IsPrime] :
    RingHom.ker (reduction p n hn) ≤ P := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  have := ker_nil p n hn f hf
  exact hP.mem_of_pow_mem n (this ▸ P.zero_mem)

theorem prime_comap (P : Ideal (Series (p ^ n))) [hP : P.IsPrime] :
    ∃ q : Ideal (Series p), q.IsPrime ∧ ∀ a, a ∈ P ↔ reduction p n hn a ∈ q := by
  refine ⟨P.map (reduction p n hn),
    Ideal.map_isPrime_of_surjective (red_surj p n hn) (ker_le p n hn P), fun a => ?_⟩
  constructor
  · intro ha
    exact Ideal.mem_map_of_mem _ ha
  · intro ha
    rw [Ideal.mem_map_iff_of_surjective _ (red_surj p n hn)] at ha
    obtain ⟨x, hx, hxa⟩ := ha
    have hk : a - x ∈ RingHom.ker (reduction p n hn) := by
      rw [RingHom.mem_ker, map_sub, hxa, sub_self]
    have := P.add_mem (ker_le p n hn P hk) hx
    simpa using this

theorem part1 (M : Type*) [AddCommGroup M] [Module (Series (p ^ n)) M]
    [Module.Finite (Series (p ^ n)) M] :
    Relation.ReflTransGen (PrimeStep (reduction p n hn))
      (⊥ : Submodule (Series (p ^ n)) M) ⊤ := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  refine WellFoundedGT.induction_top ⟨⊥, Relation.ReflTransGen.refl⟩ ?_
  intro N hN hs
  have := Submodule.Quotient.nontrivial_iff.mpr hN
  obtain ⟨P, hP⟩ := associatedPrimes.nonempty (Series (p ^ n)) (M ⧸ N)
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
  obtain ⟨hP, x, rfl⟩ := hP
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  have hxN : x ∉ N := fun h ↦ hP.ne_top (by rw [show N.mkQ x = 0 by simpa]; simp)
  obtain ⟨q, hq, hqa⟩ := prime_comap p n hn _ (hP := hP)
  refine ⟨N ⊔ Submodule.span _ {x}, by simpa using hxN, hs.tail ⟨x, q, hq, rfl, fun a => ?_⟩⟩
  rw [← hqa a, Submodule.mem_colon_singleton, Submodule.mem_bot, Submodule.mkQ_apply,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

theorem inj_Xpow : Function.Injective (fun k : ℕ => (MvPowerSeries.X 0 : Series p) ^ k) := by
  classical
  intro k j h
  have h' := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) k)) h
  simp only [MvPowerSeries.coeff_X_pow] at h'
  by_contra hne
  rw [if_pos trivial, if_neg] at h'
  · exact one_ne_zero h'
  · intro he
    exact hne (Finsupp.single_injective 0 he)

theorem part2 : (letI := (reduction p n hn).toAlgebra
     Module.Finite (Series (p ^ n)) (Series p) ∧
       ¬ HasElementaryForm (Series (p ^ n)) (Series p)) := by
  let _ : Algebra (Series (p ^ n)) (Series p) := (reduction p n hn).toAlgebra
  have hsmul : ∀ (a : Series (p ^ n)) (d : Series p), a • d = reduction p n hn a * d :=
    fun a d => rfl
  have : Infinite (Series p) := Infinite.of_injective _ (inj_Xpow p)
  have : IsDomain (Series p) := NoZeroDivisors.to_isDomain _
  refine ⟨Module.Finite.of_surjective (Algebra.linearMap (Series (p ^ n)) (Series p))
    (red_surj p n hn), ?_⟩
  rintro ⟨r, s, P, e, hPe, f, hker, hcoker⟩
  have hp0 : reduction p n hn (p : Series (p ^ n)) = 0 := by
    rw [map_natCast, ← map_natCast (algebraMap (ZMod p) (Series p)), ZMod.natCast_self, map_zero]
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have hex : ∀ i, ∃ a ∈ P i, reduction p n hn a ≠ 0 := by
      intro i
      have := (hPe i).1
      by_contra hcon
      simp only [not_exists, not_and, ne_eq, not_not] at hcon
      have hle : P i ≤ RingHom.ker (reduction p n hn) :=
        fun a ha => RingHom.mem_ker.mpr (hcon a ha)
      have heq : P i = RingHom.ker (reduction p n hn) := le_antisymm hle (ker_le p n hn (P i))
      have hmin : RingHom.ker (reduction p n hn) ∈ minimalPrimes (Series (p ^ n)) := by
        refine ⟨⟨RingHom.ker_isPrime _, bot_le⟩, fun q hq _ => ?_⟩
        have := hq.1
        exact ker_le p n hn q
      have h0 : (P i).height = 0 := by
        rw [Ideal.height_eq_zero_iff, heq]
        exact hmin
      have h1 := (hPe i).2.1
      rw [h0] at h1
      exact zero_ne_one h1
    choose a ha hρ using hex
    let b : Series (p ^ n) := ∏ i, a i ^ e i
    have hb : reduction p n hn b ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => by rw [map_pow]; exact pow_ne_zero _ (hρ i))
    have hbt : ∀ t : (Fin 0 → Series (p ^ n)) × ((i : Fin s) → Series (p ^ n) ⧸ (P i) ^ (e i)),
        b • t = 0 := by
      intro t
      refine Prod.ext (Subsingleton.elim _ _) ?_
      funext i
      change b • t.2 i = 0
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (t.2 i)
      have hbmem : b ∈ P i ^ e i :=
        Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
          (Ideal.pow_mem_pow (ha i) (e i))
      rw [← hy, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ hbmem
    have hk : ∀ k : ℕ, b • ((MvPowerSeries.X 0 : Series p) ^ k) ∈ LinearMap.ker f := by
      intro k
      rw [LinearMap.mem_ker, map_smul, hbt]
    have hinj : Function.Injective
        (fun k : ℕ => (⟨b • ((MvPowerSeries.X 0 : Series p) ^ k), hk k⟩ : LinearMap.ker f)) := by
      intro k j h
      have h' := congrArg Subtype.val h
      simp only [hsmul] at h'
      exact inj_Xpow p (mul_left_cancel₀ hb h')
    have := hker
    have : Infinite (LinearMap.ker f) := Infinite.of_injective _ hinj
    exact not_finite (LinearMap.ker f)
  · let i0 : Fin r := ⟨0, hr⟩
    let π : ((Fin r → Series (p ^ n)) × ((i : Fin s) → Series (p ^ n) ⧸ (P i) ^ (e i)))
        →ₗ[Series (p ^ n)] Series p :=
      (Algebra.linearMap (Series (p ^ n)) (Series p)) ∘ₗ (LinearMap.proj i0) ∘ₗ
        (LinearMap.fst _ _ _)
    have hπ : ∀ t, π t = reduction p n hn (t.1 i0) := fun t => rfl
    have hle : LinearMap.range f ≤ LinearMap.ker π := by
      rintro _ ⟨d, rfl⟩
      rw [LinearMap.mem_ker, hπ]
      apply red_p p n hn
      have h1 : (p : Series (p ^ n)) • d = 0 := by rw [hsmul, hp0, zero_mul]
      have h2 : (p : Series (p ^ n)) • f d = 0 := by rw [← map_smul, h1, map_zero]
      have h3 := congrFun (congrArg Prod.fst h2) i0
      simpa using h3
    have hsurj : Function.Surjective ((LinearMap.range f).liftQ π hle) := by
      intro d
      obtain ⟨a, rfl⟩ := red_surj p n hn d
      refine ⟨Submodule.Quotient.mk (fun _ => a, 0), ?_⟩
      rw [Submodule.liftQ_apply, hπ]
    have := hcoker
    have : Finite (Series p) := Finite.of_surjective _ hsurj
    exact not_finite (Series p)

end

end OMA.S_mo_408748

theorem OMA.solution : type_of% @OMA.S_mo_408748.main := by
  intro p n _ hn
  exact ⟨fun M _ _ _ => OMA.S_mo_408748.part1 p n hn M, OMA.S_mo_408748.part2 p n hn⟩
