import OMAStatements.S_mo_237035
import Mathlib

namespace OMA.W277

lemma pid_of_inj {R : Type*} [CommRing R] (θ : R →+* ℚ) (hθ : Function.Injective θ) :
    IsPrincipalIdealRing R := by
  constructor
  intro I
  let Z : Ideal ℤ := I.comap (Int.castRingHom R)
  have hZ : Z.IsPrincipal := IsPrincipalIdealRing.principal Z
  set n := Submodule.IsPrincipal.generator Z with hn
  have hnZ : n ∈ Z := Submodule.IsPrincipal.generator_mem Z
  refine ⟨⟨(n : R), le_antisymm ?_ ?_⟩⟩
  · intro x hx
    set q := θ x with hq
    set A := Int.gcdA q.num (q.den : ℤ)
    set B := Int.gcdB q.num (q.den : ℤ)
    have hgcd : (1 : ℤ) = q.num * A + (q.den : ℤ) * B := by
      have h := Int.gcd_eq_gcd_ab q.num (q.den : ℤ)
      have h2 : Int.gcd q.num (q.den : ℤ) = 1 := by
        simpa [Int.gcd] using q.reduced
      rw [h2] at h
      exact_mod_cast h
    have hgcdQ : (1 : ℚ) = (q.num : ℚ) * A + (q.den : ℚ) * B := by exact_mod_cast hgcd
    have hqd : (q.num : ℚ) = q * q.den := by
      have h := Rat.num_div_den q
      have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      field_simp at h
      linarith
    have h1 : ((q.den : ℤ) : R) * x = ((q.num : ℤ) : R) := by
      apply hθ
      simp only [map_mul, map_intCast]
      rw [← hq, hqd]; push_cast; ring
    have hmem : q.num ∈ Z := by
      show ((q.num : ℤ) : R) ∈ I
      rw [← h1]
      exact I.mul_mem_left _ hx
    obtain ⟨k, hk⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator Z).mp hmem
    rw [Ideal.mem_span_singleton]
    refine ⟨(k : R) * ((A : R) * x + (B : R)), ?_⟩
    apply hθ
    simp only [map_mul, map_add, map_intCast]
    rw [← hq]
    have hk' : (q.num : ℚ) = (k : ℚ) * n := by
      rw [hk, ← hn, smul_eq_mul]; push_cast; ring
    have : (n : ℚ) * (k * (A * q + B)) = q.num * (A * q + B) := by rw [hk']; ring
    rw [this, hqd]
    linear_combination q * hgcdQ + (q * A) * hqd
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hnZ

lemma end_formula (a : AddSubgroup ℚ) (φ : AddMonoid.End a) (a0 x : a) (h : (a0 : ℚ) ≠ 0) :
    ((φ x : a) : ℚ) = ((φ a0 : a) : ℚ) / a0 * x := by
  set t : ℚ := (x : ℚ) / a0 with ht
  have hx : (x : ℚ) = t * a0 := by rw [ht]; field_simp
  have hd : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have htd : (t.num : ℚ) = t * t.den := by
    have h := Rat.num_div_den t
    field_simp at h
    linarith
  have h1 : ((t.den : ℤ) • x : a) = (t.num • a0 : a) := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul]
    rw [hx, htd]; push_cast; ring
  have h2 := congrArg (fun v : a => ((φ v : a) : ℚ)) h1
  simp only [map_zsmul, AddSubgroup.coe_zsmul, zsmul_eq_mul] at h2
  push_cast at h2
  rw [htd] at h2
  have : ((φ x : a) : ℚ) = t * ((φ a0 : a) : ℚ) := by
    have := mul_left_cancel₀ hd (by linear_combination h2 : (t.den : ℚ) * ((φ x : a) : ℚ) = t.den * (t * ((φ a0 : a) : ℚ)))
    exact this
  rw [this, hx, ht]
  field_simp

end OMA.W277

theorem OMA.solution : type_of% @OMA.S_mo_237035.main := by
  intro a ha
  intro center
  obtain ⟨a0, ha0⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero).mp ha
  have ha0' : (a0 : ℚ) ≠ 0 := fun h => ha0 (Subtype.ext h)
  let θ : Subring.center (AddMonoid.End a) →+* ℚ :=
    { toFun := fun φ => (((φ : AddMonoid.End a) a0 : a) : ℚ) / a0
      map_one' := by
        show ((a0 : a) : ℚ) / a0 = 1
        exact div_self ha0'
      map_mul' := by
        intro φ ψ
        show (((φ : AddMonoid.End a) ((ψ : AddMonoid.End a) a0) : a) : ℚ) / a0 = _
        rw [OMA.W277.end_formula a _ a0 _ ha0']
        field_simp
      map_zero' := by
        show (((0 : AddMonoid.End a) a0 : a) : ℚ) / a0 = 0
        simp
      map_add' := by
        intro φ ψ
        show ((((φ : AddMonoid.End a) + (ψ : AddMonoid.End a)) a0 : a) : ℚ) / a0 = _
        show (((((φ : AddMonoid.End a) a0 : a) + ((ψ : AddMonoid.End a) a0 : a) : a) : ℚ)) / a0 = _
        rw [AddSubgroup.coe_add, add_div] }
  have hθ : Function.Injective θ := by
    intro φ ψ h
    have h' : (((φ : AddMonoid.End a) a0 : a) : ℚ) / a0 = (((ψ : AddMonoid.End a) a0 : a) : ℚ) / a0 := h
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    have e1 := OMA.W277.end_formula a (φ : AddMonoid.End a) a0 x ha0'
    have e2 := OMA.W277.end_formula a (ψ : AddMonoid.End a) a0 x ha0'
    rw [h'] at e1
    exact e1.trans e2.symm
  exact ⟨hθ.isDomain θ, OMA.W277.pid_of_inj θ hθ⟩
