import OMAStatements.S_mo_413077
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

open scoped DirectSum
open Submodule.IsPrincipal

namespace OMA.S_mo_413077

variable {R : Type*} [CommRing R] [IsPrincipalIdealRing R]

/-- Choose a factorization whose remaining pair generates the unit ideal. -/
private theorem primitivePair (a b : R) :
    ∃ d p q : R, a = d * p ∧ b = d * q ∧ IsCoprime p q := by
  let S : Set (Ideal R) :=
    {I | ∃ d p q : R, a = d * p ∧ b = d * q ∧ I = Ideal.span {p, q}}
  have hS : S.Nonempty := ⟨Ideal.span {a, b}, 1, a, b, by simp⟩
  obtain ⟨I, ⟨d, p, q, ha, hb, hI⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S hS
  let g := generator I
  have hp : p ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  have hq : q ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  obtain ⟨p', hp'⟩ := (mem_iff_generator_dvd I).mp hp
  obtain ⟨q', hq'⟩ := (mem_iff_generator_dvd I).mp hq
  let J : Ideal R := Ideal.span {p', q'}
  have hpJ : p' ∈ J := Ideal.subset_span (by simp)
  have hqJ : q' ∈ J := Ideal.subset_span (by simp)
  have hIJ : I ≤ J := by
    rw [hI, Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hp'.symm ▸ J.mul_mem_left g hpJ
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact hq'.symm ▸ J.mul_mem_left g hqJ
  have hJS : J ∈ S := ⟨d * g, p', q', by rw [ha, hp', mul_assoc],
    by rw [hb, hq', mul_assoc], rfl⟩
  have hIJ' : J = I := hIJ.eq_of_not_lt' (hmax J hJS)
  -- The maximality of I forces its generator to be a multiple of its square.
  obtain ⟨r, hr⟩ := (mem_iff_generator_dvd I).mp (hIJ' ▸ hpJ)
  obtain ⟨s, hs⟩ := (mem_iff_generator_dvd I).mp (hIJ' ▸ hqJ)
  have hsq : I ≤ Ideal.span {g * g} := by
    rw [hI, Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Ideal.mem_span_singleton.mpr ⟨r, by rw [hp', hr, mul_assoc]⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact Ideal.mem_span_singleton.mpr ⟨s, by rw [hq', hs, mul_assoc]⟩
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (hsq (generator_mem I))
  let e := g * t
  have heg : e * g = g := by
    calc
      e * g = g * g * t := by dsimp [e]; ring
      _ = g := ht.symm
  have hee : e * e = e := by
    calc
      e * e = (e * g) * t := (mul_assoc e g t).symm
      _ = e := by rw [heg]
  have hep : e * p = p := by rw [hp', ← mul_assoc, heg]
  have heq : e * q = q := by rw [hq', ← mul_assoc, heg]
  -- The complementary idempotent makes the pair primitive and is killed by the new factor.
  refine ⟨d * e, p + (1 - e), q, ?_, ?_, ?_⟩
  · rw [ha, mul_assoc, mul_add, hep, mul_sub, mul_one, hee, sub_self, add_zero]
  · rw [hb, mul_assoc, heq]
  let K : Ideal R := Ideal.span {p + (1 - e), q}
  have hpK : p + (1 - e) ∈ K := Ideal.subset_span (by simp)
  have hqK : q ∈ K := Ideal.subset_span (by simp)
  have hpK' : p ∈ K := by
    have he := K.mul_mem_left e hpK
    rwa [mul_add, hep, mul_sub, mul_one, hee, sub_self, add_zero] at he
  have hIK : I ≤ K := by
    rw [hI, Ideal.span_le]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hpK'
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact hqK
  have heK : e ∈ K := hIK (by
    rw [show e = t * g by exact mul_comm _ _]
    exact I.smul_mem t (generator_mem I))
  have h1 : (1 : R) ∈ K := by
    have h := K.add_mem (K.sub_mem hpK hpK') heK
    convert h using 1
    ring
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h1
  exact ⟨u, v, huv⟩

/-- A change of coordinates takes a pair to a generator and zero. -/
private theorem reducePair (a b : R) :
    ∃ (d : R) (E : (R × R) ≃ₗ[R] (R × R)), E (a, b) = (d, 0) := by
  obtain ⟨d, p, q, rfl, rfl, u, v, huv⟩ := primitivePair a b
  let E : (R × R) ≃ₗ[R] (R × R) :=
    { toFun := fun x => (u * x.1 + v * x.2, -q * x.1 + p * x.2)
      invFun := fun x => (p * x.1 - v * x.2, q * x.1 + u * x.2)
      left_inv := by
        intro x
        apply Prod.ext
        · change p * (u * x.1 + v * x.2) - v * (-q * x.1 + p * x.2) = x.1
          calc
            _ = (u * p + v * q) * x.1 := by ring
            _ = _ := by rw [huv, one_mul]
        · change q * (u * x.1 + v * x.2) + u * (-q * x.1 + p * x.2) = x.2
          calc
            _ = (u * p + v * q) * x.2 := by ring
            _ = _ := by rw [huv, one_mul]
      right_inv := by
        intro x
        apply Prod.ext
        · change u * (p * x.1 - v * x.2) + v * (q * x.1 + u * x.2) = x.1
          calc
            _ = (u * p + v * q) * x.1 := by ring
            _ = _ := by rw [huv, one_mul]
        · change -q * (p * x.1 - v * x.2) + p * (q * x.1 + u * x.2) = x.2
          calc
            _ = (u * p + v * q) * x.2 := by ring
            _ = _ := by rw [huv, one_mul]
      map_add' := by
        intro x y
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := by
        intro c x
        apply Prod.ext
        · change u * (c * x.1) + v * (c * x.2) = c * (u * x.1 + v * x.2)
          ring
        · change -q * (c * x.1) + p * (c * x.2) = c * (-q * x.1 + p * x.2)
          ring }
  refine ⟨d, E, Prod.ext ?_ ?_⟩
  · change u * (d * p) + v * (d * q) = d
    calc
      _ = d * (u * p + v * q) := by ring
      _ = _ := by rw [huv, mul_one]
  · change -q * (d * p) + p * (d * q) = 0
    ring

private def splitFirst (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R) where
  toEquiv := (Fin.consEquiv (fun _ : Fin (n + 1) => R)).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem reduceVector (n : ℕ) (x : Fin (n + 1) → R) :
    ∃ (d : R) (E : (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R)), E x = (d, 0) := by
  induction n with
  | zero =>
    exact ⟨x 0, splitFirst R 0, Prod.ext (by rfl) (Subsingleton.elim _ _)⟩
  | succ n ih =>
    obtain ⟨b, T, hT⟩ := ih (fun i => x i.succ)
    obtain ⟨d, P, hP⟩ := reducePair (x 0) b
    let idR := LinearEquiv.refl R R
    let idTail := LinearEquiv.refl R (Fin n → R)
    let A := LinearEquiv.prodAssoc R R R (Fin n → R)
    let E := ((((splitFirst R (n + 1)).trans (idR.prodCongr T)).trans A.symm).trans
      (P.prodCongr idTail)).trans (A.trans (idR.prodCongr (splitFirst R n).symm))
    refine ⟨d, E, ?_⟩
    have h : T (fun i => x i.succ) = (b, 0) := hT
    have hz : (splitFirst R n).symm (0, 0) = 0 := (splitFirst R n).symm.map_zero
    change ( (P (x 0, (T (fun i => x i.succ)).1)).1,
      (splitFirst R n).symm ((P (x 0, (T (fun i => x i.succ)).1)).2,
        (T (fun i => x i.succ)).2)) = (d, 0)
    rw [h, hP, hz]

/-- Pick a relation that generates a maximal image under linear forms. -/
private theorem maximalImage {F : Type*} [AddCommGroup F] [Module R F]
    (N : Submodule R F) :
    ∃ (f : F →ₗ[R] R) (a : R) (x : F), x ∈ N ∧ f x = a ∧
      N.map f = Ideal.span {a} ∧ (∀ g : F →ₗ[R] R, ¬N.map f < N.map g) ∧
      ∀ g : F →ₗ[R] R, a ∣ g x := by
  let S := Set.range fun f : F →ₗ[R] R => N.map f
  obtain ⟨I, ⟨f, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S
      ⟨N.map 0, 0, rfl⟩
  let a := generator (N.map f)
  obtain ⟨x, hx, hfx⟩ := Submodule.mem_map.mp (generator_mem (N.map f))
  have hf : N.map f = Ideal.span {a} := (Ideal.span_singleton_generator _).symm
  have hmax' (g : F →ₗ[R] R) : ¬N.map f < N.map g := hmax _ ⟨g, rfl⟩
  refine ⟨f, a, x, hx, hfx, hf, hmax', fun g => ?_⟩
  let d := IsBezout.gcd a (g x)
  obtain ⟨s, t, hst⟩ := IsBezout.gcd_eq_sum a (g x)
  let h : F →ₗ[R] R := s • f + t • g
  have hd : d ∈ N.map h := ⟨x, hx, by
    change s * f x + t * g x = d
    rw [hfx]
    exact hst⟩
  have hle : (Ideal.span {d} : Ideal R) ≤ N.map h :=
    (Ideal.span_singleton_le_iff_mem _).mpr hd
  have had : N.map f ≤ (Ideal.span {d} : Ideal R) := by
    rw [hf, Ideal.span_singleton_le_span_singleton]
    exact IsBezout.gcd_dvd_left _ _
  have heq := (had.trans hle).eq_of_not_lt' (hmax' h)
  apply Ideal.mem_span_singleton.mp
  rw [← hf, ← heq]
  exact hle (Ideal.mem_span_singleton.mpr (IsBezout.gcd_dvd_right _ _))

private theorem diagonalize (n : ℕ) (N : Submodule R (Fin n → R)) :
    ∃ (I : Fin n → Ideal R) (E : (Fin n → R) ≃ₗ[R] (Fin n → R)),
      N.map E.toLinearMap = Submodule.pi Set.univ I := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, LinearEquiv.refl _ _, Submodule.ext fun x => ?_⟩
    rw [Subsingleton.elim x 0]
    simp
  | succ n ih =>
    obtain ⟨f, a, x, hx, hfx, hf, hmax, hdvd⟩ := maximalImage N
    obtain ⟨d, E, hE⟩ := reduceVector n x
    -- After moving x onto the first axis, that coordinate still has a maximal image.
    let g := (LinearMap.fst R R (Fin n → R)).comp E.toLinearMap
    have hgx : g x = d := congrArg Prod.fst hE
    have had : a ∣ d := hgx ▸ hdvd g
    have hxa : x = d • E.symm (1, 0) := E.injective (by rw [hE, map_smul, E.apply_symm_apply]; simp)
    have hda : d ∣ a := ⟨f (E.symm (1, 0)), by rw [← hfx, hxa, map_smul]; rfl⟩
    let J : Ideal R := Ideal.span {d}
    have hJ : N.map f = J := hf.trans <| le_antisymm
      (Ideal.span_singleton_le_span_singleton.mpr hda)
      (Ideal.span_singleton_le_span_singleton.mpr had)
    have hImg : N.map g = J := by
      have hle : J ≤ N.map g :=
        (Ideal.span_singleton_le_iff_mem _).mpr ⟨x, hx, hgx⟩
      exact ((hJ.le.trans hle).eq_of_not_lt' (hmax g)).trans hJ
    let P := N.map E.toLinearMap
    let T := P.comap (LinearMap.inr R R (Fin n → R))
    have hline (r : R) (hr : r ∈ J) : (r, 0) ∈ P := by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      have hp : (d, 0) ∈ P := ⟨x, hx, hE⟩
      have h := P.smul_mem c hp
      change (c * d, c • (0 : Fin n → R)) ∈ P at h
      simpa [mul_comm] using h
    have hP : P = Submodule.prod J T := by
      ext z
      rw [Submodule.mem_prod]
      constructor
      · intro hz
        have hz₁ : z.1 ∈ J := by
          rw [← hImg]
          obtain ⟨y, hy, rfl⟩ := hz
          exact ⟨y, hy, rfl⟩
        refine ⟨hz₁, ?_⟩
        change (0, z.2) ∈ P
        have hsub : z - (z.1, 0) = (0, z.2) := Prod.ext (by simp) (by simp)
        exact hsub ▸ P.sub_mem hz (hline _ hz₁)
      · rintro ⟨hz₁, hz₂⟩
        change (0, z.2) ∈ P at hz₂
        have hadd : (z.1, 0) + (0, z.2) = z := Prod.ext (by simp) (by simp)
        exact hadd ▸ P.add_mem (hline _ hz₁) hz₂
    obtain ⟨I, U, hU⟩ := ih T
    let V := (E.trans ((LinearEquiv.refl R R).prodCongr U)).trans (splitFirst R n).symm
    refine ⟨Fin.cons J I, V, Submodule.ext fun z => ?_⟩
    change z ∈ N.map V.toLinearMap ↔ z ∈ Submodule.pi Set.univ (Fin.cons J I)
    rw [Submodule.mem_map_equiv, Submodule.mem_pi, Fin.forall_fin_succ]
    simp only [Set.mem_univ, true_implies, Fin.cons_zero, Fin.cons_succ]
    change E.symm (z 0, U.symm (fun i => z i.succ)) ∈ N ↔ z 0 ∈ J ∧ ∀ i, z i.succ ∈ I i
    rw [← Submodule.mem_map_equiv N (e := E)]
    change (z 0, U.symm (fun i => z i.succ)) ∈ P ↔ _
    rw [hP, Submodule.mem_prod]
    have htail : U.symm (fun i => z i.succ) ∈ T ↔
        (fun i => z i.succ) ∈ Submodule.pi Set.univ I := by
      rw [← Submodule.mem_map_equiv T (e := U), hU]
    change (z 0 ∈ J ∧ U.symm (fun i => z i.succ) ∈ T) ↔ _
    rw [htail]
    simp [Submodule.mem_pi]

end OMA.S_mo_413077

open OMA.S_mo_413077 in
theorem OMA.solution : type_of% @OMA.S_mo_413077.main := by
  classical
  intro R _ _ M _ _ _
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨I, E, hE⟩ := diagonalize n (LinearMap.ker f)
  refine ⟨n, I, ⟨?_⟩⟩
  exact ((f.quotKerEquivOfSurjective hf).symm.trans
    (Submodule.Quotient.equiv _ _ E hE)).trans
    ((Submodule.quotientPi I).trans
      (DirectSum.linearEquivFunOnFintype R (Fin n) (fun i => R ⧸ I i)).symm)
