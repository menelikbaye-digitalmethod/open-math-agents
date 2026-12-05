import OMAStatements.S_mo_355170
import Mathlib

namespace OMA.P_mo_355170

private theorem iter_map_zero {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    (T : Derivation K B B) (m : ℕ) : (T^[m]) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

private theorem iter_add {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    (T : Derivation K B B) (m : ℕ) (f g : B) :
    (T^[m]) (f + g) = (T^[m]) f + (T^[m]) g := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih, map_add]

private theorem iter_mul {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    (T : Derivation K B B) : ∀ m a b : ℕ, ∀ f g : B,
      a + b = m → (T^[a]) f = 0 → (T^[b]) g = 0 → (T^[m]) (f * g) = 0
  | 0, 0, _, f, _, _, hf, _ => by change f = 0 at hf; simp [hf]
  | 0, _ + 1, _, _, _, h, _, _ => by omega
  | m + 1, 0, _, f, _, _, hf, _ => by
      change f = 0 at hf
      rw [hf, zero_mul, iter_map_zero]
  | m + 1, _ + 1, 0, _, g, _, _, hg => by
      change g = 0 at hg
      rw [hg, mul_zero, iter_map_zero]
  | m + 1, a + 1, b + 1, f, g, hab, hf, hg => by
      rw [Function.iterate_succ_apply, T.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g (T f),
        iter_add]
      have h1 := iter_mul T m (a + 1) b f (T g) (by omega) hf
        (by simpa [Function.iterate_succ_apply] using hg)
      have h2 := iter_mul T m a (b + 1) (T f) g (by omega)
        (by simpa [Function.iterate_succ_apply] using hf) hg
      simp [h1, h2]

private theorem finSigmaFinEquiv_lt {n : ℕ} {k : Fin n → ℕ} {i : Fin n} {m₁ m₂ : Fin (k i)}
    (h : (m₁ : ℕ) < m₂) : finSigmaFinEquiv ⟨i, m₁⟩ < finSigmaFinEquiv ⟨i, m₂⟩ := by
  change (finSigmaFinEquiv ⟨i, m₁⟩ : ℕ) < (finSigmaFinEquiv ⟨i, m₂⟩ : ℕ)
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  exact Nat.add_lt_add_left h _

end OMA.P_mo_355170

theorem OMA.solution : type_of% @OMA.S_mo_355170.main := by
  intro K _ n D hD
  classical
  let k : Fin n → ℕ := fun i => Classical.choose (hD (MvPolynomial.X i)) + 1
  have hk_pos : ∀ i, 0 < k i := fun i => Nat.succ_pos _
  have hk_nil : ∀ i, (D^[k i]) (MvPolynomial.X i) = 0 := fun i => by
    rw [Function.iterate_succ_apply', Classical.choose_spec (hD (MvPolynomial.X i)), map_zero]
  let N : ℕ := ∑ i : Fin n, k i
  have hnN : n ≤ N := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, k i := Finset.sum_le_sum fun i _ => hk_pos i
  let eFin : (i : Fin n) × Fin (k i) ≃ Fin N := finSigmaFinEquiv
  let tMapAux : (i : Fin n) × Fin (k i) → MvPolynomial (Fin N) K := fun p =>
    if p.2.val = 0 then 0
    else MvPolynomial.X (eFin ⟨p.1, ⟨p.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩⟩)
  let tMap : Fin N → MvPolynomial (Fin N) K := fun r => tMapAux (eFin.symm r)
  let T : Derivation K (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) K) :=
    MvPolynomial.mkDerivation K tMap
  have hT_tri : ∀ r : Fin N, T (MvPolynomial.X r) ∈
      Algebra.adjoin K (MvPolynomial.X '' {s : Fin N | s < r}) := by
    intro r
    rw [MvPolynomial.mkDerivation_X]
    dsimp only [tMap, tMapAux]
    split_ifs with h0
    · exact zero_mem _
    · refine Algebra.subset_adjoin ⟨_, ?_, rfl⟩
      have hr : r = finSigmaFinEquiv (eFin.symm r) := (eFin.apply_symm_apply r).symm
      change finSigmaFinEquiv ⟨(eFin.symm r).1, ⟨(eFin.symm r).2.val - 1, _⟩⟩ < r
      conv_rhs => rw [hr]
      exact OMA.P_mo_355170.finSigmaFinEquiv_lt (by dsimp; omega)
  have hT_var : ∀ (i : Fin n) (m : ℕ) (hm : m < k i),
      (T^[m + 1]) (MvPolynomial.X (eFin ⟨i, ⟨m, hm⟩⟩)) = 0 := by
    intro i m
    induction m with
    | zero =>
        intro hm
        rw [Function.iterate_one, MvPolynomial.mkDerivation_X]
        dsimp only [tMap]
        rw [Equiv.symm_apply_apply]
        simp [tMapAux]
    | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply, MvPolynomial.mkDerivation_X]
        have hstep : tMap (eFin ⟨i, ⟨m + 1, hm⟩⟩) = MvPolynomial.X (eFin ⟨i, ⟨m, by omega⟩⟩) := by
          dsimp only [tMap]
          rw [Equiv.symm_apply_apply]
          simp [tMapAux]
        rw [hstep]
        exact ih (by omega)
  have hT_nil : ∀ b : MvPolynomial (Fin N) K, ∃ m : ℕ, (T^[m]) b = 0 := by
    intro b
    induction b using MvPolynomial.induction_on with
    | C a => exact ⟨1, by simp [MvPolynomial.derivation_C]⟩
    | add p q hp hq =>
        obtain ⟨mp, hmp⟩ := hp
        obtain ⟨mq, hmq⟩ := hq
        refine ⟨mp + mq, ?_⟩
        rw [OMA.P_mo_355170.iter_add, add_comm mp mq, Function.iterate_add_apply, hmp,
          OMA.P_mo_355170.iter_map_zero, add_comm mq mp, Function.iterate_add_apply, hmq,
          OMA.P_mo_355170.iter_map_zero, zero_add]
    | mul_X p r hp =>
        obtain ⟨mp, hmp⟩ := hp
        have hr : (T^[(eFin.symm r).2.val + 1]) (MvPolynomial.X r) = 0 := by
          have h1 := hT_var (eFin.symm r).1 (eFin.symm r).2.val (eFin.symm r).2.2
          simpa using h1
        exact ⟨mp + ((eFin.symm r).2.val + 1),
          OMA.P_mo_355170.iter_mul T _ _ _ p (MvPolynomial.X r) rfl hmp hr⟩
  let piMapAux : (i : Fin n) × Fin (k i) → MvPolynomial (Fin n) K := fun p =>
    (D^[k p.1 - 1 - p.2.val]) (MvPolynomial.X p.1)
  let piMap : Fin N → MvPolynomial (Fin n) K := fun r => piMapAux (eFin.symm r)
  let pi : MvPolynomial (Fin N) K →ₐ[K] MvPolynomial (Fin n) K := MvPolynomial.aeval piMap
  have hpi_surj : Function.Surjective pi := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨MvPolynomial.C a, by simp [pi]⟩
    | add p q hp hq =>
        obtain ⟨xp, hxp⟩ := hp
        obtain ⟨xq, hxq⟩ := hq
        exact ⟨xp + xq, by simp [hxp, hxq]⟩
    | mul_X p i hp =>
        obtain ⟨xp, hxp⟩ := hp
        refine ⟨xp * MvPolynomial.X (eFin ⟨i, ⟨k i - 1, by have := hk_pos i; omega⟩⟩), ?_⟩
        rw [map_mul, hxp]
        congr 1
        dsimp only [pi, piMap]
        rw [MvPolynomial.aeval_X, Equiv.symm_apply_apply]
        simp [piMapAux]
  have hpi_T : ∀ b : MvPolynomial (Fin N) K, pi (T b) = D (pi b) := by
    have hX : ∀ r : Fin N, pi (T (MvPolynomial.X r)) = D (pi (MvPolynomial.X r)) := by
      intro r
      rw [MvPolynomial.mkDerivation_X]
      dsimp only [tMap, tMapAux]
      split_ifs with h0
      · rw [map_zero]
        dsimp only [pi, piMap]
        rw [MvPolynomial.aeval_X]
        dsimp only [piMapAux]
        rw [h0, Nat.sub_zero, ← Function.iterate_succ_apply' ⇑D, Nat.succ_eq_add_one]
        have hpos := hk_pos (eFin.symm r).1
        have heq : k (eFin.symm r).1 - 1 + 1 = k (eFin.symm r).1 := by omega
        rw [heq, hk_nil]
      · dsimp only [pi, piMap]
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, Equiv.symm_apply_apply]
        dsimp only [piMapAux]
        rw [← Function.iterate_succ_apply' ⇑D, Nat.succ_eq_add_one]
        have hlt := (eFin.symm r).2.2
        have heq : k (eFin.symm r).1 - 1 - ((eFin.symm r).2.val - 1) =
            k (eFin.symm r).1 - 1 - (eFin.symm r).2.val + 1 := by omega
        rw [heq]
    intro b
    induction b using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.derivation_C]
    | add p q hp hq => simp [hp, hq]
    | mul_X p r hp =>
        rw [T.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp, hX r,
          map_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
  refine ⟨N, hnN, T, RingHom.ker pi.toRingHom, Ideal.quotientKerAlgEquivOfSurjective hpi_surj,
    hT_tri, hT_nil, RingHom.ker_isPrime pi.toRingHom, ?_, ?_⟩
  · intro b hb
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hb ⊢
    rw [hpi_T, hb, map_zero]
  · intro b
    change pi (T b) = D (pi b)
    exact hpi_T b
