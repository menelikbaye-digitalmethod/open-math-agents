import OMAStatements.S_mo_311493
import Mathlib

namespace OMA.P_mo_311493

open OMA.S_mo_311493

/-- The braiding of the super Jordan plane, over the integers:
`c (e_i ⊗ e_j) = - e_j ⊗ e_i + [j = 1] e_0 ⊗ e_i`. -/
def cZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun p q =>
    (if p.1 = q.2 ∧ p.2 = q.1 then (-1 : ℤ) else 0) +
      (if q.2 = 1 ∧ p.1 = 0 ∧ p.2 = q.1 then (1 : ℤ) else 0)

/-- Its inverse: `e_a ⊗ e_b ↦ - e_b ⊗ e_a - [a = 1] e_b ⊗ e_0`. -/
def cInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun p q =>
    (if p.1 = q.2 ∧ p.2 = q.1 then (-1 : ℤ) else 0) +
      (if q.1 = 1 ∧ p.1 = q.2 ∧ p.2 = 0 then (-1 : ℤ) else 0)

lemma cZ_mul_cInv : cZ * cInv = 1 := by decide +kernel

lemma cInv_mul_cZ : cInv * cZ = 1 := by decide +kernel

lemma cZ_braid :
    braidAt (n := 3) cZ 0 * braidAt (n := 3) cZ 1 * braidAt (n := 3) cZ 0 =
      braidAt (n := 3) cZ 1 * braidAt (n := 3) cZ 0 * braidAt (n := 3) cZ 1 := by
  decide +kernel

/-- `1 + c` on words of length two. -/
def SZ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ := 1 + braidAt (n := 2) cZ 0

def xZ : (Fin 2 → Fin 2) → ℤ := fun w => if w 0 = w 1 then 0 else 1

lemma fz2 : (SZ * SZ).mulVec xZ = 0 := by decide +kernel

lemma fz1 : SZ.mulVec xZ (fun _ => 0) = 1 := by decide +kernel

lemma braidAt_map {d n : ℕ} (c : Matrix (Fin d × Fin d) (Fin d × Fin d) ℤ) (i : ℕ) :
    braidAt (n := n) ((Int.castRingHom ℂ).mapMatrix c) i =
      (Int.castRingHom ℂ).mapMatrix (braidAt (n := n) c i) := by
  ext u w
  simp only [braidAt, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

lemma red_swap (l : List ℕ) (h : IsReducedWord 2 (Equiv.swap (0 : Fin 2) 1) l) : l = [0] := by
  have hw : IsWord 2 (Equiv.swap (0 : Fin 2) 1) [0] := ⟨by simp, by decide⟩
  have hlen := h.2 [0] hw
  match l, h, hlen with
  | [], h, _ => exact absurd h.1.2 (by decide)
  | [a], h, _ =>
    have h1 := h.1.1 a (by simp)
    have h2 : a = 0 := by omega
    subst h2; rfl
  | _ :: _ :: _, _, hlen => simp at hlen

lemma isRed_swap : IsReducedWord 2 (Equiv.swap (0 : Fin 2) 1) [0] := by
  refine ⟨⟨by simp, by decide⟩, fun l' hl' => ?_⟩
  match l', hl' with
  | [], hl' => exact absurd hl'.2 (by decide)
  | _ :: _, _ => simp

lemma lift_swap {d : ℕ} (c : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    lift c 2 (Equiv.swap 0 1) = braidAt c 0 := by
  unfold lift
  rw [red_swap _ (Classical.epsilon_spec ⟨[0], isRed_swap⟩)]
  simp

lemma lift_one {d : ℕ} (c : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    lift c 2 1 = 1 := by
  have hw : IsWord 2 (1 : Equiv.Perm (Fin 2)) [] := ⟨by simp, by simp⟩
  have hex : ∃ l, IsReducedWord 2 (1 : Equiv.Perm (Fin 2)) l := ⟨[], hw, fun l' _ => by simp⟩
  have h := (Classical.epsilon_spec hex).2 [] hw
  have hl : Classical.epsilon (IsReducedWord 2 (1 : Equiv.Perm (Fin 2))) = [] :=
    List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
  unfold lift
  rw [hl]
  simp

lemma univ_perm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

lemma shuffle_two {d : ℕ} (c : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    shuffle c 2 = (2 : ℂ)⁻¹ • (1 + braidAt (n := 2) c 0) := by
  unfold shuffle
  rw [univ_perm, Finset.sum_pair (by decide), lift_one, lift_swap]
  norm_num [Nat.factorial]

/-- The complex braiding. -/
noncomputable def cC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Int.castRingHom ℂ).mapMatrix cZ

lemma cC_unit : IsUnit cC :=
  IsUnit.map (Int.castRingHom ℂ).mapMatrix
    (⟨⟨cZ, cInv, cZ_mul_cInv, cInv_mul_cZ⟩, rfl⟩ : IsUnit cZ)

lemma cC_braid :
    braidAt (n := 3) cC 0 * braidAt (n := 3) cC 1 * braidAt (n := 3) cC 0 =
      braidAt (n := 3) cC 1 * braidAt (n := 3) cC 0 * braidAt (n := 3) cC 1 := by
  unfold cC
  rw [braidAt_map, braidAt_map, ← map_mul, ← map_mul, ← map_mul, ← map_mul, cZ_braid]

lemma shuffle_cC : shuffle cC 2 = (2 : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix SZ := by
  rw [shuffle_two]
  unfold cC SZ
  rw [braidAt_map, map_add, map_one]

lemma mulVec_cast (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℤ) (w : Fin 2 → Fin 2) :
    ((Int.castRingHom ℂ).mapMatrix M).mulVec (Int.castRingHom ℂ ∘ xZ) w =
      Int.castRingHom ℂ (M.mulVec xZ w) := by
  rw [RingHom.map_mulVec]
  rfl

end OMA.P_mo_311493

open OMA.P_mo_311493 OMA.S_mo_311493 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311493.main) := by
  intro h
  have hb := h 2 cC cC_unit cC_braid 2 (Int.castRingHom ℂ ∘ xZ)
  have h2 : (shuffle cC 2 ^ 2).mulVec (Int.castRingHom ℂ ∘ xZ) = 0 := by
    rw [shuffle_cC, pow_two, smul_mul_smul_comm, ← map_mul, Matrix.smul_mulVec]
    funext w
    rw [Pi.smul_apply, mulVec_cast, fz2]
    simp
  have h1 := hb.2 h2
  have h3 : (shuffle cC 2).mulVec (Int.castRingHom ℂ ∘ xZ) (fun _ => 0) = (2 : ℂ)⁻¹ := by
    rw [shuffle_cC, Matrix.smul_mulVec, Pi.smul_apply, mulVec_cast, fz1]
    simp
  rw [h1] at h3
  simp at h3
