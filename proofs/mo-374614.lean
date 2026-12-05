import OMAStatements.S_mo_374614
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open Equiv OMA.S_mo_374614

def τ : Perm (Fin 9) := c[0, 3, 6] * c[1, 4, 7] * c[2, 5, 8] * c[0, 1, 2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374614.main) := by
  rintro ⟨f, hf, hcl⟩
  obtain ⟨u, w, hv⟩ : τ ^ 9 = 1 ∧ τ ^ 3 ≠ 1 ∧ ∀ x, ∃ k : Fin 9, (τ ^ (k : ℕ)) 0 = x := by
    decide +kernel
  let t : T := ⟨τ, mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))⟩
  let Q (v : Mat) := ∃ g, (f g : Mat) = 1 + v
  have A : ∀ u v, Q u → Q v → Q (u + v) := by
    rintro u v ⟨g, hg⟩ ⟨h, hh⟩
    obtain ⟨_, ⟨k, rfl⟩, hC⟩ := hcl _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact ⟨k, by rw [hC, hg, hh]; abel⟩
  have S : ∀ (c : ZMod 3) u, Q u → Q (c • u) := fun c u h => by
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    induction c.val with
    | zero => exact ⟨1, by simp⟩
    | succ n ih => rw [succ_nsmul]; exact A _ _ ih h
  obtain ⟨a, X⟩ : ∃ a, (f t : Mat) = 1 + a := ⟨(f t : Mat) - 1, by abel⟩
  have P : ∀ n, (f (t ^ n) : Mat) = (1 + a) ^ n := by simp [X]
  have F : (1 + a) ^ 3 = 1 + a ^ 3 := by
    simpa using add_pow_char_of_commute (p := 3) (Commute.one_left a)
  have h9 : a ^ 9 = 0 := by
    have : (1 + a) ^ 9 = 1 + a ^ 9 := by
      simpa using add_pow_char_pow_of_commute (p := 3) (n := 2) (Commute.one_left a)
    simpa [show t ^ 9 = 1 from Subtype.ext u, this] using P 9
  have h3 : a ^ 3 ≠ 0 := fun h =>
    w (by simpa using congrArg Subtype.val (show t ^ 3 = 1 from hf (Units.ext (by simp [X, F, h]))))
  obtain ⟨N, hN, hN1⟩ : ∃ N, a ^ (N + 3) ≠ 0 ∧ a ^ (N + 4) = 0 := by
    by_contra! H
    exact H 5 (H 4 (H 3 (H 2 (H 1 (H 0 h3))))) h9
  choose G g using fun p : ZMod 3 × ZMod 3 × ZMod 3 => A _ _ (A _ _ (S p.1 a ⟨t, X⟩)
    (S p.2.1 (a ^ 2) (by
      convert A _ _ (⟨t ^ 2, by rw [P]; abel⟩ : Q ((1 + a) ^ 2 - 1)) (S (-2) a ⟨t, X⟩) using 1
      noncomm_ring [neg_smul, two_smul]))) (S p.2.2 (a ^ 3) ⟨t ^ 3, by rw [P, F]⟩)
  have h1 := (Commute.one_right a).add_right (Commute.refl a)
  have hc : ∀ p, Commute (G p).1 τ := fun p => by
    simpa [commute_iff_eq] using congrArg Subtype.val (show G p * t = t * G p from hf (Units.ext
      (by simp only [map_mul, Units.val_mul, g, X]; exact ((Commute.one_left _).add_left
        (((h1.smul_left _).add_left ((h1.pow_left 2).smul_left _)).add_left
          ((h1.pow_left 3).smul_left _))).eq)))
  have key : ∀ p q, (G p).1 0 = (G q).1 0 → p = q := by
    intro p q h
    have e := g q
    rw [← show G p = G q from Subtype.ext <| Equiv.ext fun x => by
      obtain ⟨k, rfl⟩ := hv x
      have l := fun r => DFunLike.congr_fun ((hc r).pow_right (k : ℕ)).eq 0
      simp only [Perm.mul_apply] at l
      rw [l, l, h], g p, add_right_inj] at e
    replace e := fun s => congrArg (a ^ s * ·) e
    simp only [mul_add, mul_smul_comm, ← pow_succ, ← pow_add] at e
    have e1 : p.1 = q.1 := by
      simpa [Nat.add_assoc, hN1, pow_eq_zero_of_le (by omega : N + 4 ≤ N + 5) hN1,
        smul_left_inj hN] using e (N + 2)
    have e2 : p.2.1 = q.2.1 := by simpa [Nat.add_assoc, hN1, e1, smul_left_inj hN] using e (N + 1)
    exact Prod.ext e1 (Prod.ext e2 (by simpa [e1, e2, smul_left_inj hN] using e N))
  simpa using Fintype.card_le_of_injective _ key
