import Mathlib

/-! Image of the pure braid group under the Artin representation into the automorphism group of a nilpotent quotient of a free group.
Source: https://mathoverflow.net/questions/396066 -/

namespace OMA.S_mo_396066

abbrev Adj (n : ℕ) := {p : Fin n × Fin n // p.1.val + 1 = p.2.val}
abbrev W (n : ℕ) := FreeGroup (Adj n)
abbrev F (n : ℕ) := FreeGroup (Fin n)

def perm (n : ℕ) : W n →* Equiv.Perm (Fin n) :=
  FreeGroup.lift (fun p => Equiv.swap p.val.1 p.val.2)

def twist {n : ℕ} (i j : Fin n) : F n →* F n := FreeGroup.lift fun t =>
  if t = i then FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹
  else if t = j then FreeGroup.of i else FreeGroup.of t

def untwist {n : ℕ} (i j : Fin n) : F n →* F n := FreeGroup.lift fun t =>
  if t = i then FreeGroup.of j
  else if t = j then (FreeGroup.of j)⁻¹ * FreeGroup.of i * FreeGroup.of j else FreeGroup.of t

def gen {n : ℕ} (p : Adj n) : MulAut (F n) := by
  rcases p with ⟨⟨i,j⟩,h⟩
  have hij : i ≠ j := by intro e; subst j; simp at h
  have hji := Ne.symm hij
  have l : (untwist i j).comp (twist i j) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro t
    by_cases a : t = i
    · subst t; simp [twist, untwist, hji, mul_assoc]
    · by_cases b : t = j
      · subst t; simp [twist, untwist, hji]
      · simp [twist, untwist, a, b]
  have r : (twist i j).comp (untwist i j) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro t
    by_cases a : t = i
    · subst t; simp [twist, untwist, hji]
    · by_cases b : t = j
      · subst t; simp [twist, untwist, hji, mul_assoc]
      · simp [twist, untwist, a, b]
  exact { twist i j with
    invFun := untwist i j
    left_inv := fun x => DFunLike.congr_fun l x
    right_inv := fun x => DFunLike.congr_fun r x }

abbrev N (n k : ℕ) := (⊤ : Subgroup (F n)).lowerCentralSeries k
abbrev Q (n k : ℕ) := F n ⧸ N n k

def artin (n k : ℕ) : W n →* MulAut (Q n k) :=
  FreeGroup.lift fun p => by
    have hc : Subgroup.comap (gen p : F n →* F n) (N n k) = N n k :=
      Subgroup.Characteristic.fixed (inferInstance : (N n k).Characteristic) (gen p)
    have hm : Subgroup.map (gen p : F n →* F n) (N n k) = N n k := by
      have ht : (gen p : F n →* F n).range = ⊤ := MonoidHom.range_eq_top.mpr (gen p).surjective
      calc
        _ = Subgroup.map (gen p : F n →* F n)
            (Subgroup.comap (gen p : F n →* F n) (N n k)) := by rw [hc]
        _ = _ := by rw [Subgroup.map_comap_eq, ht, top_inf_eq]
    exact QuotientGroup.congr (N n k) (N n k) (gen p) hm

/-- A finite generating formula for the pure Artin image, using permutation representatives.
The words with trivial permutation are precisely the lifts of pure braids to
words in the standard braid generators. -/
theorem main : ∀ (n k : ℕ)
    (r : (perm n).range → W n)
    (hr : ∀ g, perm n (r g) = g.val),
    (perm n).ker.map (artin n k) =
      Subgroup.closure (Set.range (fun a : (perm n).range × Adj n =>
        artin n k (r a.1 * FreeGroup.of a.2 *
          (r (a.1 * ⟨perm n (FreeGroup.of a.2), ⟨FreeGroup.of a.2, rfl⟩⟩))⁻¹))) := by sorry

end OMA.S_mo_396066
