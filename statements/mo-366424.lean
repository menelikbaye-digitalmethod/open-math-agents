import Mathlib

/-!
# Convex position of random prefix sums

Source: https://mathoverflow.net/questions/366424
Credit: @strickvl

The n=m+1 increments have independent uniform coordinates. The event uses
the n positive-time partial sums in the question. Translating by the first
point leaves the origin and m increments. The first formula is valid in
every dimension. The second gives a rational finite-grid approximation with
a certified error. The last two upper estimates use Valtr's published
iid-square formula, isolated as an explicit hypothesis.
-/

namespace OMA.S_mo_366424

namespace HullCubes
noncomputable section
open Set Finset MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

abbrev Input (m d : ℕ) := (Fin m × Fin d) → ℝ

def positions {m d : ℕ} (x : Input m d) (t : Fin (m+1)) (j : Fin d) : ℝ :=
  ∑ q : Fin m, if q.val<t.val then x (q,j) else 0

def Good {m d : ℕ} (x : Input m d) := ConvexIndependent ℝ (positions x)

def cell {K : ℕ} (a : ι → Fin K) : Set (ι → ℝ) :=
  Set.univ.pi (fun i => Set.Ico ((a i).val/(K:ℝ)) (((a i).val+1)/(K:ℝ)))

def inner (E : Set (ι → ℝ)) (j : ℕ) : Finset (ι → Fin (2^j)) := by
  classical exact univ.filter (fun a => cell a ⊆ E)

end
end HullCubes

namespace HullOriginal
noncomputable section
open Set MeasureTheory HullCubes

def unitLaw : Measure ℝ := volume.restrict (Ico 0 1)

def iid (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi (fun _ : ι => unitLaw)

def arrive {m d : ℕ} (x : Input (m+1) d) (t : Fin (m+1)) (j : Fin d) : ℝ :=
  ∑ q : Fin (m+1), if q.val ≤ t.val then x (q,j) else 0

def probability (m d : ℕ) := iid (Fin (m+1) × Fin d)
    {x : Input (m+1) d | ConvexIndependent ℝ (arrive x)}

end
end HullOriginal

namespace HullGridLaw
noncomputable section
open Set Finset MeasureTheory
variable {ι : Type*} {K : ℕ}

def corner (a : ι → Fin K) (i : ι) : ℝ := ((a i).val : ℝ)/K

def gridPoints [Fintype ι] (K : ℕ) (E : Set (ι → ℝ)) : Finset (ι → Fin K) := by
  classical exact Finset.univ.filter (fun a => corner a ∈ E)

end
end HullGridLaw

namespace HullGridBound
noncomputable section


def radius (m d K : ℕ) : ℝ := d.factorial * d * (1/(K:ℝ)) * (m:ℝ)^d

def error (m d K : ℕ) : ℝ :=
  (m+1).choose (d+1) * (2*d*(radius m d K)^(1/(d:ℝ)))

end
end HullGridBound

namespace HullPlanarRate
noncomputable section
open Set MeasureTheory

def valtrUpper (m : ℕ) : ℝ :=
  (m:ℝ)^(2*m)*(((2*(m-1)).choose (m-1) : ℕ):ℝ)^2 / (m.factorial:ℝ)^3

abbrev Walk (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ)

def point {m : ℕ} (w : Walk m) (j : Fin m) : ℝ × ℝ := (w.1 j,w.2 j)

def box (m : ℕ) : Set (Walk m) := {w | ∀ i, w.1 i ∈ Set.Icc 0 1 ∧ w.2 i ∈ Set.Icc 0 1}

def iidEvent (m : ℕ) := box m ∩ {w | ConvexIndependent ℝ (point w)}

end
end HullPlanarRate

namespace HullFiveGeometry
noncomputable section


abbrev Plane := ℝ × ℝ

def cross (u v : Plane) := u.1*v.2-u.2*v.1

def turn (a b c : Plane) := cross (b-a) (c-b)

end
end HullFiveGeometry

namespace HullFive
noncomputable section
open Finset

abbrev Plane := ℝ × ℝ

def prefixPath (v : Fin 4 → Plane) (σ : Equiv.Perm (Fin 4)) (t : Fin 5) : Plane :=
  ∑ i : Fin 4, if i.val < t.val then v (σ i) else 0

def successful (v : Fin 4 → Plane) : Finset (Equiv.Perm (Fin 4)) := by
  classical
  exact univ.filter (fun σ => ConvexIndependent ℝ (prefixPath v σ))

end
end HullFive

open MeasureTheory Filter HullCubes
open scoped ENNReal Topology

theorem main :
    (∀ m d, HullOriginal.probability m d =
      ⨆ j : ℕ, (inner {x : Input m d | Good x} j).card *
        (ENNReal.ofReal (1/(2^j:ℝ)))^(m*d)) ∧
    (∀ m d K : ℕ, 0 < m → 0 < d → 0 < K →
      |(HullOriginal.probability m d).toReal -
        (HullGridLaw.gridPoints K {x : Input m d | Good x}).card/(K:ℝ)^(m*d)| ≤
        HullGridBound.error m (min d m) K) ∧
    (∀ m d : ℕ, 0 < m → 0 < d →
      Tendsto (fun K : ℕ => (HullGridLaw.gridPoints K {x : Input m d | Good x}).card/(K:ℝ)^(m*d))
        atTop (𝓝 (HullOriginal.probability m d).toReal)) ∧
    (∀ m d, m ≤ d → HullOriginal.probability m d = 1) ∧
    (∀ m, 2 ≤ m → 2/(m.factorial:ℝ) ≤ (HullOriginal.probability m 2).toReal) ∧
    (∀ m, 0 < m → volume.real (HullPlanarRate.iidEvent m) =
      ((((2*(m-1)).choose (m-1) : ℕ):ℝ)/m.factorial)^2 →
      (HullOriginal.probability m 2).toReal ≤ HullPlanarRate.valtrUpper m) ∧
    (∀ v : Fin 4 → ℝ × ℝ, (∀ i, 0 < (v i).1) →
      (∀ (σ : Equiv.Perm (Fin 4)) (i j k : Fin 5), i < j → j < k →
        HullFiveGeometry.turn (HullFive.prefixPath v σ i) (HullFive.prefixPath v σ j)
          (HullFive.prefixPath v σ k) ≠ 0) →
      (HullFive.successful v).card = 6 ∨ (HullFive.successful v).card = 8) ∧
    ((∀ᶠ m : ℕ in atTop, volume.real (HullPlanarRate.iidEvent m) =
      ((((2*(m-1)).choose (m-1) : ℕ):ℝ)/m.factorial)^2) →
      Tendsto (fun m : ℕ => Real.log (HullOriginal.probability m 2).toReal /
        (((m:ℝ)+1)*Real.log ((m:ℝ)+1))) atTop (𝓝 (-1))) := by
  sorry

end OMA.S_mo_366424
