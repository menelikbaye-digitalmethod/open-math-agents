import Mathlib

/-!
# Pivotal coalitions in the uniform balls and bins model

Source: https://mathoverflow.net/questions/132653 (Joel Oren).
Credit: @strickvl

Every labeled ball chooses one of n bins independently and uniformly. For a
realized allocation, count k-subsets excluding the two distinguished bins for
which adding the heavier bin crosses the quota and adding the lighter does not.
The failure events range over all quotas in the window and all choices of tied
extrema. The dense-regime conclusion normalizes by the eligible subset count.
-/

namespace OMA.S_mo_132653

namespace BinLoadMoments
open Finset
noncomputable section

abbrev Alloc (m n : ℕ) := Fin m → Fin n

variable {m n : ℕ}

def load (ω : Alloc m n) (S : Finset (Fin n)) : ℕ := (univ.filter fun i => ω i ∈ S).card

def mean (f : Alloc m n → ℝ) : ℝ := (∑ ω, f ω)/(n:ℝ)^m

end
end BinLoadMoments

namespace PivotalSets
open Finset
open scoped Classical

def load {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, w i

def pivotal {n : ℕ} (w : Fin n → ℕ) (S : Finset (Fin n)) (i : Fin n) (t : ℕ) : Prop :=
  load w S < t ∧ t ≤ load w (insert i S)

def eligible {n : ℕ} (light heavy : Fin n) (k : ℕ) : Finset (Finset (Fin n)) :=
  ((univ.erase light).erase heavy).powersetCard k

noncomputable def count {n : ℕ} (w : Fin n → ℕ) (light heavy : Fin n) (k t : ℕ) : ℕ :=
  ((eligible light heavy k).filter (fun S => pivotal w S heavy t ∧ ¬pivotal w S light t)).card

end PivotalSets

namespace BinExtremes


noncomputable def one (n : ℕ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, s => f s
  | m+1, s => (one n f m (s+1) + ((n:ℝ)-1)*one n f m s)/n

def below (h x : ℕ) : ℝ := if x < h then 1 else 0

def above (l x : ℕ) : ℝ := if l < x then 1 else 0

end BinExtremes

namespace PivotalLimits
open Real
noncomputable section

def radius (l n : ℝ) : ℝ := sqrt (l*log n)/16

def error (n l k η : ℝ) : ℝ :=
  2*exp (-(n^(7/8:ℝ))/4) + (k*l/(radius l n)^2)/η

end
end PivotalLimits

namespace PivotalResult
open Finset BinLoadMoments

noncomputable def weights {m n : ℕ} (ω : Alloc m n) (i : Fin n) : ℕ :=
  BinLoadMoments.load ω {i}

def windowGood {m n : ℕ} (k low high : ℕ) (h η : ℝ) (ω : Alloc m n) : Prop :=
  ∀ a b : Fin n, a ≠ b → (∀ i, weights ω a ≤ weights ω i) →
    (∀ i, weights ω i ≤ weights ω b) → ∀ t : ℕ,
    (k:ℝ)*((m:ℝ)/n) + low + h ≤ t → (t:ℝ) ≤ (k:ℝ)*((m:ℝ)/n) + high - h →
    ((n-2).choose k:ℝ) ≤ PivotalSets.count (weights ω) a b k t + η * (n.choose k:ℝ)

noncomputable def failureProbability {m n : ℕ} (k low high : ℕ) (h η : ℝ) : ℝ :=
  open scoped Classical in
  mean (fun ω : Alloc m n => if windowGood k low high h η ω then 0 else 1)

end PivotalResult

namespace PivotalResult
open BinLoadMoments

def centralGood {m n : ℕ} (k : ℕ) (ε : ℝ) (ω : Alloc m n) : Prop :=
  ∀ a b : Fin n, a ≠ b → (∀ i, weights ω a ≤ weights ω i) →
    (∀ i, weights ω i ≤ weights ω b) → ∀ t : ℕ,
    |(t:ℝ)-((k:ℝ)+1)*((m:ℝ)/n)| ≤ PivotalLimits.radius ((m:ℝ)/n) n →
    (1-ε)*((n-2).choose k:ℝ) ≤ PivotalSets.count (weights ω) a b k t

noncomputable def centralFailure (m n k : ℕ) (ε : ℝ) : ℝ :=
  open scoped Classical in
  mean (fun ω : Alloc m n => if centralGood k ε ω then 0 else 1)

end PivotalResult

open PivotalResult PivotalSets Filter
open scoped Topology

theorem main :
    (∀ {n : ℕ} (w : Fin n → ℕ) {a b : Fin n}, a ≠ b → ∀ k,
      ∑ t ∈ Finset.Ioc 0 (load w Finset.univ), count w a b k t =
        (n-2).choose k * (w b - w a)) ∧
    (∀ {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) (k t : ℕ),
      (∀ i, w a ≤ w i) → (∀ i, w i ≤ w b) →
      (t ≤ (k+1)*w a ∨ (k+1)*w b < t) → count w a b k t = 0) ∧
    (∀ {n : ℕ} (w : Fin n → ℕ) {a b : Fin n}, a ≠ b → ∀ {k t},
      k ≤ n-2 → t ≤ load w Finset.univ+1 →
      count w a b k t = count w a b (n-2-k) (load w Finset.univ+1-t)) ∧
    (∀ {m n k : ℕ}, 0<n → k≤n → ∀ (low high : ℕ) {h η : ℝ},
      0<h → 0<η → failureProbability (m:=m) (n:=n) k low high h η ≤
        (BinExtremes.one n (BinExtremes.below high) m 0)^n +
        (BinExtremes.one n (BinExtremes.above low) m 0)^n + ((k:ℝ)*((m:ℝ)/n)/h^2)/η) ∧
    (∀ {m n k : ℕ}, 2≤n → 2*(k+1)≤n → 256≤Real.log (n:ℝ) → Real.log (n:ℝ)≤(m:ℝ)/n →
      ∀ {ε : ℝ}, 0<ε → centralFailure m n k ε ≤ PivotalLimits.error n ((m:ℝ)/n) k (ε/4)) ∧
    (∀ (m k : ℕ → ℕ), (∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ≤ (m n:ℝ)/n) →
      Tendsto (fun n => (k n:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) → ∀ ε : ℝ, 0<ε →
      Tendsto (fun n => centralFailure (m n) n (k n) ε) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_132653
