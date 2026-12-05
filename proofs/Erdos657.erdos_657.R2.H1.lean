import OMAReductions.R_Erdos657_erdos_657_R2
import Mathlib

/-! The maximal capped nondecreasing envelope gives the threshold bridge. -/

open Filter EuclideanGeometry

namespace OMA.EventualEnvelope

/-- Largest integer at most n that works at every index from n onward. -/
noncomputable def envelope (P : ℕ → ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n+1)).filter (fun k => ∀ m ≥ n, P k m)).sup id

private lemma admissible_mem {P : ℕ → ℕ → Prop} {k n : ℕ}
    (hle : k ≤ n) (h : ∀ m ≥ n, P k m) :
    k ≤ envelope P n := by
  classical
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)

theorem eventually_admissible {P : ℕ → ℕ → Prop} (h0 : ∀ n, P 0 n) (n : ℕ) :
    envelope P n ≤ n ∧ ∀ m ≥ n, P (envelope P n) m := by
  classical
  let s := (Finset.range (n+1)).filter (fun k => ∀ m ≥ n, P k m)
  have hs : 0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun m _ => h0 m⟩
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup s ⟨0,hs⟩ id
  change envelope P n = k at he
  rw [he]
  exact ⟨by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega, (Finset.mem_filter.mp hk).2⟩

/-- Any capped nondecreasing sequence of valid lower bounds lies below the envelope. -/
theorem maximal {P : ℕ → ℕ → Prop} {u : ℕ → ℕ} (hm : Monotone u)
    (hc : ∀ n, u n ≤ n) (hw : ∀ n k, k ≤ u n → P k n) :
    ∀ n, u n ≤ envelope P n := by
  intro n
  exact admissible_mem (hc n) (fun m hnm => hw m (u n) (hm hnm))

theorem monotone_envelope {P : ℕ → ℕ → Prop} (h0 : ∀ n, P 0 n) :
    Monotone (envelope P) := by
  intro n m hnm
  obtain ⟨hcap,hwork⟩ := eventually_admissible h0 n
  exact admissible_mem (hcap.trans hnm) fun j hmj => hwork j (hnm.trans hmj)

/-- Divergence of the choice-free envelope is equivalent to availability of
every fixed lower coefficient eventually. -/
theorem tendsto_iff {P : ℕ → ℕ → Prop} (h0 : ∀ n, P 0 n)
    (hdown : ∀ {k l n}, k ≤ l → P l n → P k n) :
    Tendsto (envelope P) atTop atTop ↔ ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, P K n := by
  rw [Filter.tendsto_atTop_atTop]
  constructor
  · intro h K
    obtain ⟨N,hN⟩ := h K
    exact ⟨N,fun n hn => hdown (hN n hn) ((eventually_admissible h0 n).2 n le_rfl)⟩
  · intro h K
    obtain ⟨N,hN⟩ := h K
    exact ⟨max K N,fun n hn => admissible_mem ((le_max_left _ _).trans hn)
      (fun m hm => hN m (((le_max_right _ _).trans hn).trans hm))⟩

end OMA.EventualEnvelope

namespace OMA.Erdos657

/-- A threshold-free, nondecreasing, integer-valued choice of the coefficient. -/
theorem monotone_bridge (h : OMA.R_Erdos657_erdos_657_R2.H2) :
    ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧ (∀ n, f n ≤ n) ∧
      ∀ (n : ℕ) (A : Finset ℝ²), A.card = n →
        (A : Set ℝ²).IsIsoscelesFree → f n * n ≤ distinctDistances A := by
  let P (k n : ℕ) := ∀ A : Finset ℝ², A.card = n →
    (A : Set ℝ²).IsIsoscelesFree → k*n ≤ distinctDistances A
  have hz (n : ℕ) : P 0 n := by simp [P]
  have hdown {k l n : ℕ} (hkl : k ≤ l) (hp : P l n) : P k n := by
    intro A hA hiso
    exact (Nat.mul_le_mul_right n hkl).trans (hp A hA hiso)
  refine ⟨OMA.EventualEnvelope.envelope P, OMA.EventualEnvelope.monotone_envelope hz,
    (OMA.EventualEnvelope.tendsto_iff hz hdown).mpr h, ?_, ?_⟩
  · exact fun n => (OMA.EventualEnvelope.eventually_admissible hz n).1
  · exact fun n => (OMA.EventualEnvelope.eventually_admissible hz n).2 n le_rfl

end OMA.Erdos657

theorem OMA.solution : OMA.R_Erdos657_erdos_657_R2.H1 := by
  intro h
  obtain ⟨f, _, hlim, _, hbound⟩ := OMA.Erdos657.monotone_bridge h
  refine ⟨fun n => (f n : ℝ), (tendsto_natCast_atTop_iff.mpr hlim), ?_⟩
  intro n A hA hiso
  change (f n : ℝ) * (n : ℝ) ≤ (distinctDistances A : ℝ)
  exact_mod_cast hbound n A hA hiso
