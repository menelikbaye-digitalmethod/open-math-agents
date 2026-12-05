import OMAStatements.S_mo_390737
import Mathlib

namespace OMA.P_mo_390737

open OMA.S_mo_390737

/-- `G` acting on the first factor of `G × ℝ` by left multiplication. -/
abbrev act (G : Type) [Group G] : MulAction G (G × ℝ) where
  smul g p := (g * p.1, p.2)
  one_smul p := by
    change ((1 : G) * p.1, p.2) = p
    rw [one_mul]
  mul_smul g h p := by
    change (g * h * p.1, p.2) = (g * (h * p.1), p.2)
    rw [mul_assoc]

lemma Icc_not_open : ¬ IsOpen (Set.Icc (0 : ℝ) 1) := by
  intro h
  rcases isClopen_iff.mp ⟨isClosed_Icc, h⟩ with h' | h'
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [h'] at h0
    exact h0
  · have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by rw [h']; trivial
    exact absurd h2.2 (by norm_num)

lemma realize (G : Type) [Group G] (M : Set G) (h1 : (1 : G) ∈ M)
    (hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T),
      Admissible G T ∧ ∃ S : Set T, mapsInto (G := G) S = M := by
  let tG : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let A : MulAction G (G × ℝ) := act G
  refine ⟨G × ℝ, inferInstance, A, ⟨fun g => ?_, ?_⟩, {p | p.1 ∈ M}, ?_⟩
  · change Continuous (fun p : G × ℝ => (g * p.1, p.2))
    exact ((continuous_of_discreteTopology (f := fun x : G => g * x)).comp
      continuous_fst).prodMk continuous_snd
  · refine ⟨Set.univ ×ˢ Set.Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo, ?_⟩
    rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    intro h
    rcases isOpen_prod_iff'.mp h with ⟨_, h⟩ | h | h
    · exact Icc_not_open h
    · exact (Set.univ_nonempty : (Set.univ : Set G).Nonempty).ne_empty h
    · exact (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)).ne_empty h
  · ext g
    constructor
    · intro hg
      have h' := hg ((1 : G), (0 : ℝ)) h1
      change g * 1 ∈ M at h'
      rwa [mul_one] at h'
    · intro hg p hp
      exact hmul g hg p.1 hp

lemma forward (G : Type) [Group G] (M : Set G) :
    (∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T),
        Admissible G T ∧ ∃ S : Set T, mapsInto (G := G) S = M) →
      ((1 : G) ∈ M ∧ ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) := by
  rintro ⟨T, _, _, -, S, rfl⟩
  refine ⟨fun x hx => by rwa [one_smul], fun a ha b hb x hx => ?_⟩
  rw [mul_smul]
  exact ha _ (hb x hx)

/-- The submonoid `{(a, b) | b > 0} ∪ {(0, 0)}` of `ℤ²`. -/
def Mz : Set (Multiplicative (ℤ × ℤ)) :=
  {g | 0 < (Multiplicative.toAdd g).2 ∨ g = 1}

lemma Mz_one : (1 : Multiplicative (ℤ × ℤ)) ∈ Mz := Or.inr rfl

lemma snd_mul (x y : Multiplicative (ℤ × ℤ)) :
    (Multiplicative.toAdd (x * y)).2 =
      (Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2 := rfl

lemma snd_one : (Multiplicative.toAdd (1 : Multiplicative (ℤ × ℤ))).2 = 0 := rfl

lemma Mz_mul : ∀ a ∈ Mz, ∀ b ∈ Mz, a * b ∈ Mz := by
  intro a ha b hb
  simp only [Mz, Set.mem_ofPred_eq] at ha hb ⊢
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · left
      rw [snd_mul]
      omega
    · left
      rwa [mul_one]
  · rw [one_mul]
    exact hb

lemma Mz_not_fg : ¬ ∃ F : Finset (Multiplicative (ℤ × ℤ)),
    (Submonoid.closure (F : Set (Multiplicative (ℤ × ℤ))) :
      Set (Multiplicative (ℤ × ℤ))) = Mz := by
  rintro ⟨F, hF⟩
  have key : ∀ x ∈ Submonoid.closure (F : Set (Multiplicative (ℤ × ℤ))),
      0 ≤ (Multiplicative.toAdd x).2 ∧ ((Multiplicative.toAdd x).2 = 0 → x = 1) ∧
        ((Multiplicative.toAdd x).2 = 1 → x ∈ F) := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      have hxM : x ∈ Mz := by
        rw [← hF]
        exact Submonoid.subset_closure hx
      simp only [Mz, Set.mem_ofPred_eq] at hxM
      rcases hxM with h | rfl
      · exact ⟨h.le, fun h0 => by omega, fun _ => hx⟩
      · refine ⟨le_of_eq snd_one.symm, fun _ => rfl, fun h => ?_⟩
        rw [snd_one] at h
        omega
    | one =>
      refine ⟨le_of_eq snd_one.symm, fun _ => rfl, fun h => ?_⟩
      rw [snd_one] at h
      omega
    | mul x y _ _ ihx ihy =>
      obtain ⟨hx0, hx1, hx2⟩ := ihx
      obtain ⟨hy0, hy1, hy2⟩ := ihy
      rw [snd_mul]
      refine ⟨by omega, fun h => ?_, fun h => ?_⟩
      · rw [hx1 (by omega), hy1 (by omega), one_mul]
      · rcases (show (Multiplicative.toAdd x).2 = 0 ∨ (Multiplicative.toAdd y).2 = 0 by
          omega) with h' | h'
        · rw [hx1 h', one_mul]
          exact hy2 (by omega)
        · rw [hy1 h', mul_one]
          exact hx2 (by omega)
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset
    (F.image fun x => (Multiplicative.toAdd x).1)
  have hmem : Multiplicative.ofAdd ((k, 1) : ℤ × ℤ) ∈
      Submonoid.closure (F : Set (Multiplicative (ℤ × ℤ))) := by
    rw [← SetLike.mem_coe, hF]
    left
    change (0 : ℤ) < 1
    norm_num
  have hF' := (key _ hmem).2.2 rfl
  exact hk (Finset.mem_image.mpr ⟨_, hF', rfl⟩)

lemma fgZ2 : Group.FG (Multiplicative (ℤ × ℤ)) := by
  have : AddGroup.FG (ℤ × ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  infer_instance

end OMA.P_mo_390737

open OMA.P_mo_390737 in
theorem OMA.solution : type_of% @OMA.S_mo_390737.main := by
  refine ⟨fun G _ _ M => ⟨forward G M, fun h => realize G M h.1 h.2⟩, fgZ2, ?_⟩
  obtain ⟨T, τ, A, hadm, S, hS⟩ := realize (Multiplicative (ℤ × ℤ)) Mz Mz_one Mz_mul
  refine ⟨T, τ, A, hadm, S, ?_⟩
  rw [hS]
  exact Mz_not_fg
