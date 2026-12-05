import OMAStatements.S_mo_45637
import Mathlib

open OMA.S_mo_45637
open Filter Set Topology

private def ultrafilterCauchy : CauchyStructure ℕ where
  IsCauchy F := ∃ u : Ultrafilter ℕ, (u : Filter ℕ) = F
  proper := by
    rintro _ ⟨u, rfl⟩
    exact u.neBot
  pure_cauchy x := ⟨pure x, Ultrafilter.coe_pure x⟩
  finer := by
    rintro _ G ⟨u, rfl⟩ hG hle
    exact ⟨u, (u.unique hle hG).symm⟩
  common := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩ h
    have huv : u = v := Ultrafilter.eq_of_le (u.le_of_inf_neBot h)
    subst v
    exact ⟨u, by rw [sup_idem]⟩

private theorem inducesDiscrete : Induces ultrafilterCauchy := by
  intro U
  constructor
  · rintro _ x hx F ⟨u, hu⟩
    have hle : (pure x : Filter ℕ) ≤ (u : Filter ℕ) := by
      rw [hu]
      exact le_sup_right
    have heq := u.unique hle
    have hF : F ≤ (pure x : Filter ℕ) :=
      le_sup_left.trans (hu.symm.trans heq.symm).le
    exact hF (by simpa using hx)
  · intro _
    exact isOpen_discrete U

private theorem locallyEuclidean (x : ℕ) :
    ∃ (U : Set ℕ) (V : Set (Fin 0 → ℝ)),
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  refine ⟨{x}, univ, isOpen_discrete _, by simp, isOpen_univ, ⟨?_⟩⟩
  exact
    { toEquiv :=
        { toFun := fun _ => ⟨fun _ => 0, Set.mem_univ _⟩
          invFun := fun _ => ⟨x, by simp⟩
          left_inv := by
            intro z
            have hz : (z : ℕ) = x := z.property
            exact Subtype.ext hz.symm
          right_inv := fun z => Subtype.ext (funext fun i => Fin.elim0 i) }
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

private theorem hyperfilter_not_countablyGenerated :
    ¬ (↑(hyperfilter ℕ) : Filter ℕ).IsCountablyGenerated := by
  intro hgen
  have := hgen
  obtain ⟨B, hanti, hB⟩ := (↑(hyperfilter ℕ) : Filter ℕ).exists_antitone_seq
  have hnext (i k : ℕ) : ∃ j ∈ B i, k < j := by
    by_contra! h
    have hfinite : (B i).Finite := (Set.finite_Icc 0 k).subset (by
      intro j hj
      exact ⟨Nat.zero_le j, h j hj⟩)
    exact hfinite.notMem_hyperfilter (hB.mpr ⟨i, Subset.rfl⟩)
  choose next hmem hgt using hnext
  let a : ℕ → ℕ := Nat.rec (next 0 0) (fun n x => next (n + 1) x)
  have ha (n : ℕ) : a n ∈ B n := by
    cases n with
    | zero => exact hmem 0 0
    | succ n => exact hmem (n + 1) (a n)
  have hinj : Function.Injective a :=
    (strictMono_nat_of_lt_succ (fun n => hgt (n + 1) (a n))).injective
  let E : Set ℕ := Set.range fun i : ℕ => a (2 * i)
  rcases (hyperfilter ℕ).mem_or_compl_mem E with hE | hE
  · obtain ⟨i, hi⟩ := hB.mp hE
    have hx : a (2 * i + 1) ∈ B i := hanti (show i ≤ 2 * i + 1 by omega) (ha _)
    obtain ⟨j, hj⟩ := hi hx
    have heq : 2 * j = 2 * i + 1 := hinj hj
    omega
  · obtain ⟨i, hi⟩ := hB.mp hE
    have hx : a (2 * i) ∈ B i := hanti (show i ≤ 2 * i by omega) (ha _)
    exact hi hx ⟨i, rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_45637.main) := by
  intro h
  obtain ⟨n, f, _, hf⟩ := h ℕ 0 ultrafilterCauchy inducesDiscrete locallyEuclidean
  let u := hyperfilter ℕ
  have hu : Cauchy (map f (u : Filter ℕ)) := (hf _).mp ⟨u, rfl⟩
  have : (map f (u : Filter ℕ)).NeBot := hu.1
  obtain ⟨z, hz⟩ := cauchy_iff_exists_le_nhds.mp hu
  let F := comap f (𝓝 z)
  have huF : (u : Filter ℕ) ≤ F := map_le_iff_le_comap.mp hz
  have : F.NeBot := neBot_of_le huF
  have hF : Cauchy (map f F) := cauchy_nhds.mono map_comap_le
  obtain ⟨v, hv⟩ := (hf F).mpr hF
  have huv : u = v := Ultrafilter.eq_of_le (hv.symm ▸ huF)
  have hUF : (u : Filter ℕ) = F := (congrArg Ultrafilter.toFilter huv).trans hv
  have hgen : F.IsCountablyGenerated := inferInstance
  exact hyperfilter_not_countablyGenerated (hUF.symm ▸ hgen)
