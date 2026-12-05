import OMAStatements.S_mo_134280
import Mathlib

open OMA.S_mo_134280

namespace OMA.P_mo_134280

lemma unit_nonempty {n : ℕ} (hn : 3 ≤ n) : (CenteredUnit n).Nonempty := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let v : Vec n := WithLp.toLp 2 ((Pi.single i 1 : Fin n → ℝ) - Pi.single j 1)
  have hvi : v i = 1 := by
    change (Pi.single i 1 : Fin n → ℝ) i - (Pi.single j 1 : Fin n → ℝ) i = 1
    simp [hij]
  have hv : v ≠ 0 := by
    intro hv
    have := congrArg (fun w : Vec n => w i) hv
    simp [hvi] at this
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
  · change ∑ a, ‖v‖⁻¹ * ((Pi.single i 1 : Fin n → ℝ) a - (Pi.single j 1 : Fin n → ℝ) a) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp

lemma unit_compact (n : ℕ) : IsCompact (CenteredUnit n) := by
  have hc : Continuous (fun x : Vec n => ∑ i, x i) :=
    continuous_finsetSum _ (fun i _ => PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i)
  have hclosed : IsClosed {x : Vec n | (∑ i, x i) = 0} :=
    isClosed_eq hc continuous_const
  have hEq : CenteredUnit n = Metric.sphere (0 : Vec n) 1 ∩ {x | (∑ i, x i) = 0} := by
    ext x
    change (‖x‖ = 1 ∧ _) ↔ (dist x 0 = 1 ∧ _)
    rw [dist_zero_right]
    rfl
  rw [hEq]
  exact (isCompact_sphere (0 : Vec n) 1).inter_right hclosed

lemma energy_continuous {n : ℕ} (G : SimpleGraph (Fin n)) : Continuous (Energy G) := by
  classical
  unfold Energy
  refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_).div_const 2
  by_cases h : G.Adj i j
  · simp only [h, if_true]
    have hcoord (a : Fin n) : Continuous (fun x : Vec n => x a) :=
      PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a
    fun_prop
  · simpa [h] using (continuous_const : Continuous (fun _ : Vec n => (0 : ℝ)))

lemma energy_pos {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    {x : Vec n} (hx : x ∈ CenteredUnit n) : 0 < Energy G x := by
  classical
  let q (i j : Fin n) := if G.Adj i j then (x i - x j) ^ 2 else 0
  have hq (i j : Fin n) : 0 ≤ q i j := by
    dsimp [q]
    split <;> positivity
  change 0 < (∑ i, ∑ j, q i j) / 2
  apply div_pos _ (by norm_num)
  by_contra! h
  have edge_eq {i j : Fin n} (hij : G.Adj i j) : x i = x j := by
    have h₁ : q i j ≤ ∑ b, q i b :=
      Finset.single_le_sum (fun b _ => hq i b) (Finset.mem_univ j)
    have h₂ : (∑ b, q i b) ≤ ∑ a, ∑ b, q a b :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hq a b) (Finset.mem_univ i)
    have : (x i - x j)^2 ≤ 0 := by simpa [q, hij] using h₁.trans (h₂.trans h)
    nlinarith [sq_nonneg (x i - x j)]
  have same {i j : Fin n} (p : G.Walk i j) : x i = x j := by
    induction p with
    | nil => rfl
    | cons hEdge _ ih => exact (edge_eq hEdge).trans ih
  let i : Fin n := hG.nonempty.some
  have hc (j : Fin n) : x j = x i := by
    obtain ⟨p⟩ := hG j i
    exact same p
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.isLt.pos
  have hs := hx.2
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hz : x i = 0 := (mul_eq_zero.mp hs).resolve_left hn.ne'
  have hx0 : x = 0 := by
    ext j
    simpa [hz] using hc j
  simpa [hx0] using hx.1

lemma energy_split {n : ℕ} {G C : SimpleGraph (Fin n)} (hCG : C ≤ G) (x : Vec n) :
    Energy G x = Energy (G \ C) x + Energy C x := by
  classical
  unfold Energy
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hC : C.Adj i j
  · simp [SimpleGraph.sdiff_adj, hC, hCG hC]
  · simp [SimpleGraph.sdiff_adj, hC]

end OMA.P_mo_134280

open OMA.P_mo_134280

theorem OMA.solution : type_of% @OMA.S_mo_134280.main := by
  classical
  intro n hn
  have hne := unit_nonempty hn
  have hcompact := unit_compact n
  let minimum (C : SimpleGraph (Fin n)) :=
    if C.Connected then sInf (Energy C '' CenteredUnit n) else 1
  have hmin (C : SimpleGraph (Fin n)) : 0 < minimum C := by
    unfold minimum
    split_ifs with hC
    · obtain ⟨x, hx, hleast⟩ := hcompact.exists_isMinOn hne (energy_continuous C).continuousOn
      have h : IsLeast (Energy C '' CenteredUnit n) (Energy C x) := by
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact hleast hy
      rw [h.csInf_eq]
      exact energy_pos C hC hx
    · norm_num
  obtain ⟨ε, hε, hbound⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => 0) hmin
  refine ⟨ε, hε, ?_⟩
  intro G C hCG hC
  obtain ⟨x, hx, hxmax⟩ := hcompact.exists_isMaxOn hne (energy_continuous (G \ C)).continuousOn
  have hgreatest : IsGreatest (Energy (G \ C) '' CenteredUnit n) (Energy (G \ C) x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hxmax hy
  have hmax := hgreatest.csSup_eq
  have hg : Energy G x ≤ LaplacianIndex G :=
    le_csSup (hcompact.image (energy_continuous G)).bddAbove ⟨x, hx, rfl⟩
  have hxc : minimum C ≤ Energy C x := by
    simp only [minimum, hC, if_true]
    exact csInf_le (hcompact.image (energy_continuous C)).bddBelow ⟨x, hx, rfl⟩
  have hεC := hbound C
  change ε ≤ LaplacianIndex G - sSup (Energy (G \ C) '' CenteredUnit n)
  rw [hmax]
  rw [energy_split hCG] at hg
  linarith
