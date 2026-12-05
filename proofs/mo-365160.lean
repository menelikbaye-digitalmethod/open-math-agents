import OMAStatements.S_mo_365160
import Mathlib

/-
Disproof: the set `SS` of the question is not `F_σδ`. The answer on the page (Ville Salo) gets this
from a continuous reduction of every `Σ^0_3` set to `SS`. The argument below is different and
self-contained: a Baire category argument inside suitable closed subsets of `ℤ^ω`.

Write `T_k(t) = t*_{σ^k t} = sup_n F^n(|t_{n+k}|)`.

Suppose `SS = ⋂ n, ⋃ m, C n m` with all `C n m` closed, and let `G n` be the complement of
`⋃ m, C n m`. Each `G n` is a `G_δ` set disjoint from `SS`, and the complement of `SS` is the union
of the `G n`.

For a sequence `s` and a length `L` let `Y s L` be the set of all `t` that agree with `s` before
`L` and satisfy `T_L(t) ≤ 2`, i.e. `F^n(|t_{n+L}|) ≤ 2` for all `n`. It is closed, hence a Baire
space. Inside `Y s L` say that position `j + L` is a certificate if `F^j(|t_{j+L}| + 1) > 2`: the
entry there is as large as the bound `T_L ≤ 2` allows.

1. (`cert_lower`, `D_subset`) A certificate at `j + L` forces `T_{i+L}(t) > i + 1` for all `i ≤ j`.
   This uses `F^i(i + 2) ≤ 2` (`iter_growth`) and `F^n(x) ≥ F^n(x + 1) - 1` (`iter_sub_one`). So a
   sequence with certificates arbitrarily far out has `T_k → ∞`: the set `D L` of these sequences
   is contained in `SS`. It is a `G_δ` set (`isGδ_D`) and it is dense in `Y s L` (`exists_mem_D`:
   keep a finite initial part and put maximal entries everywhere after it).
2. (`step`) Let `G` be a `G_δ` set disjoint from `SS`. Then `G ∩ Y s L` is not dense in `Y s L`,
   since otherwise it would meet the dense `G_δ` set `D L ∩ Y s L` by the Baire category theorem.
   So there are a point `s'` of `Y s L` and a length `L' > L` such that `Y s' L'` is disjoint from
   `G`; moreover `Y s' L'` is contained in `Y s L` (`Y_subset`).
3. (`OMA.disproof`) Iterating step 2 with `G 0, G 1, ...` gives `(s_n, L_n)` with `L_n` strictly
   increasing, `s_{n+1}` in `Y s_n L_n` and `Y s_{n+1} L_{n+1}` disjoint from `G n`. The sequence
   `s*` with `s*_i = (s_{i+1})_i` lies in every `Y s_n L_n`. Hence `T_{L_n}(s*) ≤ 2` for all `n`,
   so `s*` is not in `SS` (`not_mem_SS`) and must lie in some `G n`; but `s*` lies in
   `Y s_{n+1} L_{n+1}`, which is disjoint from `G n`. Contradiction.
-/

open Filter Topology Set

namespace OMA.Aux365160

open OMA.S_mo_365160

theorem F_def (t : ℝ) : F t = Real.log (t + 1) := rfl

theorem F_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F x := Real.log_nonneg (by linarith)

theorem F_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F x ≤ F y :=
  Real.log_le_log (by linarith) (by linarith)

theorem F_le_self {x : ℝ} (hx : 0 ≤ x) : F x ≤ x := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x + 1 by linarith)
  rw [F_def]; linarith

theorem F_zero : F 0 = 0 := by simp [F]

theorem iter_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F^[n] x := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (F_nonneg hx)

theorem iter_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F^[n] x ≤ F^[n] y := by
  induction n generalizing x y with
  | zero => simpa using hxy
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (F_nonneg hx) (F_mono hx hxy)

theorem iter_le_self (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : F^[n] x ≤ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (F_nonneg hx)).trans (F_le_self hx)

theorem iter_zero (n : ℕ) : F^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, F_zero, ih]

theorem F_add_one_le {y : ℝ} (hy : 2 ≤ y) : F (y + 1) ≤ y := by
  rw [F_def, Real.log_le_iff_le_exp (by linarith)]
  have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ y by linarith)
  nlinarith

theorem iter_growth (j : ℕ) {x : ℝ} (hx : 2 ≤ x) : F^[j] (x + j) ≤ x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : F (x + ((j + 1 : ℕ) : ℝ)) ≤ x + j := by
      have := F_add_one_le (y := x + j) (by linarith)
      push_cast
      rw [← add_assoc]
      exact this
    have h0 : (0 : ℝ) ≤ x + ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (iter_mono j (F_nonneg h0) h1).trans ih

theorem F_sub_one {y : ℝ} (hy : 0 ≤ y) : F y - 1 ≤ F (max (y - 1) 0) := by
  rcases le_total 1 y with h | h
  · rw [max_eq_left (by linarith), F_def, F_def]
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h1 : Real.log (y + 1) ≤ Real.log (Real.exp 1 * y) := by
      apply Real.log_le_log (by linarith)
      nlinarith
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp] at h1
    have h2 : y - 1 + 1 = y := by ring
    rw [h2]; linarith
  · rw [max_eq_right (by linarith), F_zero]
    have := F_le_self hy
    linarith

theorem iter_sub_one (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : F^[n] (x + 1) - 1 ≤ F^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h0 : 0 ≤ F^[n] (x + 1) := iter_nonneg n (by linarith)
    have h1 : max (F^[n] (x + 1) - 1) 0 ≤ F^[n] x := max_le ih (iter_nonneg n hx)
    exact (F_sub_one h0).trans (F_mono (le_max_right _ _) h1)

theorem iter_unbounded (j : ℕ) : ∀ y : ℝ, ∃ v : ℕ, y < F^[j] (v : ℝ) := by
  induction j with
  | zero => intro y; simpa using exists_nat_gt y
  | succ j ih =>
    intro y
    obtain ⟨v, hv⟩ := ih (Real.exp y)
    refine ⟨v, ?_⟩
    rw [Function.iterate_succ_apply', F_def,
      Real.lt_log_iff_exp_lt (by have := Real.exp_pos y; linarith)]
    linarith

theorem exists_cert (j : ℕ) : ∃ w : ℕ, F^[j] (w : ℝ) ≤ 2 ∧ 2 < F^[j] ((w : ℝ) + 1) := by
  classical
  have h := iter_unbounded j 2
  have h0 : Nat.find h ≠ 0 := by
    intro h0
    have h1 := Nat.find_spec h
    rw [h0] at h1
    norm_num [iter_zero] at h1
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨w, ?_, ?_⟩
  · have h1 := Nat.find_min h (m := w) (by omega)
    exact not_lt.1 h1
  · have h1 := Nat.find_spec h
    rw [hw] at h1
    simpa using h1

/-- The sequences that agree with `s` before `L` and have `t*_{σ^L t} ≤ 2`. -/
def Y (s : ℕ → ℤ) (L : ℕ) : Set (ℕ → ℤ) :=
  {t | (∀ i < L, t i = s i) ∧ ∀ n : ℕ, F^[n] ((|t (n + L)| : ℤ) : ℝ) ≤ 2}

/-- The entry at position `j + L` is the largest one allowed by the bound `t*_{σ^L t} ≤ 2`. -/
def Cert (L : ℕ) (t : ℕ → ℤ) (j : ℕ) : Prop :=
  2 < F^[j] (((|t (j + L)| : ℤ) : ℝ) + 1)

/-- Sequences with such maximal entries arbitrarily far out. -/
def D (L : ℕ) : Set (ℕ → ℤ) := {t | ∀ N : ℕ, ∃ j, N ≤ j ∧ Cert L t j}

theorem shift_iterate (k : ℕ) (s : ℕ → ℤ) (n : ℕ) : shift^[k] s n = s (n + k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem tStar_shift (k : ℕ) (s : ℕ → ℤ) :
    tStar (shift^[k] s) = ⨆ n : ℕ, ((F^[n] ((|s (n + k)| : ℤ) : ℝ) : ℝ) : EReal) := by
  simp only [tStar, shift_iterate]

theorem cert_lower {L : ℕ} {t : ℕ → ℤ} {j : ℕ} (h : Cert L t j) {i : ℕ} (hi : i ≤ j) :
    (i : ℝ) + 1 < F^[j - i] ((|t (j + L)| : ℤ) : ℝ) := by
  have ha0 : (0 : ℝ) ≤ ((|t (j + L)| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg (t (j + L))
  have hy0 : 0 ≤ F^[j - i] (((|t (j + L)| : ℤ) : ℝ) + 1) := iter_nonneg _ (by linarith)
  have h1 : F^[i] (F^[j - i] (((|t (j + L)| : ℤ) : ℝ) + 1)) =
      F^[j] (((|t (j + L)| : ℤ) : ℝ) + 1) := by
    rw [← Function.iterate_add_apply]; congr 1; omega
  have h2 : (i : ℝ) + 2 < F^[j - i] (((|t (j + L)| : ℤ) : ℝ) + 1) := by
    by_contra hcon
    rw [not_lt] at hcon
    have h3 := iter_mono i hy0 hcon
    have h4 := iter_growth i (x := 2) le_rfl
    rw [add_comm] at h4
    rw [h1] at h3
    exact absurd h (not_lt.2 (h3.trans h4))
  have h5 := iter_sub_one (j - i) ha0
  linarith

theorem D_subset (L : ℕ) : D L ⊆ SS := by
  intro t ht
  show Tendsto (fun k : ℕ => tStar (shift^[k] t)) atTop (𝓝 ⊤)
  rw [EReal.tendsto_nhds_top_iff_real]
  intro x
  obtain ⟨m, hm⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop (m + L)] with k hk
  obtain ⟨i, rfl⟩ : ∃ i, k = i + L := ⟨k - L, by omega⟩
  obtain ⟨j, hij, hj⟩ := ht i
  have h1 := cert_lower hj hij
  rw [tStar_shift]
  have h2 : ((F^[j - i] ((|t (j + L)| : ℤ) : ℝ) : ℝ) : EReal) ≤
      ⨆ n : ℕ, ((F^[n] ((|t (n + (i + L))| : ℤ) : ℝ) : ℝ) : EReal) := by
    have h3 := le_iSup (fun n : ℕ => ((F^[n] ((|t (n + (i + L))| : ℤ) : ℝ) : ℝ) : EReal)) (j - i)
    have e : j - i + (i + L) = j + L := by omega
    simpa only [e] using h3
  refine lt_of_lt_of_le ?_ h2
  rw [EReal.coe_lt_coe_iff]
  have h4 : (m : ℝ) ≤ i := by exact_mod_cast (by omega : m ≤ i)
  linarith

theorem not_mem_SS {t : ℕ → ℤ}
    (h : ∀ N : ℕ, ∃ L, N ≤ L ∧ ∀ n : ℕ, F^[n] ((|t (n + L)| : ℤ) : ℝ) ≤ 2) : t ∉ SS := by
  intro ht
  have ht' : Tendsto (fun k : ℕ => tStar (shift^[k] t)) atTop (𝓝 ⊤) := ht
  rw [EReal.tendsto_nhds_top_iff_real] at ht'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht' 2)
  obtain ⟨L, hL, hb⟩ := h N
  have h1 := hN L hL
  rw [tStar_shift] at h1
  have h2 : (⨆ n : ℕ, ((F^[n] ((|t (n + L)| : ℤ) : ℝ) : ℝ) : EReal)) ≤ ((2 : ℝ) : EReal) :=
    iSup_le fun n => EReal.coe_le_coe_iff.2 (hb n)
  exact absurd h1 (not_lt.2 h2)

theorem Y_subset {s s' : ℕ → ℤ} {L L' : ℕ} (hs' : s' ∈ Y s L) (hL : L ≤ L') :
    Y s' L' ⊆ Y s L := by
  intro t ht
  refine ⟨fun i hi => ?_, fun n => ?_⟩
  · rw [ht.1 i (by omega), hs'.1 i hi]
  · by_cases hn : n + L < L'
    · rw [ht.1 _ hn]; exact hs'.2 n
    · obtain ⟨n', hn'⟩ : ∃ n', n + L = n' + L' := ⟨n + L - L', by omega⟩
      have hle : n' ≤ n := by omega
      have e : F^[n] ((|t (n' + L')| : ℤ) : ℝ) =
          F^[n - n'] (F^[n'] ((|t (n' + L')| : ℤ) : ℝ)) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [hn', e]
      have h0 : (0 : ℝ) ≤ F^[n'] ((|t (n' + L')| : ℤ) : ℝ) :=
        iter_nonneg _ (by exact_mod_cast abs_nonneg (t (n' + L')))
      exact (iter_le_self _ h0).trans (ht.2 n')

theorem isClosed_Y (s : ℕ → ℤ) (L : ℕ) : IsClosed (Y s L) := by
  have h : Y s L = (⋂ i, ⋂ (_ : i < L), (fun t : ℕ → ℤ => t i) ⁻¹' {s i}) ∩
      ⋂ n : ℕ, (fun t : ℕ → ℤ => t (n + L)) ⁻¹' {z : ℤ | F^[n] ((|z| : ℤ) : ℝ) ≤ 2} := by
    ext t; simp [Y]
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ => ?_)
    (isClosed_iInter fun n => ?_)
  · exact (isClosed_discrete _).preimage (continuous_apply i)
  · exact (isClosed_discrete _).preimage (continuous_apply (n + L))

theorem isGδ_D (L : ℕ) : IsGδ (D L) := by
  have h : D L = ⋂ N : ℕ, ⋃ j : ℕ, ⋃ (_ : N ≤ j),
      (fun t : ℕ → ℤ => t (j + L)) ⁻¹' {z : ℤ | 2 < F^[j] (((|z| : ℤ) : ℝ) + 1)} := by
    ext t; simp [D, Cert]
  rw [h]
  refine IsGδ.iInter_of_isOpen fun N => isOpen_iUnion fun j => isOpen_iUnion fun _ => ?_
  exact (isOpen_discrete _).preimage (continuous_apply (j + L))

theorem exists_cylinder {u : Set (ℕ → ℤ)} {x : ℕ → ℤ} (hu : u ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ t : ℕ → ℤ, (∀ i < N, t i = x i) → t ∈ u := by
  obtain ⟨c, ⟨z, n, rfl⟩, hxc, hcu⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℤ)).mem_nhds_iff.1 hu
  refine ⟨n, fun t ht => hcu ?_⟩
  rw [PiNat.mem_cylinder_iff] at hxc ⊢
  intro i hi
  rw [ht i hi, hxc i hi]

theorem exists_mem_D {s : ℕ → ℤ} {L : ℕ} {t : ℕ → ℤ} (ht : t ∈ Y s L) (N : ℕ) :
    ∃ t' ∈ Y s L, t' ∈ D L ∧ ∀ i < N, t' i = t i := by
  choose w hw1 hw2 using exists_cert
  refine ⟨fun i => if i < max N L then t i else (w (i - L) : ℤ),
    ⟨fun i hi => ?_, fun n => ?_⟩, fun M => ?_, fun i hi => ?_⟩
  · have h : i < max N L := lt_of_lt_of_le hi (le_max_right _ _)
    simp only [h, if_true]
    exact ht.1 i hi
  · by_cases h : n + L < max N L
    · simp only [h, if_true]; exact ht.2 n
    · simp only [h, if_false]
      have e : n + L - L = n := by omega
      rw [e]
      simpa using hw1 n
  · refine ⟨max M (max N L), le_max_left _ _, ?_⟩
    have h : ¬ (max M (max N L) + L < max N L) := by omega
    have e : max M (max N L) + L - L = max M (max N L) := by omega
    show 2 < F^[max M (max N L)] (((|(if max M (max N L) + L < max N L then t (max M (max N L) + L)
      else (w (max M (max N L) + L - L) : ℤ))| : ℤ) : ℝ) + 1)
    simp only [h, if_false]
    rw [e]
    simpa using hw2 (max M (max N L))
  · have h : i < max N L := lt_of_lt_of_le hi (le_max_left _ _)
    simp only [h, if_true]

theorem step {G : Set (ℕ → ℤ)} (hG : IsGδ G) (hGS : Disjoint G SS) (s : ℕ → ℤ) (L : ℕ) :
    ∃ (s' : ℕ → ℤ) (L' : ℕ), s' ∈ Y s L ∧ L < L' ∧ Disjoint (Y s' L') G := by
  have hYc : IsClosed (Y s L) := isClosed_Y s L
  have : TopologicalSpace.IsCompletelyMetrizableSpace (Y s L) :=
    hYc.isCompletelyMetrizableSpace
  have hne : (fun i => if i < L then s i else 0) ∈ Y s L := by
    refine ⟨fun i hi => by simp [hi], fun n => ?_⟩
    have h : ¬ (n + L < L) := by omega
    simp [h, iter_zero]
  have hG' : IsGδ ((Subtype.val : Y s L → (ℕ → ℤ)) ⁻¹' G) := hG.preimage continuous_subtype_val
  have hD' : IsGδ ((Subtype.val : Y s L → (ℕ → ℤ)) ⁻¹' D L) :=
    (isGδ_D L).preimage continuous_subtype_val
  have hDd : Dense ((Subtype.val : Y s L → (ℕ → ℤ)) ⁻¹' D L) := by
    intro y
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨u, hu, huU⟩ := (mem_nhds_subtype _ _ _).1 hU
    obtain ⟨N, hN⟩ := exists_cylinder hu
    obtain ⟨t', ht'Y, ht'D, ht'⟩ := exists_mem_D y.2 N
    exact ⟨⟨t', ht'Y⟩, huU (hN t' ht'), ht'D⟩
  have hnd : ¬ Dense ((Subtype.val : Y s L → (ℕ → ℤ)) ⁻¹' G) := by
    intro hd
    have hdd := Dense.inter_of_Gδ hG' hD' hd hDd
    have : Nonempty (Y s L) := ⟨⟨_, hne⟩⟩
    obtain ⟨y, hyG, hyD⟩ := hdd.nonempty
    exact (Set.disjoint_left.1 hGS hyG) (D_subset L hyD)
  obtain ⟨y, hy⟩ : ∃ y : Y s L, y ∉ closure ((Subtype.val : Y s L → (ℕ → ℤ)) ⁻¹' G) := by
    by_contra hcon
    exact hnd fun y => by_contra fun hy => hcon ⟨y, hy⟩
  rw [mem_closure_iff_nhds] at hy
  obtain ⟨U, hU, hUG⟩ : ∃ U ∈ 𝓝 y,
      ¬ (U ∩ (Subtype.val : Y s L → (ℕ → ℤ)) ⁻¹' G).Nonempty := by
    by_contra hcon
    exact hy fun U hU => by_contra fun h => hcon ⟨U, hU, h⟩
  obtain ⟨u, hu, huU⟩ := (mem_nhds_subtype _ _ _).1 hU
  obtain ⟨N, hN⟩ := exists_cylinder hu
  refine ⟨y.1, max N (L + 1), y.2, by omega, ?_⟩
  rw [Set.disjoint_left]
  intro t ht htG
  have htY : t ∈ Y s L := Y_subset y.2 (by omega) ht
  have htu : t ∈ u := hN t fun i hi => ht.1 i (by omega)
  exact hUG ⟨⟨t, htY⟩, huU htu, htG⟩

end OMA.Aux365160

open OMA.S_mo_365160 OMA.Aux365160 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365160.main) := by
  rintro ⟨C, hC, hS⟩
  have hG : ∀ n, IsGδ (⋃ m, C n m)ᶜ := fun n => by
    rw [Set.compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun m => (hC n m).isOpen_compl
  have hGS : ∀ n, Disjoint (⋃ m, C n m)ᶜ SS := fun n => by
    rw [Set.disjoint_left]
    intro t ht htS
    rw [hS] at htS
    exact ht (Set.mem_iInter.1 htS n)
  have hstep := fun n => step (hG n) (hGS n)
  choose f g hf hg hfg using hstep
  obtain ⟨q, hq⟩ : ∃ q : ℕ → (ℕ → ℤ) × ℕ,
      ∀ n, q (n + 1) = (f n (q n).1 (q n).2, g n (q n).1 (q n).2) :=
    ⟨fun n => Nat.rec ((fun _ => 0), 0) (fun n p => (f n p.1 p.2, g n p.1 p.2)) n, fun n => rfl⟩
  have hσ : ∀ n, (q (n + 1)).1 ∈ Y (q n).1 (q n).2 := fun n => by
    rw [hq]; exact hf n _ _
  have hℓ : ∀ n, (q n).2 < (q (n + 1)).2 := fun n => by
    rw [hq]; exact hg n _ _
  have hdis : ∀ n, Disjoint (Y (q (n + 1)).1 (q (n + 1)).2) (⋃ m, C n m)ᶜ := fun n => by
    rw [hq]; exact hfg n _ _
  have hℓn : ∀ n, n ≤ (q n).2 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := hℓ n; omega
  have hℓmono : ∀ m d, (q m).2 ≤ (q (m + d)).2 := by
    intro m d
    induction d with
    | zero => exact le_rfl
    | succ d ih => have := hℓ (m + d); exact ih.trans this.le
  have hchain : ∀ m d, (q (m + 1 + d)).1 ∈ Y (q m).1 (q m).2 := by
    intro m d
    induction d with
    | zero => exact hσ m
    | succ d ih =>
      have h1 : (q m).2 ≤ (q (m + 1 + d)).2 := by
        have := hℓmono m (1 + d); rwa [← add_assoc] at this
      exact Y_subset ih h1 (hσ (m + 1 + d))
  have hstar : ∀ m, (fun i => (q (i + 1)).1 i) ∈ Y (q m).1 (q m).2 := by
    intro m
    refine ⟨fun i hi => ?_, fun n => ?_⟩
    · show (q (i + 1)).1 i = (q m).1 i
      rcases lt_trichotomy (i + 1) m with h | h | h
      · obtain ⟨d, rfl⟩ : ∃ d, m = i + 1 + 1 + d := ⟨m - (i + 2), by omega⟩
        exact ((hchain (i + 1) d).1 i (by have := hℓn (i + 1); omega)).symm
      · rw [h]
      · obtain ⟨d, hd⟩ : ∃ d, i + 1 = m + 1 + d := ⟨i - m, by omega⟩
        rw [hd]; exact (hchain m d).1 i hi
    · show F^[n] ((|(q (n + (q m).2 + 1)).1 (n + (q m).2)| : ℤ) : ℝ) ≤ 2
      obtain ⟨d, hd⟩ : ∃ d, n + (q m).2 + 1 = m + 1 + d :=
        ⟨n + (q m).2 - m, by have := hℓn m; omega⟩
      rw [hd]; exact (hchain m d).2 n
  have hnot : (fun i => (q (i + 1)).1 i) ∉ SS :=
    not_mem_SS fun N => ⟨(q N).2, hℓn N, (hstar N).2⟩
  rw [hS] at hnot
  simp only [Set.mem_iInter, not_forall] at hnot
  obtain ⟨n, hn⟩ := hnot
  exact Set.disjoint_left.1 (hdis n) (hstar (n + 1)) hn
