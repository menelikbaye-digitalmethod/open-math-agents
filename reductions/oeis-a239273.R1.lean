import OMAStatements.S_oeis_a239273

/-!
The bulk entropy follows from the gluing inequality for disjoint square
blocks and an elementary per-cell upper bound. The remaining analytic
inputs concern the linear boundary term and the residual constant.
-- Credit: @perturbedmuffin
-/

namespace OMA.R_oeis_a239273_R1

open OMA.S_oeis_a239273 Filter
open scoped Topology

private theorem flipFin (n : ℕ) :
    ∃ flip : Fin (2*n) → Fin (2*n), Function.Involutive flip ∧
      (∀ x, flip x ≠ x ∧ Nat.dist (flip x).val x.val ≤ 1) ∧
      ∀ x k, (flip x).val < 2*k ↔ x.val < 2*k := by
  let flip (x : Fin (2*n)) : Fin (2*n) :=
    ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by
      have hx := x.isLt
      split <;> omega⟩
  refine ⟨flip, ?_, ?_, ?_⟩
  · intro x
    apply Fin.ext
    change (if (flip x).val % 2 = 0 then (flip x).val + 1 else (flip x).val - 1) = x.val
    dsimp only [flip]
    split <;> split <;> omega
  · intro x
    constructor
    · intro h
      have hv := congrArg Fin.val h
      dsimp only [flip] at hv
      split at hv <;> omega
    · dsimp only [flip, Nat.dist]
      split <;> omega

  · intro x k
    dsimp only [flip]
    split <;> omega

private theorem count_mono : Monotone tilingCount := by
  classical
  intro m n hmn
  let T (k : ℕ) := {mate : Cell k → Cell k // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧ Nat.dist (mate u).1.val u.1.val ≤ 1 ∧
      Nat.dist (mate u).2.val u.2.val ≤ 1}
  obtain ⟨flip, hf, hloc, hcut⟩ := flipFin n
  let inside (u : Cell n) : Prop := u.1.val < 2*m ∧ u.2.val < 2*m
  let cut (u : Cell n) (hu : inside u) : Cell m := (⟨u.1.val, hu.1⟩, ⟨u.2.val, hu.2⟩)
  let embed (u : Cell m) : Cell n :=
    (Fin.castLE (by omega) u.1, Fin.castLE (by omega) u.2)
  have embed_inside (u : Cell m) : inside (embed u) := ⟨u.1.isLt, u.2.isLt⟩
  have cut_embed (u : Cell m) : cut (embed u) (embed_inside u) = u := by ext <;> rfl
  have embed_cut (u : Cell n) (hu : inside u) : embed (cut u hu) = u := by ext <;> rfl
  let toggle (u : Cell n) : Cell n := (u.1, flip u.2)
  have toggle_inside (u : Cell n) : inside (toggle u) ↔ inside u :=
    and_congr_right fun _ => hcut u.2 m
  have toggle_involutive : Function.Involutive toggle :=
    fun u => Prod.ext rfl (hf u.2)
  let paddedMate (t : T m) (u : Cell n) : Cell n :=
    if hu : inside u then embed (t.val (cut u hu)) else toggle u
  have on_embed (t : T m) (u : Cell m) :
      paddedMate t (embed u) = embed (t.val u) := by
    dsimp only [paddedMate]
    rw [dif_pos (embed_inside u), cut_embed]
  let padding (t : T m) : T n := by
    refine ⟨paddedMate t, ?_, ?_⟩
    · intro u
      by_cases hu : inside u
      · have he : paddedMate t u = embed (t.val (cut u hu)) := dif_pos hu
        rw [he, on_embed, t.property.1, embed_cut u hu]
      · have hout : ¬ inside (toggle u) := fun h => hu ((toggle_inside u).mp h)
        have he : paddedMate t u = toggle u := dif_neg hu
        have he' : paddedMate t (toggle u) = toggle (toggle u) := dif_neg hout
        rw [he, he']
        exact toggle_involutive u
    · intro u
      by_cases hu : inside u
      · dsimp only [paddedMate]
        rw [dif_pos hu]
        obtain ⟨hne, hr, hc⟩ := t.property.2 (cut u hu)
        refine ⟨?_, hr, hc⟩
        intro h
        apply hne
        have hh := h.trans (embed_cut u hu).symm
        exact Prod.ext (Fin.ext (congrArg (fun v : Cell n => v.1.val) hh))
          (Fin.ext (congrArg (fun v : Cell n => v.2.val) hh))
      · dsimp only [paddedMate]
        rw [dif_neg hu]
        refine ⟨fun h => (hloc u.2).1 (congrArg Prod.snd h), by simp [toggle], (hloc u.2).2⟩
  change Nat.card (T m) ≤ Nat.card (T n)
  apply Nat.card_le_card_of_injective padding
  intro t v h
  apply Subtype.ext
  funext u
  have he := congrArg (fun r : T n => r.val (embed u)) h
  change paddedMate t (embed u) = paddedMate v (embed u) at he
  rw [on_embed, on_embed] at he
  exact Prod.ext (Fin.ext (congrArg (fun w : Cell n => w.1.val) he))
    (Fin.ext (congrArg (fun w : Cell n => w.2.val) he))

private theorem glue_exact (m k : ℕ) : tilingCount m ^ (k^2) ≤ tilingCount (k*m) := by
  let T (j : ℕ) := {mate : Cell j → Cell j // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧ Nat.dist (mate u).1.val u.1.val ≤ 1 ∧
      Nat.dist (mate u).2.val u.2.val ≤ 1}
  let side : Fin k × Fin (2*m) ≃ Fin (2*(k*m)) :=
    finProdFinEquiv.trans (finCongr (by ac_rfl))
  let cells : (Fin k × Fin k) × Cell m ≃ Cell (k*m) :=
    (Equiv.prodProdProdComm (Fin k) (Fin k) (Fin (2*m)) (Fin (2*m))).trans
      (Equiv.prodCongr side side)
  let mate (tiles : (Fin k × Fin k) → T m) (u : Cell (k*m)) : Cell (k*m) :=
    let (b, v) := cells.symm u
    cells (b, (tiles b).val v)
  have mate_in_block (tiles : (Fin k × Fin k) → T m) (b : Fin k × Fin k) (u : Cell m) :
      mate tiles (cells (b, u)) = cells (b, (tiles b).val u) := by
    dsimp only [mate]
    rw [cells.symm_apply_apply]
  let glue (tiles : (Fin k × Fin k) → T m) : T (k*m) := by
    refine ⟨mate tiles, ?_, ?_⟩
    · intro u
      obtain ⟨⟨b, v⟩, rfl⟩ := cells.surjective u
      change mate tiles (mate tiles (cells (b, v))) = cells (b, v)
      calc
        mate tiles (mate tiles (cells (b, v))) =
            mate tiles (cells (b, (tiles b).val v)) :=
          congrArg (mate tiles) (mate_in_block tiles b v)
        _ = cells (b, v) := by rw [mate_in_block tiles b, (tiles b).property.1 v]
    · intro u
      obtain ⟨⟨b, v⟩, rfl⟩ := cells.surjective u
      rw [mate_in_block]
      have hv := (tiles b).property.2 v
      refine ⟨fun h => hv.1 (congrArg Prod.snd (cells.injective h)), ?_, ?_⟩
      · change Nat.dist (((tiles b).val v).1.val + 2*m*b.1.val) (v.1.val + 2*m*b.1.val) ≤ 1
        simpa only [Nat.dist_add_add_right] using hv.2.1
      · change Nat.dist (((tiles b).val v).2.val + 2*m*b.2.val) (v.2.val + 2*m*b.2.val) ≤ 1
        simpa only [Nat.dist_add_add_right] using hv.2.2
  have hinj : Function.Injective glue := by
    intro tiles other h
    funext b
    apply Subtype.ext
    funext u
    have he := congrArg (fun t : T (k*m) => t.val (cells (b, u))) h
    change mate tiles (cells (b, u)) = mate other (cells (b, u)) at he
    simp only [mate_in_block] at he
    exact congrArg Prod.snd (cells.injective he)
  have hc := Nat.card_le_card_of_injective glue hinj
  simpa only [tilingCount, T, Nat.card_fun, Nat.card_prod, Nat.card_fin, pow_two] using hc

private theorem block_bound (k n : ℕ) :
    tilingCount k ^ ((n/k)^2) ≤ tilingCount n :=
  (glue_exact k (n/k)).trans (count_mono (Nat.div_mul_le_self n k))

private theorem count_pos (n : ℕ) : 0 < tilingCount n := by
  classical
  obtain ⟨flip, hf, hloc, _⟩ := flipFin n
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨fun u => (flip u.1, u.2), ?_, ?_⟩⟩, inferInstance⟩
  · intro u
    exact Prod.ext (hf u.1) rfl
  · intro u
    refine ⟨fun h => (hloc u.1).1 (congrArg Prod.fst h), (hloc u.1).2, by simp⟩

private theorem count_one_large : 1 < tilingCount 1 := by
  classical
  obtain ⟨flip, hf, hloc, _⟩ := flipFin 1
  unfold tilingCount
  apply Finite.one_lt_card_iff_nontrivial.mpr
  let vertical : {mate : Cell 1 → Cell 1 // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧ Nat.dist (mate u).1.val u.1.val ≤ 1 ∧
      Nat.dist (mate u).2.val u.2.val ≤ 1} :=
    ⟨fun u => (flip u.1, u.2), fun u => Prod.ext (hf u.1) rfl, fun u =>
      ⟨fun h => (hloc u.1).1 (congrArg Prod.fst h), (hloc u.1).2, by simp⟩⟩
  let horizontal : {mate : Cell 1 → Cell 1 // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧ Nat.dist (mate u).1.val u.1.val ≤ 1 ∧
      Nat.dist (mate u).2.val u.2.val ≤ 1} :=
    ⟨fun u => (u.1, flip u.2), fun u => Prod.ext rfl (hf u.2), fun u =>
      ⟨fun h => (hloc u.2).1 (congrArg Prod.snd h), by simp, (hloc u.2).2⟩⟩
  refine ⟨vertical, horizontal, ?_⟩
  intro h
  have hx : flip (0 : Fin 2) = 0 :=
    congrArg (fun t => (t.val ((0 : Fin 2), (0 : Fin 2))).1) h
  exact (hloc 0).1 hx

private theorem count_upper (n : ℕ) : tilingCount n ≤ 9^(4*n^2) := by
  classical
  unfold tilingCount
  let encode (t : {mate : Cell n → Cell n // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧ Nat.dist (mate u).1.val u.1.val ≤ 1 ∧
      Nat.dist (mate u).2.val u.2.val ≤ 1}) (u : Cell n) : Fin 3 × Fin 3 :=
    (⟨(t.val u).1.val + 1 - u.1.val, by
      have h := (t.property.2 u).2.1
      unfold Nat.dist at h
      omega⟩,
     ⟨(t.val u).2.val + 1 - u.2.val, by
      have h := (t.property.2 u).2.2
      unfold Nat.dist at h
      omega⟩)
  have hinj : Function.Injective encode := by
    intro t v h
    apply Subtype.ext
    funext u
    have he := congrFun h u
    apply Prod.ext <;> apply Fin.ext
    · have heval := congrArg (fun d : Fin 3 × Fin 3 => d.1.val) he
      have ht := (t.property.2 u).2.1
      have hv := (v.property.2 u).2.1
      dsimp [encode] at heval
      unfold Nat.dist at ht hv
      omega
    · have heval := congrArg (fun d : Fin 3 × Fin 3 => d.2.val) he
      have ht := (t.property.2 u).2.2
      have hv := (v.property.2 u).2.2
      dsimp [encode] at heval
      unfold Nat.dist at ht hv
      omega
  have h := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_fun, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin] at h
  simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

/-- The free-boundary square counts have a positive entropy per cell. -/
theorem bulk_limit :
    ∃ s : ℝ, 0 < s ∧ Tendsto
      (fun n : ℕ => Real.log (tilingCount n : ℝ) / (4*(n : ℝ)^2)) atTop (𝓝 s) := by
  let a (n : ℕ) : ℝ := Real.log (tilingCount n : ℝ) / (4*(n : ℝ)^2)
  let A : Set ℝ := a '' Set.Ioi 0
  let s : ℝ := sSup A
  have h1 : a 1 ∈ A := ⟨1, by simp, rfl⟩
  have hb : BddAbove A := by
    refine ⟨Real.log 9, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    have hp : (0 : ℝ) < tilingCount n := by exact_mod_cast count_pos n
    have hu : (tilingCount n : ℝ) ≤ 9^(4*n^2 : ℕ) := by exact_mod_cast count_upper n
    have hlog := Real.log_le_log hp hu
    rw [Real.log_pow] at hlog
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4*(n : ℝ)^2)).mpr
    push_cast at hlog
    simpa [mul_comm] using hlog
  have hp : 0 < s := by
    apply lt_of_lt_of_le _ (le_csSup hb h1)
    have h : (1 : ℝ) < tilingCount 1 := by exact_mod_cast count_one_large
    exact div_pos (Real.log_pos h) (by norm_num)
  refine ⟨s, hp, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro y hy
    obtain ⟨_, ⟨k, hk, rfl⟩, hyk⟩ := exists_lt_of_lt_csSup ⟨a 1, h1⟩ hy
    change 0 < k at hk
    let g (n : ℕ) : ℝ := (((n/k*k : ℕ) : ℝ) / n)^2 * a k
    have hr := tendsto_mod_div_atTop_nhds_zero_nat hk
    have ht : Tendsto (fun n : ℕ => ((n/k*k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      apply (show Tendsto (fun n : ℕ => 1 - ((n%k : ℕ) : ℝ)/n) atTop (𝓝 1) by
        simpa using tendsto_const_nhds.sub hr).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have he := congrArg (fun j : ℕ => (j : ℝ)) (Nat.div_add_mod n k)
      push_cast at he ⊢
      field_simp
      linarith
    have hg : Tendsto g atTop (𝓝 (a k)) := by
      simpa [g] using (ht.pow 2).mul_const (a k)
    filter_upwards [(tendsto_order.1 hg).1 y hyk, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    apply hn.trans_le
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < tilingCount k := by exact_mod_cast count_pos k
    have hglue : (tilingCount k : ℝ)^((n/k)^2) ≤ tilingCount n := by
      exact_mod_cast block_bound k n
    have hlog := Real.log_le_log (pow_pos hkpos _) hglue
    rw [Real.log_pow] at hlog
    have hform : g n = ((n/k : ℕ) : ℝ)^2 * Real.log (tilingCount k : ℝ) /
        (4 * (n : ℝ)^2) := by
      unfold g a
      push_cast
      field_simp
    rw [hform]
    push_cast at hlog
    exact div_le_div_of_nonneg_right hlog (by positivity)
  · intro y hy
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (le_csSup hb ⟨n, hn, rfl⟩).trans_lt hy

/-- Gluing four squares gains exponentially many seam-crossing matchings. -/
def H1 : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop,
    γ * n ≤ Real.log (tilingCount (2*n) : ℝ) - 4 * Real.log (tilingCount n : ℝ)

/-- The first-order boundary rate exists. -/
def H2 : Prop :=
  ∀ s : ℝ, 0 < s →
    Tendsto (fun n : ℕ => Real.log (tilingCount n : ℝ) / (4*(n : ℝ)^2)) atTop (𝓝 s) →
    ∃ b : ℝ, Tendsto
      (fun n : ℕ => (Real.log (tilingCount n : ℝ) - 4*s*(n : ℝ)^2) / n)
      atTop (𝓝 b)

/-- After subtracting the bulk and linear boundary terms, the log count converges. -/
def H3 : Prop :=
  ∀ s b : ℝ, 0 < s → b < 0 →
    Tendsto (fun n : ℕ => (Real.log (tilingCount n : ℝ) - 4*s*(n : ℝ)^2) / n)
      atTop (𝓝 b) →
    ∃ a : ℝ, Tendsto
      (fun n : ℕ => Real.log (tilingCount n : ℝ) - 4*s*(n : ℝ)^2 - b*n)
      atTop (𝓝 a)

theorem boundary_neg (hseam : H1) {s b : ℝ}
    (h : Tendsto (fun n : ℕ => (Real.log (tilingCount n : ℝ) - 4*s*(n : ℝ)^2) / n)
      atTop (𝓝 b)) : b < 0 := by
  obtain ⟨γ, hγ, hgain⟩ := hseam
  have hdouble : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have hlim : Tendsto
      (fun n : ℕ => (Real.log (tilingCount (2*n) : ℝ) -
        4 * Real.log (tilingCount n : ℝ)) / n) atTop (𝓝 (2*b - 4*b)) := by
    apply (((h.comp hdouble).const_mul 2).sub (h.const_mul 4)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    field_simp; ring
  have hle : γ ≤ 2*b - 4*b := by
    apply ge_of_tendsto hlim
    filter_upwards [hgain, eventually_gt_atTop (0 : ℕ)] with n hg hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    exact (le_div_iff₀ hp).mpr hg
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a239273.main := by
  intro hseam hboundary hcorner
  obtain ⟨s, hs, hbulk⟩ := bulk_limit
  obtain ⟨b, hsurf⟩ := hboundary s hs hbulk
  have hb := boundary_neg hseam hsurf
  obtain ⟨a, ha⟩ := hcorner s b hs hb hsurf
  refine ⟨Real.exp a, Real.exp (-b), s, Real.exp_pos _, Real.one_lt_exp_iff.mpr (neg_pos.mpr hb),
    hs, hbulk, ?_⟩
  have h := Real.continuous_exp.continuousAt.tendsto.comp (ha.sub_const a)
  simp only [sub_self, Real.exp_zero] at h
  apply h.congr'
  filter_upwards [] with n
  have hp : (0 : ℝ) < tilingCount n := by exact_mod_cast count_pos n
  change Real.exp (Real.log (tilingCount n : ℝ) - 4*s*(n : ℝ)^2 - b*n - a) = _
  rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hp,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hsq : ((n^2 : ℕ) : ℝ) * (4*s) = 4*s*(n : ℝ)^2 := by push_cast; ring
  have hneg : (n : ℝ) * -b = -(b * n) := by ring
  rw [hsq, hneg, Real.exp_neg]
  field_simp

end OMA.R_oeis_a239273_R1
