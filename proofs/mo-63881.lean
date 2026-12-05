import OMAStatements.S_mo_63881

namespace OMA.P63881

open OMA.S_mo_63881

/-- The induced subgraph on the first `m` vertices. -/
def pre {N : ℕ} (G : SimpleGraph (Fin N)) {m : ℕ} (hm : m ≤ N) : SimpleGraph (Fin m) :=
  G.comap (Fin.castLE hm)

lemma pre_noShort {N k : ℕ} (G : SimpleGraph (Fin N)) {m : ℕ} (hm : m ≤ N)
    (h0 : ¬ ShortCycle G k) : ¬ ShortCycle (pre G hm) k := by
  rintro ⟨v, p, hp, hl⟩
  apply h0
  let f : pre G hm →g G := ⟨Fin.castLE hm, fun h => h⟩
  have hinj : Function.Injective f := Fin.castLE_injective hm
  exact ⟨_, p.map f, (SimpleGraph.Walk.isCycle_map_iff_of_injective hinj).mpr hp,
    by simpa using hl⟩

lemma not_colorable {N l n : ℕ} (G : SimpleGraph (Fin N)) (hI : ¬ HasIndep G l)
    (hN : n * (l - 1) < N) : ¬ G.Colorable n := by
  rintro ⟨c⟩
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin n))) (f := c)
    (n := l - 1) (fun a _ => Finset.mem_univ _) (by simpa using hN)
  have hl' : l ≤ (Finset.univ.filter (fun x => c x = y)).card := by omega
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hl'
  apply hI
  refine ⟨s, hcard, ?_⟩
  intro u hu v hv huv hadj
  have hu' := hs (Finset.mem_coe.mp hu)
  have hv' := hs (Finset.mem_coe.mp hv)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu' hv'
  exact c.valid hadj (hu'.trans hv'.symm)

lemma pre_colorable_zero {N n : ℕ} (G : SimpleGraph (Fin N)) (h0 : 0 ≤ N) :
    (pre G h0).Colorable n :=
  SimpleGraph.Colorable.of_isEmpty n

lemma pre_full {N n : ℕ} (G : SimpleGraph (Fin N)) (hG : ¬ G.Colorable n) :
    ¬ (pre G (le_refl N)).Colorable n := by
  intro hc
  apply hG
  have hid : (Fin.castLE (le_refl N) : Fin N → Fin N) = id := funext fun u => Fin.ext rfl
  have e : pre G (le_refl N) = G := by
    ext u v
    simp only [pre, SimpleGraph.comap_adj, hid, id]
  rwa [e] at hc

lemma pre_step {N n m : ℕ} (G : SimpleGraph (Fin N)) (hm : m + 1 ≤ N)
    (hc : (pre G (show m ≤ N by omega)).Colorable n) : (pre G hm).Colorable (n + 1) := by
  obtain ⟨c⟩ := hc
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin (m + 1) =>
    if hv : v.val < m then Fin.castSucc (c ⟨v.val, hv⟩) else Fin.last n) ?_⟩
  intro u v huv
  have hne : u ≠ v := (pre G hm).ne_of_adj huv
  by_cases hu : u.val < m <;> by_cases hv : v.val < m
  · simp only [hu, hv, ↓reduceDIte]
    intro heq
    have h1 := Fin.castSucc_injective _ heq
    have hu2 : (Fin.castLE (show m ≤ N by omega) ⟨u.val, hu⟩ : Fin N) = Fin.castLE hm u := by
      ext; simp
    have hv2 : (Fin.castLE (show m ≤ N by omega) ⟨v.val, hv⟩ : Fin N) = Fin.castLE hm v := by
      ext; simp
    have hadj' : (pre G (show m ≤ N by omega)).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
      show G.Adj (Fin.castLE _ ⟨u.val, hu⟩) (Fin.castLE _ ⟨v.val, hv⟩)
      rw [hu2, hv2]
      exact huv
    exact c.valid hadj' h1
  · simp only [hu, hv, ↓reduceDIte]
    exact Fin.castSucc_ne_last _
  · simp only [hu, hv, ↓reduceDIte]
    exact (Fin.castSucc_ne_last _).symm
  · exact absurd (Fin.ext (by omega)) hne

lemma exact_chromatic {N n k : ℕ} (G : SimpleGraph (Fin N)) (hG : ¬ G.Colorable n)
    (h0 : ¬ ShortCycle G k) :
    ∃ (M : ℕ) (H : SimpleGraph (Fin M)), H.chromaticNumber = (n + 1 : ℕ) ∧ ¬ ShortCycle H k := by
  classical
  have hex : ∃ m, ∃ hm : m ≤ N, ¬ (pre G hm).Colorable n := ⟨N, le_refl N, pre_full G hG⟩
  set m0 := Nat.find hex with hm0def
  obtain ⟨hm0, hnc⟩ := Nat.find_spec hex
  have hpos : m0 ≠ 0 := by
    intro h
    have : IsEmpty (Fin m0) := by rw [h]; infer_instance
    exact hnc (SimpleGraph.Colorable.of_isEmpty n)
  obtain ⟨m, hm⟩ : ∃ m, m0 = m + 1 := ⟨m0 - 1, by omega⟩
  have hmin : ¬ ∃ hm' : m ≤ N, ¬ (pre G hm').Colorable n := Nat.find_min hex (by omega)
  have hcol : (pre G (show m ≤ N by omega)).Colorable n := by
    by_contra hc
    exact hmin ⟨by omega, hc⟩
  have hm1 : m + 1 ≤ N := by omega
  have hc1 := pre_step G hm1 hcol
  have hnc1 : ¬ (pre G hm1).Colorable n := by
    have e : ∀ (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N), a = b →
        ((pre G ha).Colorable n ↔ (pre G hb).Colorable n) := by
      intro a b ha hb hab
      subst hab
      rfl
    rw [← e m0 (m + 1) hm0 hm1 hm]
    exact hnc
  refine ⟨m + 1, pre G hm1, ?_, pre_noShort G hm1 h0⟩
  rw [Nat.cast_add, Nat.cast_one, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨hc1, hnc1⟩

end OMA.P63881

open OMA.S_mo_63881 OMA.P63881 in
theorem OMA.solution : type_of% @OMA.S_mo_63881.main := by
  rintro k hk ⟨L, hL⟩ r
  rcases r with _ | n
  · refine ⟨0, ⊥, ?_, ?_⟩
    · rw [Nat.cast_zero, SimpleGraph.chromaticNumber_eq_zero_iff]
      infer_instance
    · rintro ⟨v, -, -⟩
      exact v.elim0
  · set l : ℕ := max L (max 1 ((n + 1) ^ (2 * k))) with hl
    have hlL : L ≤ l := le_max_left _ _
    have hl1 : 1 ≤ l := le_trans (le_max_left _ _) (le_max_right _ _)
    have hlr : (n + 1) ^ (2 * k) ≤ l := le_trans (le_max_right _ _) (le_max_right _ _)
    have hx := hL l hlL
    set x : ℝ := (l : ℝ) ^ ((1 : ℝ) + 1 / (2 * (k : ℝ))) with hxdef
    have hlpos : (0 : ℝ) < l := by exact_mod_cast hl1
    have hk2 : (2 * k : ℕ) ≠ 0 := by omega
    have hroot : ((n + 1 : ℕ) : ℝ) ≤ (l : ℝ) ^ (1 / (2 * (k : ℝ))) := by
      have h1 : (((n + 1 : ℕ) : ℝ) ^ (2 * k)) ≤ (l : ℝ) := by exact_mod_cast hlr
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) by
        positivity)
      have h3 : (((n + 1 : ℕ) : ℝ) ^ (2 * k)) ^ (1 / (2 * (k : ℝ))) = ((n + 1 : ℕ) : ℝ) := by
        have := Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity) hk2
        rw [one_div]
        push_cast at this ⊢
        exact this
      rw [h3] at h2
      exact h2
    have hxge : (((n + 1) * l : ℕ) : ℝ) ≤ x := by
      rw [hxdef, Real.rpow_add hlpos, Real.rpow_one]
      push_cast
      have := mul_le_mul_of_nonneg_left hroot hlpos.le
      push_cast at this
      nlinarith [this]
    have hN0 : (n + 1) * l ≤ ⌊x⌋₊ := Nat.le_floor hxge
    have hnot : ¬ (∀ G : SimpleGraph (Fin ⌊x⌋₊), ShortCycle G k ∨ HasIndep G l) := by
      intro hall
      have hle : h k l ≤ ⌊x⌋₊ := by unfold h; exact Nat.sInf_le hall
      have hx0 : 0 ≤ x := by positivity
      have : ((h k l : ℕ) : ℝ) ≤ x :=
        le_trans (by exact_mod_cast hle) (Nat.floor_le hx0)
      linarith
    simp only [not_forall, not_or] at hnot
    obtain ⟨G0, hS, hI⟩ := hnot
    have hcnt : n * (l - 1) < ⌊x⌋₊ := by
      have h5 : n * (l - 1) ≤ n * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h6 : (n + 1) * l = n * l + l := by ring
      omega
    exact exact_chromatic G0 (not_colorable G0 hI hcnt) hS
