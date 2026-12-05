import OMAReductions.R_Erdos101_erdos_101_R9

/-!
In a dense family, delete low-degree points together with their incident planes.
Send one point of the remaining core to vertical infinity. Its planes yield many
three-point columns, and each point of these columns retains high degree among
the nonvertical four-point lines. This reduces the bound to a local question
about incidences on full columns in an affine chart.
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R3

open scoped Classical

/-- Affine chart with a prescribed point at vertical infinity. Choose the line at
infinity through p avoiding all other points of V. The selected planes through p
become columns C, and the others become graphs with slope and intercept in L.
A point loses precisely its selected vertical incidence on passing to L. -/
def H1 : Prop :=
  ∀ (V W : Finset (Fin 3 → ℝ)), ∀ p ∈ V,
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (V.filter (fun v => dotProduct w v = 0)).card ≤ 4) →
    (∀ w ∈ W, w ≠ 0 ∧ (V.filter (fun v => dotProduct w v = 0)).card = 4) →
    (∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    ∃ (S L : Finset (ℝ × ℝ)) (C : Finset ℝ) (f : ↥(V.erase p) ≃ ↥S),
      C.card = (W.filter (fun w => dotProduct w p = 0)).card ∧
      (∀ x : ℝ, (S.filter (fun q => q.1 = x)).card ≤ 3) ∧
      (∀ x ∈ C, (S.filter (fun q => q.1 = x)).card = 3) ∧
      (∀ m b : ℝ, (S.filter (fun q => q.2 = m * q.1 + b)).card ≤ 4) ∧
      (∀ l ∈ L, (S.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4) ∧
      ∀ v : ↥(V.erase p), (W.filter (fun w => dotProduct w v.val = 0)).card =
        (L.filter (fun l => (f v).val.2 = l.1 * (f v).val.1 + l.2)).card +
          (if (f v).val.1 ∈ C then 1 else 0)

/-- Few triple columns can have all three of their points incident to many
four-point graphs. The constant K handles bounded configurations uniformly. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ,
    ∀ (S L : Finset (ℝ × ℝ)) (C : Finset ℝ),
      (∀ x : ℝ, (S.filter (fun q => q.1 = x)).card ≤ 3) →
      (∀ x ∈ C, (S.filter (fun q => q.1 = x)).card = 3) →
      (∀ m b : ℝ, (S.filter (fun q => q.2 = m * q.1 + b)).card ≤ 4) →
      (∀ l ∈ L, (S.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4) →
      (∀ q ∈ S, q.1 ∈ C → δ * S.card + K <
        ((L.filter (fun l => q.2 = l.1 * q.1 + l.2)).card : ℝ)) →
      (C.card : ℝ) ≤ δ * S.card + K

/-- Peeling a vertex of degree at most d costs at most d edges. Starting with
more than d edges per vertex leaves a nonempty core of minimum degree above d.
All surviving edges retain their entire original incidence sets. -/
lemma degree_core {α β : Type*} (r : β → α → Prop) (d : ℕ)
    (V : Finset α) (W : Finset β) (hd : V.card * d < W.card)
    (hsupport : ∀ w ∈ W, ∃ v ∈ V, r w v) :
    ∃ U ⊆ V, ∃ T ⊆ W, U.Nonempty ∧
      (∀ w ∈ T, U.filter (r w) = V.filter (r w)) ∧
      ∀ v ∈ U, d < (T.filter (fun w => r w v)).card := by
  classical
  by_cases low : ∃ v ∈ V, (W.filter (fun w => r w v)).card ≤ d
  · obtain ⟨v, hv, hlow⟩ := low
    let U := V.erase v
    let T := W.filter (fun w => ¬ r w v)
    have hsub : T ⊆ W := Finset.filter_subset _ _
    have intact (w) (hw : w ∈ T) : U.filter (r w) = V.filter (r w) := by
      have hmiss := (Finset.mem_filter.mp hw).2
      ext a
      by_cases h : a = v <;> simp [U, h, hmiss]
    have hcards : (W.filter (fun w => r w v)).card + T.card = W.card :=
      Finset.card_filter_add_card_filter_not ..
    have hsize : U.card + 1 = V.card := Finset.card_erase_add_one hv
    have hd' : U.card * d < T.card := by
      rw [← hsize, Nat.add_mul, one_mul] at hd
      omega
    have hsup' : ∀ w ∈ T, ∃ a ∈ U, r w a := by
      intro w hw
      obtain ⟨a, ha, hra⟩ := hsupport w (hsub hw)
      exact ⟨a, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hw).2 (h ▸ hra), ha⟩, hra⟩
    obtain ⟨U', hU', T', hT', hne, hfull, hdeg⟩ := degree_core r d U T hd' hsup'
    exact ⟨U', hU'.trans (Finset.erase_subset _ _), T', hT'.trans hsub, hne,
      fun w hw => (hfull w hw).trans (intact w (hT' hw)), hdeg⟩
  · push Not at low
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hd)
    obtain ⟨v, hv, _⟩ := hsupport w hw
    exact ⟨V, fun _ h => h, W, fun _ h => h, ⟨v, hv⟩, fun _ _ => rfl, low⟩
termination_by V.card
decreasing_by exact Finset.card_erase_lt_of_mem hv

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9.H2 := by
  intro chart sparse ε hε
  obtain ⟨K, hK⟩ := sparse (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (((K : ℝ) + 2) / (ε / 2))
  refine ⟨N, ?_⟩
  intro V W hn hzero hpoints hcap hfour hnormals
  have dot_coords (w v : Fin 3 → ℝ) :
      dotProduct w v = w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  simp only [← dot_coords] at hcap hfour
  by_contra! hdense
  let d := ⌊ε * V.card⌋₊
  have hfloor : (d : ℝ) ≤ ε * V.card := Nat.floor_le (by positivity)
  have hd : V.card * d < W.card := by
    change ε * (V.card : ℝ) ^ 2 < (W.card : ℝ) at hdense
    exact_mod_cast (calc
      (V.card : ℝ) * d ≤ (V.card : ℝ) * (ε * V.card) := by gcongr
      _ = ε * (V.card : ℝ) ^ 2 := by ring
      _ < (W.card : ℝ) := hdense)
  obtain ⟨U, hUV, T, hTW, ⟨p, hp⟩, intact, rich⟩ :=
    degree_core (fun w v => dotProduct w v = 0) d V W hd (by
      intro w hw
      have hpos : 0 < (V.filter (fun v => dotProduct w v = 0)).card := by
        rw [(hfour w hw).2]
        decide
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨v, Finset.mem_filter.mp hv⟩)
  obtain ⟨S, L, C, f, pencil, columns, triples, graphs, four, degrees⟩ := chart U T p hp
    (fun v hv => hzero v (hUV hv))
    (fun u hu v hv => hpoints u (hUV hu) v (hUV hv))
    (fun w hw => (Finset.card_le_card (Finset.filter_subset_filter _ hUV)).trans (hcap w hw))
    (fun w hw => ⟨(hfour w (hTW hw)).1, by rw [intact w hw, (hfour w (hTW hw)).2]⟩)
    (fun u hu v hv => hnormals u (hTW hu) v (hTW hv))
  have hS : S.card ≤ V.card := by
    have he : (U.erase p).card = S.card := by simpa using Fintype.card_congr f
    exact he ▸ Finset.card_le_card ((Finset.erase_subset p U).trans hUV)
  have hscale : ε / 2 * S.card + K < (d : ℝ) := by
    have hlarge := (div_lt_iff₀ (half_pos hε)).mp (hN.trans_le (Nat.cast_le.mpr hn))
    have hround : ε * V.card < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmono : ε / 2 * S.card ≤ ε / 2 * V.card :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS) (half_pos hε).le
    linarith
  have hC := hK S L C columns triples graphs four (by
    intro q hq hx
    obtain ⟨v, hv⟩ := f.surjective ⟨q, hq⟩
    have h := rich v.val (Finset.mem_of_mem_erase v.property)
    rw [degrees v, hv] at h
    simp only [hx, if_true] at h
    exact hscale.trans_le (Nat.cast_le.mpr (by omega)))
  have hpdeg := rich p hp
  rw [← pencil] at hpdeg
  exact (hscale.trans (Nat.cast_lt.mpr hpdeg)).not_ge hC

end OMA.R_Erdos101_erdos_101_R9_H2_R3
