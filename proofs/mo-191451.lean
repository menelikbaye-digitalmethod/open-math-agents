import OMAStatements.S_mo_191451

/-!
The hyperplane `K = {u ∈ ℓ_∞^4 : u 0 + u 3 = u 1 + u 2}` (isometric to `ℓ_1^3`,
Hanner's octahedron space) is `4`-hyperconvex (any three pairwise intersecting balls
meet) but not `5`-hyperconvex.
-/

namespace OMA.P_mo_191451

lemma four (P Q S T r : Fin 3 → ℝ) (hc : ∀ i, P i + T i = Q i + S i)
    (hP : ∀ i j, P i - P j ≤ r i + r j) (hQ : ∀ i j, Q i - Q j ≤ r i + r j)
    (hS : ∀ i j, S i - S j ≤ r i + r j) (hT : ∀ i j, T i - T j ≤ r i + r j)
    (a b c d : Fin 3) (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    P a - r a + (T b - r b) ≤ Q c + r c + (S d + r d) := by
  rcases h with h | h | h | h | h | h <;> subst h
  · linarith [hc a, hQ a c, hS a d]
  · linarith [hc a, hS a d, hT b a]
  · linarith [hc a, hQ a c, hT b a]
  · linarith [hc b, hP a b, hS b d]
  · linarith [hc b, hP a b, hQ b c]
  · linarith [hc c, hP a c, hT b c]

lemma pigeon : ∀ a b c d : Fin 3, a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  decide

lemma box (lo hi : Fin 4 → ℝ) (h : ∀ k, lo k ≤ hi k) (h1 : lo 0 + lo 3 ≤ hi 1 + hi 2)
    (h2 : lo 1 + lo 2 ≤ hi 0 + hi 3) :
    ∃ u : Fin 4 → ℝ, u 0 + u 3 = u 1 + u 2 ∧ ∀ k, lo k ≤ u k ∧ u k ≤ hi k := by
  set s := max (lo 0 + lo 3) (lo 1 + lo 2) with hs
  have hs1 : lo 0 + lo 3 ≤ s := le_max_left _ _
  have hs2 : lo 1 + lo 2 ≤ s := le_max_right _ _
  have hs3 : s ≤ hi 0 + hi 3 := max_le (by linarith [h 0, h 3]) h2
  have hs4 : s ≤ hi 1 + hi 2 := max_le h1 (by linarith [h 1, h 2])
  set u0 := max (lo 0) (s - hi 3) with hu0
  set u1 := max (lo 1) (s - hi 2) with hu1
  have a1 : lo 0 ≤ u0 := le_max_left _ _
  have a2 : s - hi 3 ≤ u0 := le_max_right _ _
  have a3 : u0 ≤ hi 0 := max_le (h 0) (by linarith)
  have a4 : u0 = lo 0 ∨ u0 = s - hi 3 := max_choice _ _
  have b1 : lo 1 ≤ u1 := le_max_left _ _
  have b2 : s - hi 2 ≤ u1 := le_max_right _ _
  have b3 : u1 ≤ hi 1 := max_le (h 1) (by linarith)
  have b4 : u1 = lo 1 ∨ u1 = s - hi 2 := max_choice _ _
  refine ⟨![u0, u1, s - u1, s - u0], ?_, ?_⟩
  · simp
  · intro k
    fin_cases k <;> simp
    · exact ⟨a1, a3⟩
    · exact ⟨b1, b3⟩
    · constructor
      · rcases b4 with e | e <;> rw [e] <;> linarith [h 2]
      · linarith
    · constructor
      · rcases a4 with e | e <;> rw [e] <;> linarith [h 3]
      · linarith

lemma three (c : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ)
    (hc : ∀ i, c i 0 + c i 3 = c i 1 + c i 2) (hd : ∀ i j k, c i k - c j k ≤ r i + r j) :
    ∃ u : Fin 4 → ℝ, u 0 + u 3 = u 1 + u 2 ∧ ∀ i k, c i k - r i ≤ u k ∧ u k ≤ c i k + r i := by
  let lo : Fin 4 → ℝ := fun k => max (max (c 0 k - r 0) (c 1 k - r 1)) (c 2 k - r 2)
  let hi : Fin 4 → ℝ := fun k => min (min (c 0 k + r 0) (c 1 k + r 1)) (c 2 k + r 2)
  have hlo : ∀ k, ∃ a, lo k = c a k - r a := by
    intro k
    rcases max_choice (max (c 0 k - r 0) (c 1 k - r 1)) (c 2 k - r 2) with e | e
    · rcases max_choice (c 0 k - r 0) (c 1 k - r 1) with e' | e'
      · exact ⟨0, by simp only [lo]; rw [e, e']⟩
      · exact ⟨1, by simp only [lo]; rw [e, e']⟩
    · exact ⟨2, by simp only [lo]; rw [e]⟩
  have hhi : ∀ k, ∃ a, hi k = c a k + r a := by
    intro k
    rcases min_choice (min (c 0 k + r 0) (c 1 k + r 1)) (c 2 k + r 2) with e | e
    · rcases min_choice (c 0 k + r 0) (c 1 k + r 1) with e' | e'
      · exact ⟨0, by simp only [hi]; rw [e, e']⟩
      · exact ⟨1, by simp only [hi]; rw [e, e']⟩
    · exact ⟨2, by simp only [hi]; rw [e]⟩
  have hlo' : ∀ i k, c i k - r i ≤ lo k := by
    intro i k
    fin_cases i <;> simp [lo]
  have hhi' : ∀ i k, hi k ≤ c i k + r i := by
    intro i k
    fin_cases i <;> simp [hi]
  have hle : ∀ k, lo k ≤ hi k := by
    intro k
    obtain ⟨a, ha⟩ := hlo k
    obtain ⟨b, hb⟩ := hhi k
    rw [ha, hb]
    linarith [hd a b k]
  have h1 : lo 0 + lo 3 ≤ hi 1 + hi 2 := by
    obtain ⟨a, ha⟩ := hlo 0
    obtain ⟨b, hb⟩ := hlo 3
    obtain ⟨c', hc'⟩ := hhi 1
    obtain ⟨d, hd'⟩ := hhi 2
    rw [ha, hb, hc', hd']
    exact four (fun i => c i 0) (fun i => c i 1) (fun i => c i 2) (fun i => c i 3) r hc
      (fun i j => hd i j 0) (fun i j => hd i j 1) (fun i j => hd i j 2) (fun i j => hd i j 3)
      a b c' d (pigeon a b c' d)
  have h2 : lo 1 + lo 2 ≤ hi 0 + hi 3 := by
    obtain ⟨a, ha⟩ := hlo 1
    obtain ⟨b, hb⟩ := hlo 2
    obtain ⟨c', hc'⟩ := hhi 0
    obtain ⟨d, hd'⟩ := hhi 3
    rw [ha, hb, hc', hd']
    exact four (fun i => c i 1) (fun i => c i 0) (fun i => c i 3) (fun i => c i 2) r
      (fun i => (hc i).symm)
      (fun i j => hd i j 1) (fun i j => hd i j 0) (fun i j => hd i j 3) (fun i j => hd i j 2)
      a b c' d (pigeon a b c' d)
  obtain ⟨u, hu, hbox⟩ := box lo hi hle h1 h2
  exact ⟨u, hu, fun i k => ⟨(hlo' i k).trans (hbox k).1, (hbox k).2.trans (hhi' i k)⟩⟩

/-- The hyperplane `u 0 + u 3 = u 1 + u 2` in `ℓ_∞^4`. -/
def K : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {u | u 0 + u 3 = u 1 + u 2}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Pi.add_apply] at *
    linarith
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *
    rw [← mul_add, ← mul_add, hx]

lemma mem_K (u : Fin 4 → ℝ) : u ∈ K ↔ u 0 + u 3 = u 1 + u 2 := Iff.rfl

lemma coord_le (x y : K) (k : Fin 4) : (x : Fin 4 → ℝ) k - (y : Fin 4 → ℝ) k ≤ dist x y := by
  rw [Subtype.dist_eq]
  have := dist_le_pi_dist (x : Fin 4 → ℝ) (y : Fin 4 → ℝ) k
  rw [Real.dist_eq] at this
  linarith [le_abs_self ((x : Fin 4 → ℝ) k - (y : Fin 4 → ℝ) k)]

lemma dist_le_of (x y : K) (r : ℝ) (h : ∀ k, |(x : Fin 4 → ℝ) k - (y : Fin 4 → ℝ) k| ≤ r) :
    dist x y ≤ r := by
  rw [Subtype.dist_eq, dist_pi_le_iff']
  intro k
  rw [Real.dist_eq]
  exact h k

end OMA.P_mo_191451

open OMA.P_mo_191451 in
theorem OMA.solution : type_of% @OMA.S_mo_191451.main := by
  refine ⟨4, le_rfl, K, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro A hA f hf
    rcases isEmpty_or_nonempty A with hA0 | hA0
    · exact ⟨0, fun x => isEmptyElim x⟩
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (hA.trans (Cardinal.nat_lt_aleph0 4))
    have hn4 : n < 4 := by
      have := hA; rw [hn] at this; exact_mod_cast this
    have hle : Cardinal.mk A ≤ Cardinal.mk (Fin 3) := by
      rw [Cardinal.mk_fin, hn]; exact_mod_cast (by omega : n ≤ 3)
    obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hle
    set g := Function.invFun e with hg
    have hgs : Function.Surjective g := Function.invFun_surjective e.injective
    obtain ⟨u, hu, hub⟩ := three (fun i k => ((g i : K) : Fin 4 → ℝ) k) (fun i => f (g i))
      (fun i => (mem_K _).1 (g i : K).2)
      (fun i j k => (coord_le _ _ k).trans (hf (g i) (g j)))
    refine ⟨⟨u, (mem_K u).2 hu⟩, fun x => ?_⟩
    obtain ⟨i, rfl⟩ := hgs x
    apply dist_le_of
    intro k
    rw [abs_le]
    have := hub i k
    constructor <;> linarith [this.1, this.2]
  · intro H
    let w : Fin 4 → Fin 4 → ℝ := ![![3, 1, 1, -1], ![-1, 1, 1, 3], ![-1, 1, -3, -1],
      ![-1, -3, 1, -1]]
    have hwK : ∀ i, w i ∈ K := by
      intro i; rw [mem_K]; fin_cases i <;> simp [w] <;> norm_num
    let v : Fin 4 → K := fun i => ⟨w i, hwK i⟩
    have hb : ∀ i k, ![(-1 : ℝ), -3, -3, -1] k ≤ w i k ∧ w i k ≤ ![(-1 : ℝ), -3, -3, -1] k + 4 := by
      intro i k; fin_cases i <;> fin_cases k <;> simp [w] <;> norm_num
    have hcard : Cardinal.mk (Set.range v) < ((4 + 1 : ℕ) : Cardinal) := by
      refine (Cardinal.mk_range_le).trans_lt ?_
      rw [Cardinal.mk_fin]; exact_mod_cast (by norm_num : 4 < 4 + 1)
    obtain ⟨a, ha⟩ := H (Set.range v) hcard (fun _ => 2) (by
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      apply dist_le_of
      intro k
      rw [abs_le]
      have h1 := hb i k
      have h2 := hb j k
      simp only [v]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    have e0 := coord_le (v 0) a 0
    have e1 := coord_le (v 1) a 3
    have e2 := coord_le a (v 2) 2
    have e3 := coord_le a (v 3) 1
    have d0 := ha ⟨v 0, 0, rfl⟩
    have d1 := ha ⟨v 1, 1, rfl⟩
    have d2 := ha ⟨v 2, 2, rfl⟩
    have d3 := ha ⟨v 3, 3, rfl⟩
    rw [dist_comm] at d0 d1
    have hak := (mem_K _).1 a.2
    simp [v, w] at e0 e1 e2 e3 d0 d1 d2 d3
    linarith
