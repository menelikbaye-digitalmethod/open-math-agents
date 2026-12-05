import OMAStatements.S_arxiv_2003_04990

namespace OMA.P_arxiv_2003_04990

open OMA.S_arxiv_2003_04990

def cap (d : ℕ) : ℕ → ℕ
  | 0 => 2
  | r + 1 => cap d r ^ d + 1

lemma cap_two (d r : ℕ) : 2 ≤ cap d r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have := Nat.one_le_pow d (cap d r) (by omega)
    change 2 ≤ cap d r ^ d + 1
    omega

lemma cap_mono {d : ℕ} (hd : 2 ≤ d) : Monotone (cap d) := by
  apply monotone_nat_of_le_succ
  intro r
  have h := Nat.le_pow (a := cap d r) (show 0 < d by omega)
  change cap d r ≤ cap d r ^ d + 1
  omega

lemma cap_bound {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : cap d r + 1 ≤ 2 ^ (d ^ (r + 1)) := by
  induction r with
  | zero =>
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hd
    simpa [cap] using (show 3 ≤ 2 ^ d by omega)
  | succ r ih =>
    let a := cap d r
    have ha : 2 ≤ a := cap_two d r
    have hn : d - 1 + 1 = d := by omega
    have hp : 2 ≤ a ^ (d - 1) := ha.trans (Nat.le_pow (by omega))
    calc
      cap d (r + 1) + 1 = a ^ d + 2 := by simp [cap, a, Nat.add_assoc]
      _ ≤ a ^ d + a ^ (d - 1) := Nat.add_le_add_left hp _
      _ = a ^ (d - 1) * (a + 1) := by rw [Nat.mul_add, Nat.mul_one, ← pow_succ, hn]
      _ ≤ (a + 1) ^ (d - 1) * (a + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = (a + 1) ^ d := by rw [← pow_succ, hn]
      _ ≤ (2 ^ (d ^ (r + 1))) ^ d := Nat.pow_le_pow_left ih _
      _ = 2 ^ (d ^ (r + 1 + 1)) := by rw [← pow_mul, pow_succ d (r + 1)]

lemma lose {n d D q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : 2 ≤ d) (hw : ∀ v, (leftNeighbors G v).card ≤ d)
    (hD : ∀ r v, ForwardPath G r v → r ≤ D) (hq : 2 ^ (d ^ (D + 1)) ≤ q)
    (guess : HatStrategy G q) :
    ∃ hats : Fin n → Fin q, ∀ v, guess v (fun u => hats u.val) ≠ hats v := by
  classical
  let depths (v : Fin n) := (Finset.range (D + 1)).filter (fun r => ForwardPath G r v)
  have depths_ne (v : Fin n) : (depths v).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), .single v⟩⟩
  let height (v : Fin n) := (depths v).max' (depths_ne v)
  have height_path (v) : ForwardPath G (height v) v :=
    (Finset.mem_filter.mp (Finset.max'_mem (depths v) (depths_ne v))).2
  have height_lt {u v : Fin n} (ho : u < v) (ha : G.Adj u v) : height u < height v := by
    have path : ForwardPath G (height u + 1) v := .extend (height_path u) ho ha
    have bound := hD _ _ path
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), path⟩)
  have cap_q (v : Fin n) : cap d (height v) ≤ q := by
    have h := cap_mono hd (hD _ _ (height_path v))
    exact h.trans ((Nat.le_succ _).trans ((cap_bound hd D).trans hq))
  let earlier (v : Fin n) := if height v = 0 then 1 else cap d (height v - 1)
  have earlier_pos (v) : 0 < earlier v := by
    dsimp [earlier]
    split
    · decide
    · have h := cap_two d (height v - 1)
      omega
  have earlier_q (v) : earlier v ≤ q := by
    dsimp [earlier]
    split
    · have h := (cap_two d (height v)).trans (cap_q v)
      omega
    · exact (cap_mono hd (Nat.sub_le _ _)).trans (cap_q v)
  have prior {u v : Fin n} (hu : u ∈ leftNeighbors G v) :
      cap d (height u) ≤ earlier v := by
    have he : G.Adj v u ∧ u < v := by simpa [leftNeighbors] using hu
    have h := height_lt he.2 he.1.symm
    have hne : height v ≠ 0 := by omega
    simp only [earlier, hne, if_false]
    exact cap_mono hd (by omega)
  have possibilities (v : Fin n) :
      Fintype.card (↥(leftNeighbors G v) → Fin (earlier v)) < cap d (height v) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    cases h : height v with
    | zero => simp [earlier, h, cap]
    | succ r =>
      have hmono := Nat.pow_le_pow_right (earlier_pos v) (hw v)
      simpa [earlier, h, cap] using Nat.lt_succ_of_le hmono
  -- Fix a suffix so that every vertex there loses for any allowed assignment on the prefix.
  let Reserve (m : ℕ) : Prop :=
    ∃ fixed : Fin n → Fin q, (∀ v, (fixed v).val < cap d (height v)) ∧
    ∀ hats : Fin n → Fin q,
      (∀ v, (hats v).val < cap d (height v)) →
      (∀ v : Fin n, m ≤ v.val → hats v = fixed v) →
      ∀ v : Fin n, m ≤ v.val → guess v (fun u => hats u.val) ≠ hats v
  have qpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have step (m : ℕ) (hm : m < n) (h : Reserve (m + 1)) : Reserve m := by
    obtain ⟨fixed, hallowed, hfixed⟩ := h
    let v : Fin n := ⟨m, hm⟩
    let view (a : ↥(leftNeighbors G v) → Fin (earlier v)) (u : {u // G.Adj v u}) :
        Fin q :=
      if ho : u.val < v then
        Fin.castLE (earlier_q v) (a ⟨u.val, by simp [leftNeighbors, u.property, ho]⟩)
      else fixed u.val
    let bad : Finset (Fin q) := Finset.univ.image (fun a => guess v (view a))
    have bad_small : bad.card < cap d (height v) := by
      exact Finset.card_image_le.trans_lt (by simpa using possibilities v)
    obtain ⟨c, hc⟩ : ∃ c : Fin (cap d (height v)), Fin.castLE (cap_q v) c ∉ bad := by
      by_contra! hf
      have inc : Finset.univ.map (Fin.castLEEmb (cap_q v)) ⊆ bad := by
        intro u hu
        obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hu
        exact hf c
      have le := Finset.card_le_card inc
      simp at le
      omega
    let updated := Function.update fixed v (Fin.castLE (cap_q v) c)
    refine ⟨updated, ?_, ?_⟩
    · intro w
      by_cases hw : w = v
      · subst w
        simp [updated, c.isLt]
      · rw [show updated w = fixed w from Function.update_of_ne hw _ _]
        exact hallowed w
    intro hats hcap hagree w hw
    have agree_right (u : Fin n) (hu : m + 1 ≤ u.val) : hats u = fixed u := by
      rw [hagree u (by omega)]
      exact Function.update_of_ne (fun eq => by
        have he := congrArg Fin.val eq
        change u.val = m at he
        omega) _ _
    by_cases hvw : w = v
    · subst w
      have hcolor : hats v = Fin.castLE (cap_q v) c := by
        rw [hagree v (by rfl)]
        simp [updated]
      let a (u : ↥(leftNeighbors G v)) : Fin (earlier v) :=
        ⟨(hats u.val).val, (hcap u.val).trans_le (prior u.property)⟩
      have hview : (fun u : {u // G.Adj v u} => hats u.val) = view a := by
        funext u
        by_cases hlt : u.val < v
        · simp [view, hlt, a]
        · have hne : u.val ≠ v := by
            intro eq
            have ha := u.property
            rw [eq] at ha
            exact G.loopless.irrefl v ha
          have hval : u.val.val ≠ m := fun eq => hne (Fin.ext eq)
          have hright : m + 1 ≤ u.val.val := by
            have hh : ¬u.val.val < m := hlt
            omega
          simpa [view, hlt] using agree_right u.val hright
      rw [hview, hcolor]
      intro eq
      exact hc (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, eq⟩)
    · have hne : w.val ≠ m := fun eq => hvw (Fin.ext eq)
      exact hfixed hats hcap agree_right w (by omega)
  have hn : Reserve n := ⟨fun _ => ⟨0, qpos⟩, fun v => by
    change 0 < cap d (height v)
    have h := cap_two d (height v)
    omega, fun _ _ _ v hv => by
    have h := v.isLt
    omega⟩
  obtain ⟨fixed, hallowed, hfixed⟩ : Reserve 0 :=
    Nat.decreasingInduction' (fun m hm _ => step m hm) (Nat.zero_le _) hn
  exact ⟨fixed, fun v => hfixed fixed hallowed (fun _ _ => rfl) v (Nat.zero_le _)⟩

end OMA.P_arxiv_2003_04990

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_04990.main := by
  intro n d D q G inst hd _ hw hD hq guess
  exact OMA.P_arxiv_2003_04990.lose G hd hw hD hq guess
