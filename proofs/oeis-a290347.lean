import OMAStatements.S_oeis_a290347

/-!
Disproof of the conjecture in OEIS A290347 (Thomas Ordowski, 2025): n = 16 is a counterexample.

In the halved n-cube the distance between two even-weight words is half their Hamming distance
(a path flips two coordinates per step, and each edge changes the Hamming distance by exactly 2).
Translating by a fixed word permutes the vertices, so the Harary index equals
(number of vertices) times the sum over even k of C(n, k) / (k / 2), halved. For n = 16 this is
15205967872 / 105 in lowest terms, so a(16) = 15205967872 = 256 * 59398312 is divisible by 16^2,
although 16 is not prime.
-/

namespace OMA.S_oeis_a290347

open Finset

theorem card_symmDiff_add (s t : Finset (Fin n)) :
    (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
  rw [symmDiff_eq_sup_sdiff_inf, Finset.sup_eq_union, Finset.inf_eq_inter]
  have h1 := Finset.card_sdiff_add_card_inter (s ∪ t) (s ∩ t)
  have h2 : (s ∪ t) ∩ (s ∩ t) = s ∩ t := by
    ext x; simp only [mem_inter, mem_union]; tauto
  rw [h2] at h1
  have h3 := Finset.card_union_add_card_inter s t
  omega

theorem even_symmDiff (u v : V n) : Even (symmDiff u.1 v.1).card := by
  have := card_symmDiff_add u.1 v.1
  obtain ⟨a, ha⟩ := u.2
  obtain ⟨b, hb⟩ := v.2
  refine ⟨(symmDiff u.1 v.1).card / 2, ?_⟩
  omega

theorem walk_exists : ∀ k : ℕ, ∀ u v : V n, (symmDiff u.1 v.1).card = 2 * k →
    ∃ p : (halvedCube n).Walk u v, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro u v h
    have : u = v := by
      apply Subtype.ext
      simpa using h
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro u v h
    have hpos : 0 < (symmDiff u.1 v.1).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have hpos2 : 0 < ((symmDiff u.1 v.1).erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    have hb' : b ∈ symmDiff u.1 v.1 := Finset.mem_of_mem_erase hb
    have hsub : ({a, b} : Finset (Fin n)) ⊆ symmDiff u.1 v.1 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hab2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hba)
    let w : V n := ⟨symmDiff u.1 {a, b}, by
      have := card_symmDiff_add u.1 {a, b}
      obtain ⟨c, hc⟩ := u.2
      exact ⟨(symmDiff u.1 {a, b}).card / 2, by omega⟩⟩
    have hadj : (halvedCube n).Adj u w := by
      show (symmDiff u.1 (symmDiff u.1 {a, b})).card = 2
      rw [symmDiff_symmDiff_cancel_left]; exact hab2
    have hwv : (symmDiff w.1 v.1).card = 2 * k := by
      show (symmDiff (symmDiff u.1 {a, b}) v.1).card = 2 * k
      have e : symmDiff (symmDiff u.1 {a, b}) v.1 = symmDiff u.1 v.1 \ {a, b} := by
        rw [symmDiff_right_comm]; exact symmDiff_of_ge hsub
      rw [e, Finset.card_sdiff_of_subset hsub, hab2]; omega
    obtain ⟨p, hp⟩ := ih w v hwv
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

theorem walk_lower {u v : V n} (p : (halvedCube n).Walk u v) :
    (symmDiff u.1 v.1).card ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have h1 := Finset.card_le_card (symmDiff_triangle x.1 y.1 z.1)
    have h2 := Finset.card_union_le (symmDiff x.1 y.1) (symmDiff y.1 z.1)
    have h3 : (symmDiff x.1 y.1).card = 2 := h
    simp only [SimpleGraph.Walk.length_cons]
    simp only [Finset.sup_eq_union] at h1
    omega

theorem dist_eq (u v : V n) : (halvedCube n).dist u v = (symmDiff u.1 v.1).card / 2 := by
  obtain ⟨k, hk⟩ := even_symmDiff u v
  obtain ⟨p, hp⟩ := walk_exists k u v (by omega)
  have hle : (halvedCube n).dist u v ≤ k := hp ▸ SimpleGraph.dist_le p
  obtain ⟨q, hq⟩ := (SimpleGraph.Walk.reachable p).exists_walk_length_eq_dist
  have := walk_lower q
  omega

/-- the summand as a function of the Hamming distance -/
noncomputable def g (m : ℕ) : ℚ := 1 / ((m / 2 : ℕ) : ℚ)

theorem term_eq (u v : V n) :
    (if u = v then 0 else 1 / ((halvedCube n).dist u v : ℚ)) = g (symmDiff u.1 v.1).card := by
  rw [dist_eq, g]
  split_ifs with h
  · subst h; simp
  · rfl

/-- translation by `u` permutes the even-weight words -/
def tr (u : V n) : V n ≃ V n where
  toFun v := ⟨symmDiff u.1 v.1, even_symmDiff u v⟩
  invFun v := ⟨symmDiff u.1 v.1, even_symmDiff u v⟩
  left_inv v := Subtype.ext (symmDiff_symmDiff_cancel_left u.1 v.1)
  right_inv v := Subtype.ext (symmDiff_symmDiff_cancel_left u.1 v.1)

theorem inner_sum (u : V n) :
    ∑ v : V n, g (symmDiff u.1 v.1).card = ∑ v : V n, g v.1.card :=
  Fintype.sum_equiv (tr u) _ _ (fun v => rfl)

theorem sum_V (f : ℕ → ℚ) :
    ∑ v : V n, f v.1.card = ∑ m ∈ range (n + 1), (n.choose m : ℚ) * (if Even m then f m else 0) := by
  have h1 : ∑ v : V n, f v.1.card = ∑ s ∈ (univ : Finset (Finset (Fin n))).filter (fun s => Even s.card), f s.card :=
    (Finset.sum_subtype (p := fun s : Finset (Fin n) => Even s.card) _ (fun x => by simp) (fun s => f s.card)).symm
  rw [h1, Finset.sum_filter, ← Finset.powerset_univ, Finset.sum_powerset_apply_card
    (fun m => if Even m then f m else 0)]
  simp [nsmul_eq_mul]

theorem harary_eq (n : ℕ) : harary n =
    (∑ m ∈ range (n + 1), (n.choose m : ℚ) * (if Even m then 1 else 0)) *
    (∑ m ∈ range (n + 1), (n.choose m : ℚ) * (if Even m then g m else 0)) / 2 := by
  unfold harary
  simp_rw [term_eq, inner_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := sum_V (n := n) (fun _ => 1)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  rw [this, sum_V]

theorem harary16 : harary 16 = 15205967872 / 105 := by
  rw [harary_eq]
  simp [Finset.sum_range_succ, g, Nat.choose]
  norm_num

theorem a16 : a 16 = 15205967872 := by
  have h : (((15205967872 : ℤ) : ℚ) / ((105 : ℤ) : ℚ)).num = 15205967872 :=
    Rat.num_div_eq_of_coprime (by norm_num) (by decide)
  have e : (15205967872 / 105 : ℚ) = ((15205967872 : ℤ) : ℚ) / ((105 : ℤ) : ℚ) := by
    push_cast; rfl
  rw [a, harary16, e]
  exact h

end OMA.S_oeis_a290347

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290347.main) := by
  intro h
  have := h 16 (by norm_num) (by rw [OMA.S_oeis_a290347.a16]; norm_num)
  norm_num at this
