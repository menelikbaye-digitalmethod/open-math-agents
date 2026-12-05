import OMAStatements.S_mo_485389

open OMA.S_mo_485389

theorem OMA.solution : type_of% @OMA.S_mo_485389.main := by
  let G : List ℕ → Option (ℕ × List ℕ) :=
    List.foldr (fun k u => u.bind (prepend k)) (some (1, []))
  have corr (k : ℕ) (ks : List ℕ) : correction (k :: ks) =
      3 ^ ks.length + 2 ^ k * correction ks := by
    unfold correction
    rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.take_zero, List.sum_nil, pow_zero, one_mul, Nat.add_sub_cancel,
      Nat.sub_zero, List.take_succ_cons, List.sum_cons, pow_add, Nat.mul_assoc]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [show ks.length - (i + 1) = ks.length - 1 - i by omega]
  refine ⟨G, rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro ks
    induction ks with
    | nil =>
      intro x xs h
      change some (1, []) = some (x, xs) at h
      cases h
      simp [correction]
    | cons k ks ih =>
      intro x xs h
      change (G ks).bind (prepend k) = _ at h
      cases hg : G ks with
      | none => simp [hg] at h
      | some s =>
        obtain ⟨y, ys⟩ := s
        have htail := ih y ys hg
        simp only [hg, Option.bind_some, prepend] at h
        split at h
        · rename_i htest
          injection h with he
          cases he
          have heq : 3 * ((2 ^ k * y - 1) / 3) + 1 = 2 ^ k * y := by omega
          rw [List.length_cons, List.sum_cons, corr, pow_succ, pow_add, ← htail]
          calc
            _ = 3 ^ ks.length * (3 * ((2 ^ k * y - 1) / 3) + 1) +
                2 ^ k * correction ks := by ring
            _ = _ := by rw [heq]; ring
        · contradiction
  intro n x xs
  constructor
  · induction n generalizing x xs with
    | zero =>
      cases xs with
      | nil => intro h; exact ⟨[], rfl, by rw [show x = 1 from h]; rfl⟩
      | cons => exact False.elim
    | succ n ih =>
      cases xs with
      | nil => exact False.elim
      | cons y ys =>
        rintro ⟨hx, ho, ⟨k, hk⟩, htail⟩
        obtain ⟨ks, hlen, hG⟩ := ih y ys htail
        refine ⟨k :: ks, by simp [hlen], ?_⟩
        change (G ks).bind (prepend k) = _
        have hodd : x % 2 = 1 := Nat.odd_iff.mp ho
        simp [hG, prepend, ← hk, show (3 * x + 1 - 1) / 3 = x by omega,
          show (3 * x + 1) % 3 = 1 by omega, hx, hodd]
  · rintro ⟨ks, rfl, h⟩
    induction ks generalizing x xs with
    | nil =>
      change some (1, []) = some (x, xs) at h
      cases h
      rfl
    | cons k ks ih =>
      change (G ks).bind (prepend k) = _ at h
      cases hg : G ks with
      | none => simp [hg] at h
      | some s =>
        obtain ⟨y, ys⟩ := s
        simp only [hg, Option.bind_some, prepend] at h
        split at h
        · rename_i htest
          injection h with he
          cases he
          refine ⟨htest.2.1, Nat.odd_iff.mpr htest.2.2, ⟨k, ?_⟩, ih _ _ hg⟩
          omega
        · contradiction
