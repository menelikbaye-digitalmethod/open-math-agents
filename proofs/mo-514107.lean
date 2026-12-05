import OMAStatements.S_mo_514107

open OMA.S_mo_514107

theorem OMA.solution : type_of% @OMA.S_mo_514107.main := by
  intro r q inst _ hq _ hm hsize
  classical
  let H := generated r q
  letI := Fintype.ofFinite H
  let m : H := ⟨-1, hm⟩
  let S := divisorClasses r q
  let T := S.map (Equiv.mulLeft m).toEmbedding
  have ht : T.card = S.card := Finset.card_map _
  have hu : (S ∪ T).card ≤ Nat.card (generated r q) :=
    (Finset.card_le_univ _).trans_eq Nat.card_eq_fintype_card.symm
  have hi := Finset.card_union_add_card_inter S T
  have hlt : (S ∪ T).card < 2 * S.card := lt_of_le_of_lt hu hsize
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (S ∩ T).card by omega)
  obtain ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx
  obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hxT
  have cls (z : H) (hz : z ∈ S) :
      ∃ a ∈ q.divisors, (a : ZMod r) = ((z.val : (ZMod r)ˣ) : ZMod r) :=
    (Finset.mem_filter.mp hz).2
  obtain ⟨a, ha, hax⟩ := cls x hxS
  obtain ⟨b, hb, hby⟩ := cls y hy
  have hab : (a : ZMod r) = -(b : ZMod r) := by
    rw [hax, hby, ← heq]
    change ((-1 : (ZMod r)ˣ) : ZMod r) * (y.val : ZMod r) = -(y.val : ZMod r)
    simp
  obtain ⟨hd, _⟩ := Nat.mem_divisors.mp ha
  obtain ⟨hbq, _⟩ := Nat.mem_divisors.mp hb
  obtain ⟨c, hc⟩ := hbq
  have hcq : c ∣ q := ⟨b, by simpa [mul_comm] using hc⟩
  apply Finset.card_pos.mpr
  refine ⟨a*c, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by positivity⟩, ?_⟩⟩
  · simpa [pow_two] using Nat.mul_dvd_mul hd hcq
  · rw [Nat.cast_mul, hab, neg_mul, ← Nat.cast_mul, ← hc]
