import OMAStatements.S_oeis_a273595

open OMA.S_oeis_a273595

theorem OMA.solution : type_of% @OMA.S_oeis_a273595.main := by
  intro hc p hp hodd L
  let H := (Finset.range L).image fun x => p*x+x^2
  have adm (m : ℕ) (hm : m.Prime) : ∃ t : ℕ, ∀ h ∈ H, ¬ m ∣ t+h := by
    letI : Fact m.Prime := ⟨hm⟩
    let f (z : ZMod m) := (p : ZMod m)*z+z^2
    have ns : ¬ Function.Surjective f := by
      intro sur
      have inj := Finite.injective_iff_surjective.mpr sur
      have eqn (z : ZMod m) : z = -(p : ZMod m)-z := inj (by dsimp [f]; ring)
      have hpzero : (p : ZMod m) = 0 := by linear_combination -(eqn 0).symm
      have htwo : (2 : ZMod m) = 0 := by linear_combination (eqn 1) - hpzero
      have hd : m ∣ p := (ZMod.natCast_eq_zero_iff p m).mp hpzero
      have hd2 : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp htwo
      rcases (Nat.dvd_prime hp).mp hd with he|he
      · exact hm.ne_one he
      · have := Nat.le_of_dvd (by decide : 0 < 2) hd2
        omega
    obtain ⟨b,hb⟩ : ∃ b, ∀ z, f z ≠ b := by simpa [Function.Surjective] using ns
    refine ⟨(-b).val, ?_⟩
    intro h hh hd
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hh
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    apply hb (x : ZMod m)
    dsimp [f]
    linear_combination hz
  obtain ⟨q,hq,pr⟩ := hc H adm 0
  refine ⟨q,hq,?_⟩
  intro x hx
  simpa only [Nat.add_assoc] using pr _ (Finset.mem_image_of_mem (fun t => p*t+t^2) (Finset.mem_range.mpr hx))
