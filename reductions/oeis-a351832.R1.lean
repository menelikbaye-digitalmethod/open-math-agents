import OMAStatements.S_oeis_a351832

/-! Explicit polynomial families represent eleven residue classes modulo 16
in Sun's sixth-powers-minus-squares problem. The remaining inputs cover
the classes 2 and 3 modulo 8, and the class 6 modulo 16. -/

namespace OMA.R_oeis_a351832_R1

private def Rep (n : ℕ) : Prop :=
  ∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6

private theorem of_signed (n : ℕ) (x y z m : ℤ)
    (h : (n : ℤ) + z^2 + m^2 = x^6 + y^6) : Rep n := by
  have hn : n + z.natAbs^2 + m.natAbs^2 = x.natAbs^6 + y.natAbs^6 := by
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [Int.natCast_natAbs, (by decide : Even 2).pow_abs,
      (by decide : Even 6).pow_abs] using h
  rcases le_total z.natAbs m.natAbs with hzm | hmz
  · exact ⟨m.natAbs, x.natAbs, y.natAbs, z.natAbs, hzm, hn⟩
  · exact ⟨z.natAbs, x.natAbs, y.natAbs, m.natAbs, hmz, by omega⟩

/-- A free sixth power can shift each of the three progressions below. -/
private theorem shift4 (n : ℕ) (u : ℤ) (hn : ((n : ℤ)-u^6)%8 = 4) : Rep n := by
  let t := -(((n:ℤ)-u^6+20)/8)
  have h : (n:ℤ) = u^6-8*t-20 := by dsimp [t]; omega
  apply of_signed n t u (2*t^2+2*t-2) (t^3-2*t-4)
  rw [h]; ring

private theorem shift7 (n : ℕ) (u : ℤ) (hn : ((n : ℤ)-u^6)%8 = 7) : Rep n := by
  let t := ((n:ℤ)-u^6+89)/8
  have h : (n:ℤ) = u^6+8*t-89 := by dsimp [t]; omega
  apply of_signed n t u (2*t^2+4*t-5) (t^3-2*t-8)
  rw [h]; ring

private theorem shift0 (n : ℕ) (u : ℤ) (hn : ((n : ℤ)-u^6)%256 = 0) : Rep n := by
  let t := -(((n:ℤ)-u^6+1280)/256)
  have h : (n:ℤ) = u^6-256*t-1280 := by dsimp [t]; omega
  apply of_signed n t u (4*t^2+8*t-16) (t^3-8*t-32)
  rw [h]; ring

private theorem one_mod_eight (n : ℕ) (hn : n%8 = 1) : Rep n := by
  let roots : List ℕ := [1, 5, 57, 35, 49, 11, 23, 51, 31, 27, 25, 61, 17, 43, 55, 45, 63, 59, 7, 29, 15, 53, 41, 13, 33, 37, 39, 3, 47, 21, 9, 19]
  have tab : ∀ i : Fin 32, (roots.getD i.val 0)^6%256 = 8*i.val+1 := by decide
  let i : Fin 32 := ⟨n%256/8, by omega⟩
  let u := roots.getD i.val 0
  have hk : n%256 = 8*i.val+1 := by dsimp [i]; omega
  have hu : u^6%256 = n%256 := (tab i).trans hk.symm
  have hu' : (u:ℤ)^6%256 = (n:ℤ)%256 := by exact_mod_cast hu
  exact shift0 n (u:ℤ) (by omega)

private theorem fourteen_mod_sixteen (n : ℕ) (hn : n%16 = 14) : Rep n := by
  let t := ((n:ℤ)+178)/16
  have h : (n:ℤ) = 16*t-178 := by dsimp [t]; omega
  apply of_signed n t t (t^3-2*t^2-6*t-3) (t^3+2*t^2+2*t-13)
  rw [h]; ring

/-- Three outstanding subproblems with pairwise disjoint domains. -/
def H1 : Prop := ∀ n : ℕ, n%8 = 2 →
  ∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6

def H2 : Prop := ∀ n : ℕ, n%8 = 3 →
  ∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6

def H3 : Prop := ∀ n : ℕ, n%16 = 6 →
  ∃ m x y z : ℕ, z ≤ m ∧ n + z^2 + m^2 = x^6 + y^6

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351832.main := by
  intro h2 h3 h6 n
  by_cases h : n%8 = 1
  · exact one_mod_eight n h
  by_cases h' : n%8 = 2
  · exact h2 n h'
  by_cases h'' : n%8 = 3
  · exact h3 n h''
  by_cases h4 : n%8 = 4
  · exact shift4 n 0 (by norm_num; omega)
  by_cases h5 : n%8 = 5
  · exact shift4 n 1 (by norm_num; omega)
  by_cases h7 : n%8 = 7
  · exact shift7 n 0 (by norm_num; omega)
  by_cases h0 : n%8 = 0
  · exact shift7 n 1 (by norm_num; omega)
  by_cases h16 : n%16 = 6
  · exact h6 n h16
  exact fourteen_mod_sixteen n (by omega)

end OMA.R_oeis_a351832_R1
