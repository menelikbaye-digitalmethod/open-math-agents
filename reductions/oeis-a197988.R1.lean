import OMAStatements.S_oeis_a197988

/-! Symmetric three-pentagon nanocones. Van Cleemput supplied the sequence and
McNeil the conjectural series. The marked enumeration and the geometric
Burnside decomposition are from the prior signed NanoconeOrbits supplement.
The three hypotheses count fixed markings of the actual three boundary
break-edges under identity, reflection and rotation. -/
namespace OMA.R_oeis_a197988_R1
open OMA.S_oeis_a197988 PowerSeries MulAction
open scoped Pointwise
noncomputable section

/-- Marked configurations, with identity fixed sets finite and nonempty. -/
def H1 : Prop :=
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let fixed (n : ℕ) (g : Equiv.Perm (Fin 3)) :=
    Nat.card (Σ c : Classes (boundary n), fixedBy ((Equiv.Perm (Fin 3)) ⧸ symm n c) g)
  ∃ m : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < m n ∧ fixed n 1=m n) ∧
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (m n : ℚ)) * ((1-X)^4*(1+X+X^2)) = X*(X^4+2*X^3+6*X^2+2*X+1)

/-- The common fixed count of each of the three boundary reflections. -/
def H2 : Prop :=
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let fixed (n : ℕ) (g : Equiv.Perm (Fin 3)) :=
    Nat.card (Σ c : Classes (boundary n), fixedBy ((Equiv.Perm (Fin 3)) ⧸ symm n c) g)
  ∃ r : ℕ → ℕ, (∀ n : ℕ, 0 < n → ∀ g : Equiv.Perm (Fin 3), g ≠ 1 → g*g = 1 → fixed n g=r n) ∧
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (r n : ℚ)) * ((1-X)^2*(1+X)^2*(1+X+X^2)) = X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1)

/-- The two order-three rotations each fix exactly n markings. -/
def H3 : Prop :=
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let fixed (n : ℕ) (g : Equiv.Perm (Fin 3)) :=
    Nat.card (Σ c : Classes (boundary n), fixedBy ((Equiv.Perm (Fin 3)) ⧸ symm n c) g)
  ∀ n : ℕ, 0 < n → ∀ g : Equiv.Perm (Fin 3), g*g ≠ 1 → fixed n g=n

theorem finite_of_identity {C G : Type*} [Group G] (H : C → Subgroup G)
    (hp : 0 < Nat.card ((Σ c, fixedBy (G ⧸ H c) (1:G)))) : Finite C := by
  let := (Nat.card_pos_iff.mp hp).2
  apply Finite.of_surjective (fun z : (Σ c, fixedBy (G ⧸ H c) (1:G)) => z.1)
  intro c
  exact ⟨⟨c,⟨(1:G),by simp⟩⟩,rfl⟩

theorem burnside {C G : Type*} [Finite C] [Group G] [Fintype G] (H : C → Subgroup G) :
    ∑ g : G, Nat.card ((Σ c, fixedBy (G ⧸ H c) g)) = Nat.card C * Nat.card G := by
  classical
  let := Fintype.ofFinite C
  have HB (c : C) : ∑ g : G, Nat.card (fixedBy (G ⧸ H c) g) = Nat.card G := by
    let A := G ⧸ H c
    have : Subsingleton (Quotient (orbitRel G A)) := by
      constructor
      intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y =>
          apply Quotient.sound
          exact MulAction.exists_smul_eq G y x
    let := Fintype.ofFinite (Quotient (orbitRel G A))
    let (g:G) := Fintype.ofFinite (fixedBy A g)
    have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G A
    simpa only [←Nat.card_eq_fintype_card, Nat.card_unique,one_mul] using h
  simp_rw [Nat.card_sigma]
  rw [Finset.sum_comm]
  simp_rw [HB]
  simp [Nat.card_eq_fintype_card]


private theorem count3 {C : Type*} (S : C → Subgroup (Equiv.Perm (Fin 3))) (m r z : ℕ)
    (hp : 0 < m) (hi : Nat.card (Σ c, fixedBy ((Equiv.Perm (Fin 3)) ⧸ S c) (1:Equiv.Perm (Fin 3))) = m)
    (hr : ∀ g : Equiv.Perm (Fin 3), g ≠ 1 → g*g = 1 →
      Nat.card (Σ c, fixedBy ((Equiv.Perm (Fin 3)) ⧸ S c) g)=r)
    (hz : ∀ g : Equiv.Perm (Fin 3), g*g ≠ 1 →
      Nat.card (Σ c, fixedBy ((Equiv.Perm (Fin 3)) ⧸ S c) g)=z) :
    Finite C ∧ Nat.card C * 6 = m+3*r+2*z := by
  classical
  let := finite_of_identity S (hi ▸ hp)
  refine ⟨inferInstance,?_⟩
  let invs := Finset.univ.filter (fun g : Equiv.Perm (Fin 3) => g ≠ 1 ∧ g*g = 1)
  let rots := Finset.univ.filter (fun g : Equiv.Perm (Fin 3) => g*g ≠ 1)
  have sum := burnside S
  have he : Finset.univ = ({1} : Finset (Equiv.Perm (Fin 3))) ∪ invs ∪ rots := by decide
  have d₁ : Disjoint ({1} : Finset (Equiv.Perm (Fin 3))) invs := by decide
  have d₂ : Disjoint (({1} : Finset (Equiv.Perm (Fin 3))) ∪ invs) rots := by decide
  rw [he,Finset.sum_union d₂,Finset.sum_union d₁,Finset.sum_singleton,hi,
    Finset.sum_congr rfl (fun s hs => hr s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2),
    Finset.sum_congr rfl (fun s hs => hz s (Finset.mem_filter.mp hs).2)] at sum
  change m + (∑ _ ∈ invs, r) + (∑ _ ∈ rots, z) =
    Nat.card C * Nat.card (Equiv.Perm (Fin 3)) at sum
  have cg : Nat.card (Equiv.Perm (Fin 3))=6 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]; decide
  rw [Finset.sum_const,Finset.sum_const,show invs.card=3 by decide,show rots.card=2 by decide,cg] at sum
  exact sum.symm

private theorem idx : (PowerSeries.mk fun n : ℕ => (n : ℚ)) * (1-X)^2 = X := by
  have hc (n : ℕ) : coeff n ((PowerSeries.mk fun n : ℕ => (n : ℚ))) = (n:ℚ) := by
    simp
  rw [show (1-(X:PowerSeries ℚ))^2 = 1-X-X+X^2 by ring, mul_add, mul_sub, mul_sub, mul_one]
  ext n
  have h1 (j : ℕ) : coeff j ((PowerSeries.mk fun n : ℕ => (n : ℚ)) * X) =
      if 1≤j then coeff (j-1) ((PowerSeries.mk fun n : ℕ => (n : ℚ))) else 0 := by
    simpa using coeff_mul_X_pow' ((PowerSeries.mk fun n : ℕ => (n : ℚ))) 1 j
  simp only [map_add,map_sub,h1,coeff_mul_X_pow',coeff_X,hc]
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n => simp


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a197988.main := by
  intro identity reflection rotation
  classical
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let fixed (n : ℕ) (g : Equiv.Perm (Fin 3)) :=
    Nat.card (Σ c : Classes (boundary n), fixedBy ((Equiv.Perm (Fin 3)) ⧸ symm n c) g)
  change ∃ m : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < m n ∧ fixed n 1=m n) ∧
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (m n : ℚ)) * ((1-X)^4*(1+X+X^2)) = X*(X^4+2*X^3+6*X^2+2*X+1) at identity
  change ∃ r : ℕ → ℕ, (∀ n : ℕ, 0 < n → ∀ g : Equiv.Perm (Fin 3), g ≠ 1 → g*g = 1 → fixed n g=r n) ∧
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (r n : ℚ)) * ((1-X)^2*(1+X)^2*(1+X+X^2)) = X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1) at reflection
  change ∀ n : ℕ, 0 < n → ∀ g : Equiv.Perm (Fin 3), g*g ≠ 1 → fixed n g=n at rotation
  obtain ⟨m,hi,MI⟩ := identity
  obtain ⟨r,hr,RR⟩ := reflection
  have h (n : ℕ) (hn : 0 < n) := count3 (symm n) (m n) (r n) n (hi n hn).1 (hi n hn).2 (hr n hn) (rotation n hn)
  refine ⟨fun n hn => (h n hn).1, ?_⟩
  let S (f : ℕ → ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => if n=0 then 0 else (f n : ℚ)
  let I : PowerSeries ℚ := PowerSeries.mk fun n : ℕ => (n:ℚ)
  have a : (6:ℕ) • series = S m + (3:ℕ) • S r + (2:ℕ) • I := by
    ext n
    simp only [map_nsmul,map_add,series,S,I,coeff_mk]
    by_cases hn : n=0
    · simp [hn]
    · simp only [if_neg hn,nsmul_eq_mul,Nat.cast_ofNat]
      exact_mod_cast (by simpa [mul_comm] using (h n (Nat.pos_of_ne_zero hn)).2)
  change S m * ((1-X)^4*(1+X+X^2)) = X*(X^4+2*X^3+6*X^2+2*X+1) at MI
  change S r * ((1-X)^2*(1+X)^2*(1+X+X^2)) = X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1) at RR
  have one : I*(1-X)^2=X := idx
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at a
  apply mul_left_cancel₀ (a := (6:PowerSeries ℚ)) (by
    intro h
    have bad : (6:ℚ) = 0 := calc
      _ = (constantCoeff (R:=ℚ)) (6:PowerSeries ℚ) := (map_ofNat _ _).symm
      _ = 0 := by rw [h,map_zero]
    norm_num at bad)
  linear_combination ((1-X)^4*(1+X)^2*(1+X+X^2))*a +
    ((1+X)^2)*MI + (3*(1-X)^2)*RR +
    (2*(1-X)^2*(1+X)^2*(1+X+X^2))*one

end
end OMA.R_oeis_a197988_R1
