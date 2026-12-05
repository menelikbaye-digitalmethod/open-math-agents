import OMAStatements.S_oeis_a198014

/-! Near-symmetric three-pentagon nanocones. Van Cleemput enumerated the maps
and McNeil conjectured the series. The fixed-marking interpretation comes from
the signed NanoconeOrbits supplement and its reflected first-shell count. -/
namespace OMA.R_oeis_a198014_R1
open OMA.S_oeis_a198014 PowerSeries MulAction
open scoped Pointwise
noncomputable section

/-- Count of marked maps and positivity. -/
def H1 : Prop :=
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 2)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 2) : Set (Fin M.size) :=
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
  let fixed (n : ℕ) (g : Equiv.Perm (Fin 2)) :=
    Nat.card (Σ c : Classes (boundary n), fixedBy ((Equiv.Perm (Fin 2)) ⧸ symm n c) g)
  ∃ m : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < m n ∧ fixed n 1 = m n) ∧
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (m n : ℚ)) *
      ((1-X)^4*(1+X+X^2)) = X*(X^3+5*X^2+3*X+3)

/-- Reflection count by the size modulo six. -/
def H2 : Prop :=
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 2)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 2) : Set (Fin M.size) :=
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
  let fixed (n : ℕ) (g : Equiv.Perm (Fin 2)) :=
    Nat.card (Σ c : Classes (boundary n), fixedBy ((Equiv.Perm (Fin 2)) ⧸ symm n c) g)
  ∀ n : ℕ, 0 < n → fixed n (Equiv.swap (0 : Fin 2) 1) = match n % 6 with
    | 0 => 12*(n/6)
    | 1 => 6*(n/6)+1
    | 2 => 12*(n/6)+4
    | 3 => 6*(n/6)+4
    | 4 => 12*(n/6)+7
    | _ => 6*(n/6)+6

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


private theorem count2 {C : Type*} (S : C → Subgroup (Equiv.Perm (Fin 2))) (m r : ℕ)
    (hp : 0 < m)
    (hi : Nat.card (Σ c, fixedBy ((Equiv.Perm (Fin 2)) ⧸ S c) (1:Equiv.Perm (Fin 2))) = m)
    (hr : Nat.card (Σ c, fixedBy ((Equiv.Perm (Fin 2)) ⧸ S c) (Equiv.swap (0 : Fin 2) 1)) = r) :
    Finite C ∧ Nat.card C * 2 = m+r := by
  classical
  let := finite_of_identity S (hi ▸ hp)
  refine ⟨inferInstance,?_⟩
  have sum := burnside S
  have he : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by decide
  have ne : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap (0 : Fin 2) 1} : Finset _) := by decide
  rw [he,Finset.sum_insert ne,Finset.sum_singleton,hi,hr] at sum
  simpa [Nat.card_eq_fintype_card,Fintype.card_perm] using sum.symm

private def reflected (n : ℕ) : ℕ :=
  match n % 6 with
    | 0 => 12*(n/6)
    | 1 => 6*(n/6)+1
    | 2 => 12*(n/6)+4
    | 3 => 6*(n/6)+4
    | 4 => 12*(n/6)+7
    | _ => 6*(n/6)+6

private def R : PowerSeries ℚ := PowerSeries.mk fun n => (reflected n : ℚ)

private theorem reflected_rec (n : ℕ) :
    (reflected (n+7):ℤ) + reflected (n+6) - reflected (n+5) - 2*reflected (n+4)
      - reflected (n+3) + reflected (n+2) + reflected (n+1) = 0 := by
  let k := n/6
  let j := n%6
  have hn : n=6*k+j := by dsimp [k,j]; omega
  have hj : j<6 := Nat.mod_lt _ (by decide)
  rw [hn]
  interval_cases j <;> norm_num [reflected,Nat.add_assoc,Nat.mul_add_mod,Nat.mul_add_div] <;> omega

private theorem reflection_series :
    R * ((1-X)^2*(1+X)^2*(1+X+X^2)) = X*(5*X^3+7*X^2+5*X+1) := by
  have d : ((1-X)^2*(1+X)^2*(1+X+X^2) : PowerSeries ℚ) =
      1+X-X^2-2*X^3-X^4+X^5+X^6 := by ring
  have num : (X*(5*X^3+7*X^2+5*X+1) : PowerSeries ℚ) =
      X+(5:ℕ)•X^2+(7:ℕ)•X^3+(5:ℕ)•X^4 := by simp [nsmul_eq_mul]; ring
  have h0 (j : ℕ) : coeff j R = (reflected j : ℚ) := by simp [R]
  have h1 (j : ℕ) : coeff j (R*X) = if 1≤j then coeff (j-1) R else 0 := by
    simpa using coeff_mul_X_pow' R 1 j
  rw [d,num,show R*(1+X-X^2-2*X^3-X^4+X^5+X^6) =
      R+R*X-R*X^2-(2:ℕ)•(R*X^3)-R*X^4+R*X^5+R*X^6 by simp [nsmul_eq_mul]; ring]
  ext k
  simp only [map_add,map_sub,map_nsmul,h1,coeff_mul_X_pow',h0,coeff_X,coeff_X_pow]
  by_cases h : k<7
  · interval_cases k <;> norm_num [reflected]
  · obtain ⟨n,rfl⟩ : ∃ n, k=n+7 := ⟨k-7,by omega⟩
    have rr : (reflected (n+7):ℚ)+reflected (n+6)-reflected (n+5)-2*reflected (n+4)
        -reflected (n+3)+reflected (n+2)+reflected (n+1)=0 := by exact_mod_cast reflected_rec n
    simpa [show 1≤n+7 by omega,show 2≤n+7 by omega,show 3≤n+7 by omega,
      show 4≤n+7 by omega,show 5≤n+7 by omega,show 6≤n+7 by omega,nsmul_eq_mul,
      show n+7≠1 by omega,show n+7≠2 by omega,show n+7≠3 by omega,show n+7≠4 by omega,
      show 1≠n+7 by omega,show 2≠n+7 by omega,show 3≠n+7 by omega,show 4≠n+7 by omega] using rr

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a198014.main := by
  intro identity reflection
  classical
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 2)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 2) : Set (Fin M.size) :=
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
  let fixed (n : ℕ) (g : Equiv.Perm (Fin 2)) :=
    Nat.card (Σ c : Classes (boundary n), fixedBy ((Equiv.Perm (Fin 2)) ⧸ symm n c) g)
  change ∃ m : ℕ → ℕ, (∀ n : ℕ, 0 < n → 0 < m n ∧ fixed n 1 = m n) ∧
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (m n : ℚ)) *
      ((1-X)^4*(1+X+X^2)) = X*(X^3+5*X^2+3*X+3) at identity
  change ∀ n : ℕ, 0 < n → fixed n (Equiv.swap (0 : Fin 2) 1) = reflected n at reflection
  obtain ⟨m,hi,MI⟩ := identity
  have h (n : ℕ) (hn : 0 < n) := count2 (symm n) (m n) (reflected n)
    (hi n hn).1 (hi n hn).2 (reflection n hn)
  refine ⟨fun n hn => (h n hn).1, ?_⟩
  let I : PowerSeries ℚ := PowerSeries.mk fun n => if n=0 then 0 else (m n:ℚ)
  have a : (2:ℕ) • series = I + R := by
    ext n
    simp only [map_nsmul,map_add,series,I,R,coeff_mk]
    by_cases hn : n=0
    · simp [hn,reflected]
    · simp only [if_neg hn,nsmul_eq_mul,Nat.cast_ofNat]
      exact_mod_cast (by simpa [mul_comm] using (h n (Nat.pos_of_ne_zero hn)).2)
  change I * ((1-X)^4*(1+X+X^2)) = X*(X^3+5*X^2+3*X+3) at MI
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at a
  apply mul_left_cancel₀ (a := (2:PowerSeries ℚ)) (by
    intro h
    have bad : (2:ℚ) = 0 := calc
      _ = (constantCoeff (R:=ℚ)) (2:PowerSeries ℚ) := (map_ofNat _ _).symm
      _ = 0 := by rw [h,map_zero]
    norm_num at bad)
  linear_combination ((1-X)^4*(1+X)^2*(1+X+X^2))*a +
    ((1+X)^2)*MI + ((1-X)^2)*reflection_series

end
end OMA.R_oeis_a198014_R1
