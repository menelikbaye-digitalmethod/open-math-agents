import OMAStatements.S_mo_18860

open OMA.S_mo_18860

theorem OMA.solution : type_of% @OMA.S_mo_18860.main := by
  classical
  intro n
  have renamed (a : I n) (p : Poly n) (d : Exp n) :
      (MvPolynomial.rename (Equiv.addLeft a) p).coeff (shift a d) = p.coeff d := by
    simpa [shift, Finsupp.equivMapDomain_eq_mapDomain] using
      MvPolynomial.coeff_rename_mapDomain _ (Equiv.addLeft a).injective p d
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · intro hp
      have constant (d e : Exp n) (h : (rotations n).r d e) : p.coeff d = p.coeff e := by
        obtain ⟨a, rfl⟩ := h
        rw [← renamed a p d, hp a]
      let value : Necklace n → K := Quotient.lift (fun d => p.coeff d) constant
      let c : Necklace n →₀ K := Finsupp.onFinset (p.support.image necklace) value (by
        intro o
        induction o using Quotient.inductionOn with
        | _ d => exact fun hd => Finset.mem_image.mpr ⟨d, MvPolynomial.mem_support_iff.mpr hd, rfl⟩)
      refine ⟨c, fun _ => rfl, ?_⟩
      intro b hb
      ext o
      induction o using Quotient.inductionOn with
      | _ d => exact (hb d).symm
    · rintro ⟨c, hc, _⟩ a
      apply MvPolynomial.ext
      intro d
      let e := shift (-a) d
      have he : shift a e = d := by
        ext i; change d (- -a + (-a + i)) = d i; simp
      rw [← he, renamed, hc, hc]
      exact congrArg c (Quotient.sound (show (rotations n).r e (shift a e) from ⟨a, rfl⟩))
  · intro c
    let s := c.support.biUnion (fun o => Finset.univ.image (fun a : I n => shift a o.out))
    let coeffs : Exp n →₀ K := Finsupp.onFinset s (fun d => c (necklace d)) (by
      intro d hd
      apply Finset.mem_biUnion.mpr
      refine ⟨necklace d, Finsupp.mem_support_iff.mpr hd, ?_⟩
      have eqv : (rotations n).r (necklace d).out d := Quotient.exact (Quotient.out_eq _)
      obtain ⟨a, ha⟩ := eqv
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    refine ⟨AddMonoidAlgebra.ofCoeff coeffs, fun _ => rfl, ?_⟩
    intro q hq
    apply MvPolynomial.ext
    exact fun d => hq d
  · intro p q b c hb hc d
    rw [MvPolynomial.coeff_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [hb, hc]
