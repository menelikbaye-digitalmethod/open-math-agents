import OMAStatements.S_oeis_a366417

-- Reduction oeis-a366417.R1 of the squarefree eta-product identity.
-- Credit: @minimumnz
namespace OMA.R_oeis_a366417_R1

open OMA.S_oeis_a366417 Finset
open scoped BigOperators
noncomputable section

private theorem grouped_sum {n : ℕ} (hn : n ≠ 0) :
    A366450 n = (∑ u ∈ Icc 1 n ×ˢ Icc 1 n, (A023900 (Int.gcd (f u.1 u.2) n) : ℚ)) / n := by
  classical
  unfold A366450
  congr 1
  have hh (u : ℕ × ℕ) : Int.gcd (f u.1 u.2) n ∈ Icc 1 n := by
    have hd := Nat.gcd_dvd_right (f u.1 u.2).natAbs n
    change Nat.gcd (f u.1 u.2).natAbs (n : ℤ).natAbs ∈ Icc 1 n
    simp only [Int.natAbs_natCast, mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn), Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩
  simpa [T, nsmul_eq_mul] using
    (sum_fiberwise_of_maps_to' (s := Icc 1 n ×ˢ Icc 1 n) (t := Icc 1 n)
      (g := fun u : ℕ × ℕ => Int.gcd (f u.1 u.2) n) (fun u _ => hh u)
      (fun k => (A023900 k : ℚ)))

private theorem pairwise_primes (n : ℕ) : Pairwise fun i j : n.primeFactors =>
    Nat.Coprime (i : ℕ) (j : ℕ) := by
  intro i j hij
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.prop)
    (Nat.prime_of_mem_primeFactors j.prop)).2 (fun h => hij (Subtype.ext h))

private theorem squarefree_sum {n : ℕ} (hn : Squarefree n) :
    ∑ u ∈ Icc 1 n ×ˢ Icc 1 n, A023900 (Int.gcd (f u.1 u.2) n) =
      (n : ℤ) * ∏ p : n.primeFactors, (letI : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
       ((p : ℕ) : ℤ) - ((univ.filter fun u : ZMod (p : ℕ) × ZMod (p : ℕ) =>
        u.1 ^ 3 - u.1 ^ 2 - u.2 ^ 2 - u.2 = 0).card : ℤ)) := by
  classical
  let eqn (p : ℕ) (u : ZMod p × ZMod p) : ZMod p :=
    u.1 ^ 3 - u.1 ^ 2 - u.2 ^ 2 - u.2

  let traceAt (p : ℕ) [NeZero p] : ℤ :=
    (p : ℤ) - ((univ.filter fun u : ZMod p × ZMod p => eqn p u = 0).card : ℤ)

  let localWeight (p : ℕ) (u : ZMod p × ZMod p) : ℤ :=
    1 - if eqn p u = 0 then (p : ℤ) else 0

  have local_sum (p : ℕ) [NeZero p] :
      ∑ u, localWeight p u = (p : ℤ) * traceAt p := by
    classical
    simp only [localWeight, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul, traceAt]
    ring

  have weight_factors {n : ℕ} (hn : n ≠ 0) (x y : ℕ) :
      A023900 (Int.gcd (f x y) n) =
        ∏ p ∈ n.primeFactors, localWeight p (x,y) := by
    classical
    have hn' : (Int.gcd (f x y) n) ≠ 0 := by simp [Int.gcd, hn]
    have he : (Int.gcd (f x y) n).primeFactors =
        n.primeFactors.filter (fun p : ℕ => (p : ℤ) ∣ f x y) := by
      ext p
      simp only [Nat.mem_primeFactors_of_ne_zero hn', mem_filter, Nat.mem_primeFactors_of_ne_zero hn]
      rw [Int.gcd, Int.natAbs_natCast, Nat.dvd_gcd_iff]
      simp [Int.natCast_dvd, and_assoc, and_left_comm, and_comm]
    rw [A023900, he, prod_filter]
    apply prod_congr rfl
    intro p hp
    have heq : eqn p (x,y) = 0 ↔ (p : ℤ) ∣ f x y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [eqn, f]
    simp only [localWeight, heq]
    split <;> simp_all

  let intervalEquiv (n : ℕ) [NeZero n] : (Icc 1 n : Finset ℕ) ≃ ZMod n :=
    Equiv.ofBijective (fun i => (i.val : ZMod n)) <|
      (Fintype.bijective_iff_surjective_and_card _).2 <| by
        constructor
        · intro z
          by_cases hz : z.val = 0
          · refine ⟨⟨n, mem_Icc.mpr ⟨Nat.pos_of_ne_zero (NeZero.ne n), le_rfl⟩⟩, ?_⟩
            simpa [hz] using (ZMod.natCast_zmod_val z)
          · exact ⟨⟨z.val, mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, z.val_lt.le⟩⟩,
              ZMod.natCast_zmod_val z⟩
        · simp [ZMod.card, Nat.card_Icc]

  let residues {n : ℕ} (hn : Squarefree n) :
      (Icc 1 n : Finset ℕ) ≃ (∀ p : n.primeFactors, ZMod (p : ℕ)) :=
    letI : NeZero n := ⟨hn.ne_zero⟩
    let he : n = ∏ p : n.primeFactors, (p : ℕ) := by
      exact ((prod_coe_sort n.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hn)).symm
    (intervalEquiv n).trans <| (ZMod.ringEquivCongr he).toEquiv.trans
      (ZMod.prodEquivPi (fun p : n.primeFactors => (p : ℕ)) (pairwise_primes n)).toEquiv

  have residues_apply {n : ℕ} (hn : Squarefree n)
      (x : (Icc 1 n : Finset ℕ)) (p : n.primeFactors) :
      residues hn x p = (x.val : ZMod (p : ℕ)) := by
    simp [residues, intervalEquiv, RingEquiv.toEquiv_eq_coe]
    exact congrFun (map_natCast (ZMod.prodEquivPi _ (pairwise_primes n)) x.val) p

  let pairResidues {n : ℕ} (hn : Squarefree n) :
      ((Icc 1 n : Finset ℕ) × (Icc 1 n : Finset ℕ)) ≃
        (∀ p : n.primeFactors, ZMod (p : ℕ) × ZMod (p : ℕ)) := {
    toFun u p := (residues hn u.1 p, residues hn u.2 p)
    invFun v := ((residues hn).symm (fun p => (v p).1),
                 (residues hn).symm (fun p => (v p).2))
    left_inv u := by simp
    right_inv v := by funext p; simp }
  change _ = (n : ℤ) * ∏ p : n.primeFactors, @traceAt p ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
  let (p : n.primeFactors) : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
  let w (u : (Icc 1 n : Finset ℕ) × (Icc 1 n : Finset ℕ)) :=
    A023900 (Int.gcd (f u.1.val u.2.val) n)
  calc
    _ = ∑ u, w u := by
      rw [sum_product, Fintype.sum_prod_type]
      change (∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, _) = ∑ x : ↥(Icc 1 n), ∑ y : ↥(Icc 1 n), A023900 (Int.gcd (f x.val y.val) n)
      calc
        _ = ∑ x : ↥(Icc 1 n), ∑ y ∈ Icc 1 n, A023900 (Int.gcd (f x.val y) n) :=
          (sum_coe_sort (Icc 1 n) (fun x : ℕ => ∑ y ∈ Icc 1 n, A023900 (Int.gcd (f x y) n))).symm
        _ = _ := sum_congr rfl (fun x _ => (sum_coe_sort (Icc 1 n)
          (fun y : ℕ => A023900 (Int.gcd (f x.val y) n))).symm)
    _ = ∑ v : (∀ p : n.primeFactors, ZMod (p : ℕ) × ZMod (p : ℕ)),
        ∏ p : n.primeFactors, localWeight p (v p) := by
      apply Fintype.sum_equiv (pairResidues hn)
      intro u
      simp only [w, weight_factors hn.ne_zero, pairResidues, Equiv.coe_fn_mk, residues_apply]
      exact (prod_coe_sort n.primeFactors (fun p : ℕ => localWeight p (u.1.val, u.2.val))).symm
    _ = ∏ p : n.primeFactors, ∑ u, localWeight p u := (Fintype.prod_sum (fun (p : n.primeFactors) (u : ZMod (p : ℕ) × ZMod (p : ℕ)) => localWeight p u)).symm
    _ = _ := by
      simp only [local_sum, prod_mul_distrib]
      congr 1
      exact_mod_cast (prod_coe_sort n.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hn)

private theorem eta_product (hm : ∀ m n : ℕ, m.Coprime n → A006571 (m*n) = A006571 m * A006571 n) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    A006571 (∏ p ∈ s, p) = ∏ p ∈ s, A006571 p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A006571, PowerSeries.coeff_zero_eq_constantCoeff]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hs' q hq)).2 (fun h => hps (h ▸ hq))
    rw [prod_insert hps, prod_insert hps, hm _ _ hc, ih hs']

/-- The prime coefficients of the level-eleven eta product, including the bad prime. -/
def H1 : Prop := ∀ (p : ℕ) (hp : p.Prime),
  A006571 p = (letI : NeZero p := ⟨hp.ne_zero⟩
    ((p : ℕ) : ℤ) - ((univ.filter fun u : ZMod (p : ℕ) × ZMod (p : ℕ) =>
        u.1 ^ 3 - u.1 ^ 2 - u.2 ^ 2 - u.2 = 0).card : ℤ))

/-- Hecke multiplicativity on coprime indices. -/
def H2 : Prop := ∀ m n : ℕ, m.Coprime n → A006571 (m*n) = A006571 m * A006571 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366417.main := by
  intro primes mult k _
  let n := A005117 k
  have hn : Squarefree n := Nat.nth_mem_of_infinite
    (Nat.infinite_setOfPred_prime.mono fun p hp => hp.squarefree) _
  have hcoeff : A006571 n = ∏ p : n.primeFactors,
      (letI : NeZero (p : ℕ) := ⟨(Nat.prime_of_mem_primeFactors p.prop).ne_zero⟩
       ((p : ℕ) : ℤ) - ((univ.filter fun u : ZMod (p : ℕ) × ZMod (p : ℕ) =>
        u.1 ^ 3 - u.1 ^ 2 - u.2 ^ 2 - u.2 = 0).card : ℤ)) := by
    calc
      _ = A006571 (∏ p ∈ n.primeFactors, p) := by rw [Nat.prod_primeFactors_of_squarefree hn]
      _ = _ := (eta_product mult _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)).trans <|
        (prod_coe_sort n.primeFactors A006571).symm.trans <|
        prod_congr rfl (fun p _ => primes p (Nat.prime_of_mem_primeFactors p.prop))
  change (A006571 n : ℚ) = A366450 n
  rw [grouped_sum hn.ne_zero, eq_div_iff (Nat.cast_ne_zero.mpr hn.ne_zero)]
  exact_mod_cast (by rw [hcoeff, squarefree_sum hn, mul_comm] :
    A006571 n * (n : ℤ) = ∑ u ∈ Icc 1 n ×ˢ Icc 1 n, A023900 (Int.gcd (f u.1 u.2) n))

end
end OMA.R_oeis_a366417_R1
